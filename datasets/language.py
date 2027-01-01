from pathlib import Path
import subprocess
import sys
import tempfile

import json

import numpy as np
import torch
from torchvision.datasets.utils import check_integrity, download_url


WORD_DATASETS = ("ptb", "wikitext2", "wikitext103")
TOKEN_DATASETS = ("openwebtext", "fineweb_edu")
LANGUAGE_DATASETS = (*WORD_DATASETS, *TOKEN_DATASETS)
LANGUAGE_FORMATS = ("word", "tokens")
PTB_URL = "https://raw.githubusercontent.com/wojzaremba/lstm/master/data"
PTB_MD5 = {
    "train": "f26c4b92c5fdc7b3f8c7cdcb991d8420",
    "valid": "aa0affc06ff7c36e977d7cd49e3839bf",
    "test": "8b80168b89c18661a38ef683c0dc3721",
}
WIKITEXT_CONFIGS = {
    "wikitext2": "wikitext-2-v1",
    "wikitext103": "wikitext-103-v1",
}


class TextBatches:
    """Contiguous streams for truncated BPTT, with a short final window."""

    def __init__(self, ids, batch_size, bptt):
        if batch_size < 1 or bptt < 1:
            raise ValueError("batch_size and bptt must be positive")
        if len(ids) < 2:
            raise ValueError("Each text split needs at least two tokens")
        batch_size = min(batch_size, len(ids) // 2)
        count = len(ids) // batch_size * batch_size
        self.tokens = torch.tensor(ids[:count], dtype=torch.long).view(batch_size, -1).t().contiguous()
        self.bptt = bptt
        self.batch_size = batch_size

    def shard(self, rank, world_size):
        if not 0 <= rank < world_size or self.batch_size % world_size:
            raise ValueError("Text streams must be divisible by world size")
        self.tokens = self.tokens[:, rank::world_size].contiguous()
        self.batch_size = self.tokens.shape[1]

    def __len__(self):
        return (len(self.tokens) - 2) // self.bptt + 1

    def __iter__(self):
        for i in range(0, len(self.tokens) - 1, self.bptt):
            end = min(i + self.bptt, len(self.tokens) - 1)
            yield self.tokens[i:end], self.tokens[i + 1:end + 1]


class WordCorpus:
    """Encode all splits using the vocabulary built from the training file."""

    def __init__(self, dataset, data_dir):
        if dataset not in WORD_DATASETS:
            raise ValueError(f"Unsupported word corpus: {dataset!r}")
        self.dataset = dataset
        self.root = Path(data_dir) / dataset
        self.vocab = {"<unk>": 0, "<eos>": 1}
        self.train_ids = self.encode("train", grow=True)

    def _download_wikitext(self):
        project_root = str(Path(__file__).resolve().parent.parent)
        script = "\n".join([
            "import os, sys",
            "from pathlib import Path",
            "root = os.path.normcase(os.path.abspath(sys.argv[1]))",
            "sys.path = [p for p in sys.path if p and os.path.normcase(os.path.abspath(p)) != root]",
            "from datasets import load_dataset",
            "cfg, out_dir = sys.argv[2], Path(sys.argv[3])",
            "out_dir.mkdir(parents=True, exist_ok=True)",
            "ds = load_dataset('Salesforce/wikitext', cfg)",
            "for name, hf_name in (('train', 'train'), ('valid', 'validation'), ('test', 'test')):",
            "    path = out_dir / f'wiki.{name}.tokens'",
            "    if path.exists():",
            "        continue",
            "    tmp = path.with_suffix('.tmp')",
            "    with tmp.open('w', encoding='utf-8') as stream:",
            "        for row in ds[hf_name]:",
            "            text = row['text']",
            "            if text:",
            "                stream.write(text if text.endswith('\\n') else f'{text}\\n')",
            "    tmp.replace(path)",
        ])
        result = subprocess.run(
            [sys.executable, "-c", script, project_root, WIKITEXT_CONFIGS[self.dataset], str(self.root.resolve())],
            cwd=tempfile.gettempdir(),
            capture_output=True,
            text=True,
        )
        if result.returncode != 0:
            if "No module named 'datasets'" in result.stderr:
                raise ImportError(
                    f"Auto-downloading {self.dataset} requires Hugging Face `datasets` (pip install datasets)."
                )
            raise RuntimeError(f"Failed to download {self.dataset}:\n{result.stderr.strip()}")

    def split_path(self, split):
        if self.dataset in WIKITEXT_CONFIGS:
            path = self.root / f"wiki.{split}.tokens"
            if not path.exists():
                self._download_wikitext()
            return path
        filename = f"ptb.{split}.txt"
        path = self.root / filename
        checksum = PTB_MD5[split]
        if check_integrity(str(path), checksum):
            return path
        download_url(f"{PTB_URL}/{filename}", str(self.root), filename=filename, md5=checksum)
        return path

    def encode(self, split, grow=False):
        ids = []
        with self.split_path(split).open(encoding="utf-8") as stream:
            for line in stream:
                words = line.split()
                if not words:
                    continue
                for word in (*words, "<eos>"):
                    if grow:
                        ids.append(self.vocab.setdefault(word, len(self.vocab)))
                    else:
                        ids.append(self.vocab.get(word, self.vocab["<unk>"]))
        return ids

    def batches(self, split, batch_size, bptt):
        ids = self.train_ids if split == "train" else self.encode(split)
        return TextBatches(ids, batch_size, bptt)


class TokenBatches:
    """Read pretokenized streams by window without loading the corpus into RAM."""

    def __init__(self, ids, batch_size, bptt, vocab_size):
        if batch_size < 1 or bptt < 1 or len(ids) < 2:
            raise ValueError("Need positive batch_size/bptt and at least two tokens")
        self.batch_size = min(batch_size, len(ids) // 2)
        self.bptt = bptt
        self.vocab_size = vocab_size
        self.stream_length = len(ids) // self.batch_size
        self.streams = ids[:self.batch_size * self.stream_length].reshape(self.batch_size, -1)

    def __len__(self):
        return (self.stream_length - 2) // self.bptt + 1

    def shard(self, rank, world_size):
        if not 0 <= rank < world_size or self.streams.shape[0] % world_size:
            raise ValueError("Token streams must be divisible by world size")
        self.streams = self.streams[rank::world_size]
        self.batch_size = self.streams.shape[0]

    def __iter__(self):
        for i in range(0, self.stream_length - 1, self.bptt):
            end = min(i + self.bptt, self.stream_length - 1)
            window = np.array(self.streams[:, i:end + 1].T, dtype=np.int64, copy=True)
            if window.min() < 0 or window.max() >= self.vocab_size:
                raise ValueError("Token IDs are outside the vocabulary")
            tokens = torch.from_numpy(window)
            yield tokens[:-1].contiguous(), tokens[1:].contiguous()


class TokenCorpus:
    """Local .npy or raw .bin token IDs with an explicit tokenizer vocabulary."""

    def __init__(self, dataset, data_dir, *, token_dir=None):
        self.root = Path(token_dir) if token_dir else Path(data_dir) / dataset
        path = self.root / "meta.json"
        if not path.is_file():
            raise FileNotFoundError(f"Prepare pretokenized data and tokenizer metadata: {path}")
        with path.open(encoding="utf-8") as stream:
            self.meta = json.load(stream)
        self.vocab_size = self.meta.get("vocab_size")
        if not isinstance(self.vocab_size, int) or self.vocab_size < 2:
            raise ValueError("meta.json must specify the tokenizer vocab_size")
        self.dtype = np.dtype(self.meta.get("dtype", "uint16"))
        if self.dtype.kind not in "iu":
            raise ValueError("Token dtype must be an integer dtype")

    def split_path(self, split):
        names = ("val", "valid", "validation") if split in ("val", "valid") else (split,)
        paths = [self.root / f"{name}.{ext}" for name in names for ext in ("npy", "bin")]
        found = [path for path in paths if path.is_file()]
        if len(found) != 1:
            raise ValueError(f"Expected exactly one token file for {split!r} in {self.root}; found {found}")
        return found[0]

    def tokens(self, split):
        path = self.split_path(split)
        if path.suffix == ".npy":
            ids = np.load(path, mmap_mode="r", allow_pickle=False)
        else:
            if path.stat().st_size % self.dtype.itemsize:
                raise ValueError(f"Invalid binary token file length: {path}")
            ids = np.memmap(path, dtype=self.dtype, mode="r")
        if ids.ndim != 1 or ids.dtype.kind not in "iu" or len(ids) < 2:
            raise ValueError(f"Expected a one-dimensional integer token stream: {path}")
        return ids

    def batches(self, split, batch_size, bptt):
        return TokenBatches(self.tokens(split), batch_size, bptt, self.vocab_size)


def language_corpus(args, dataset_name):
    mode = getattr(args, "language_format", None)
    if mode is None or mode == "auto":
        mode = "word" if dataset_name in WORD_DATASETS else "tokens"
    if mode not in LANGUAGE_FORMATS:
        raise ValueError(f"Unsupported language format: {mode!r}")
    if mode == "word":
        corpus = WordCorpus(dataset_name, args.data_dir)
        return corpus, len(corpus.vocab)
    corpus = TokenCorpus(dataset_name, args.data_dir, token_dir=getattr(args, "token_dir", None))
    return corpus, corpus.vocab_size


def build_language_loaders(args, *, dataset_name=None):
    dataset_name = args.dataset if dataset_name is None else dataset_name
    corpus, vocab_size = language_corpus(args, dataset_name)
    world_size = getattr(args, "world_size", 1)
    streams = args.batch_size * world_size
    train, val, test = (corpus.batches(split, streams, args.bptt) for split in ("train", "valid", "test"))
    if train.batch_size != streams:
        raise ValueError("Training corpus is smaller than the requested global stream count")
    if world_size > 1:
        import torch.distributed as dist
        train.shard(dist.get_rank(), world_size)
    return train, val, test, None, 0, 0, vocab_size


def build_language_eval_loader(args, split, *, dataset_name=None):
    dataset_name = args.dataset if dataset_name is None else dataset_name
    corpus, vocab_size = language_corpus(args, dataset_name)
    data = corpus.batches({"train": "train", "val": "valid", "test": "test"}[split], args.batch_size, args.bptt)
    return data, 0, 0, vocab_size
