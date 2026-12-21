from pathlib import Path

import torch
from torchvision.datasets.utils import check_integrity, download_url


LANGUAGE_DATASETS = ("text", "ptb")
PTB_URL = "https://raw.githubusercontent.com/wojzaremba/lstm/master/data"
PTB_MD5 = {
    "train": "f26c4b92c5fdc7b3f8c7cdcb991d8420",
    "valid": "aa0affc06ff7c36e977d7cd49e3839bf",
    "test": "8b80168b89c18661a38ef683c0dc3721",
}


class TextBatches:
    """Contiguous streams for truncated BPTT, with a short final window."""

    def __init__(self, ids, batch_size, bptt):
        if len(ids) < 2:
            raise ValueError("Each text split needs at least two tokens")
        batch_size = min(batch_size, len(ids) // 2)
        count = len(ids) // batch_size * batch_size
        self.tokens = torch.tensor(ids[:count], dtype=torch.long).view(batch_size, -1).t().contiguous()
        self.bptt = bptt

    def __len__(self):
        return (len(self.tokens) - 2) // self.bptt + 1

    def __iter__(self):
        for i in range(0, len(self.tokens) - 1, self.bptt):
            end = min(i + self.bptt, len(self.tokens) - 1)
            yield self.tokens[i:end], self.tokens[i + 1:end + 1]


class WordCorpus:
    """Encode all splits using the vocabulary built from the training file."""

    def __init__(self, dataset, data_dir, download):
        self.dataset = dataset
        self.root = Path(data_dir)
        if dataset == "ptb":
            self.root /= "ptb"
        self.download = download
        self.vocab = {"<unk>": 0, "<eos>": 1}
        self.train_ids = self.encode("train", grow=True)

    def split_path(self, split):
        if self.dataset == "text":
            return self.root / f"{split}.txt"
        filename = f"ptb.{split}.txt"
        path = self.root / filename
        checksum = PTB_MD5[split]
        if check_integrity(str(path), checksum):
            return path
        if self.download:
            download_url(f"{PTB_URL}/{filename}", str(self.root), filename=filename, md5=checksum)
        else:
            raise FileNotFoundError(f"Expected the verified PTB split at {path} in the shared data directory.")
        return path

    def encode(self, split, grow=False):
        ids = []
        with self.split_path(split).open(encoding="utf-8") as stream:
            for line in stream:
                for word in [*line.split(), "<eos>"]:
                    if grow:
                        ids.append(self.vocab.setdefault(word, len(self.vocab)))
                    else:
                        ids.append(self.vocab.get(word, self.vocab["<unk>"]))
        return ids

    def batches(self, split, batch_size, bptt):
        ids = self.train_ids if split == "train" else self.encode(split)
        return TextBatches(ids, batch_size, bptt)


def build_language_loaders(args, *, dataset_name=None):
    dataset_name = args.dataset if dataset_name is None else dataset_name
    corpus = WordCorpus(dataset_name, args.data_dir, args.download)
    train, val, test = (corpus.batches(split, args.batch_size, args.bptt) for split in ("train", "valid", "test"))
    return train, val, test, None, 0, 0, len(corpus.vocab)


def build_language_eval_loader(args, split, *, dataset_name=None):
    dataset_name = args.dataset if dataset_name is None else dataset_name
    corpus = WordCorpus(dataset_name, args.data_dir, args.download)
    data = corpus.batches({"val": "valid", "test": "test"}[split], args.batch_size, args.bptt)
    return data, 0, 0, len(corpus.vocab)
