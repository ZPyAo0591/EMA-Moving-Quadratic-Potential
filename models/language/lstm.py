# LSTM for language modeling, using torch.nn.LSTM.
# Paper: https://doi.org/10.1162/neco.1997.9.8.1735
# Implementation reference: https://github.com/pytorch/examples/tree/main/word_language_model
# Related SGDF experiments: https://github.com/ZPyAo0591/SGDF-Optimizer
# Weight tying: https://arxiv.org/abs/1608.05859

import torch
from torch import nn
from torch.nn import functional as F
from ..layers import ACTIVATIONS


class ActivatedLSTM(nn.LSTM):
    """Dense time-major LSTM with a configurable cell activation."""
    def __init__(self, *args, activation, **kwargs):
        super().__init__(*args, **kwargs)
        self.activation = ACTIVATIONS[activation]()

    def forward(self, x, hidden):
        h, c = hidden
        next_h, next_c = [], []
        for layer, (w_ih, w_hh, b_ih, b_hh) in enumerate(self.all_weights):
            h_t, c_t = h[layer], c[layer]
            outputs = []
            for x_t in x.unbind(0):
                gates = F.linear(x_t, w_ih, b_ih) + F.linear(h_t, w_hh, b_hh)
                i, f, g, o = gates.chunk(4, dim=-1)
                c_t = f.sigmoid() * c_t + i.sigmoid() * self.activation(g)
                h_t = o.sigmoid() * self.activation(c_t)
                outputs.append(h_t)
            x = torch.stack(outputs)
            next_h.append(h_t)
            next_c.append(c_t)
            if layer + 1 < self.num_layers:
                x = F.dropout(x, self.dropout, self.training)
        return x, (torch.stack(next_h), torch.stack(next_c))


class LSTM(nn.Module):
    def __init__(self, ntoken, ninp, nhid, nlayers, dropout=0.5, tie_weights=False, initrange=0.1, activation=None):
        super().__init__()
        self.nhid = nhid
        self.nlayers = nlayers

        self.drop = nn.Dropout(dropout)
        self.encoder = nn.Embedding(ntoken, ninp)
        rnn_dropout = dropout if nlayers > 1 else 0.0
        if activation is None or activation == "tanh":
            self.rnn = nn.LSTM(ninp, nhid, nlayers, dropout=rnn_dropout)
        else:
            self.rnn = ActivatedLSTM(ninp, nhid, nlayers, dropout=rnn_dropout, activation=activation)
        self.proj = nn.Linear(nhid, ninp, bias=False) if tie_weights and nhid != ninp else nn.Identity()
        self.decoder = nn.Linear(ninp if tie_weights else nhid, ntoken)

        if tie_weights:
            self.decoder.weight = self.encoder.weight

        self.init_weights(initrange)

    def init_weights(self, initrange):
        for param in self.parameters():
            nn.init.uniform_(param, -initrange, initrange)
        nn.init.zeros_(self.decoder.bias)

    def init_hidden(self, batch_size):
        weight = next(self.parameters())
        h = weight.new_zeros(self.nlayers, batch_size, self.nhid)
        c = weight.new_zeros(self.nlayers, batch_size, self.nhid)
        return h, c

    def forward(self, input_ids, hidden=None):
        if hidden is None:
            hidden = self.init_hidden(input_ids.size(1))

        emb = self.drop(self.encoder(input_ids))
        output, hidden = self.rnn(emb, hidden)
        output = self.drop(output)
        logits = self.decoder(self.proj(output))

        return logits, hidden


#################################################################################
#                                  LSTM Configs                                 #
#################################################################################

def LSTM200(ntoken, dropout=0.0, initrange=0.1, **kwargs):
    return LSTM(ntoken, ninp=200, nhid=200, nlayers=2, dropout=dropout, initrange=initrange, **kwargs)


def LSTM650(ntoken, dropout=0.5, initrange=0.05, **kwargs):
    return LSTM(ntoken, ninp=650, nhid=650, nlayers=2, dropout=dropout, initrange=initrange, **kwargs)


def LSTM1500(ntoken, dropout=0.65, initrange=0.04, **kwargs):
    return LSTM(ntoken, ninp=1500, nhid=1500, nlayers=2, dropout=dropout, initrange=initrange, **kwargs)


def LSTM3L(ntoken, dropout=0.2, initrange=0.1, tie_weights=True, **kwargs):
    return LSTM(ntoken, ninp=256, nhid=512, nlayers=3, dropout=dropout,
                initrange=initrange, tie_weights=tie_weights, **kwargs)


LSTM_models = {
    "LSTM-200": LSTM200, "LSTM-650": LSTM650, "LSTM-1500": LSTM1500,
    "LSTM-3L": LSTM3L,
}


if __name__ == "__main__":
    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")

    model = LSTM650(ntoken=10000).to(device)
    x = torch.randint(0, 10000, (35, 20), device=device)
    y, hidden = model(x)

    print(f"x.shape: {x.shape}, y.shape: {y.shape}")
    print(f"h.shape: {hidden[0].shape}, c.shape: {hidden[1].shape}")