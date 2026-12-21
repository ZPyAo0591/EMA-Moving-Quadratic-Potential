# LSTM for word-level language modeling.
# Reference: https://github.com/pytorch/examples/tree/main/word_language_model

import torch
from torch import nn


class LSTM(nn.Module):
    def __init__(self, ntoken, ninp, nhid, nlayers, dropout=0.5, tie_weights=False, initrange=0.1):
        super().__init__()
        self.nhid = nhid
        self.nlayers = nlayers

        self.drop = nn.Dropout(dropout)
        self.encoder = nn.Embedding(ntoken, ninp)
        self.rnn = nn.LSTM(ninp, nhid, nlayers, dropout=dropout if nlayers > 1 else 0.0)
        self.decoder = nn.Linear(nhid, ntoken)

        if tie_weights:
            if nhid != ninp:
                raise ValueError("Weight tying requires nhid == ninp")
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
        logits = self.decoder(output)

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


LSTM_models = {"LSTM-200": LSTM200, "LSTM-650": LSTM650, "LSTM-1500": LSTM1500}


if __name__ == "__main__":
    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")

    model = LSTM650(ntoken=10000).to(device)
    x = torch.randint(0, 10000, (35, 20), device=device)
    y, hidden = model(x)

    print(f"x.shape: {x.shape}, y.shape: {y.shape}")
    print(f"h.shape: {hidden[0].shape}, c.shape: {hidden[1].shape}")