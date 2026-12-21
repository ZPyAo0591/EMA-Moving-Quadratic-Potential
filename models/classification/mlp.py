from torch import nn


class MLP(nn.Module):
    def __init__(self, image_size, in_channels, num_classes):
        super().__init__()
        input_features = in_channels * image_size ** 2
        self.features = nn.Sequential(
            nn.Flatten(), nn.Linear(input_features, 256), nn.ReLU(),
            nn.Linear(256, 256), nn.ReLU(),
        )
        self.head = nn.Linear(256, num_classes)

    def forward(self, x):
        return self.head(self.features(x))
