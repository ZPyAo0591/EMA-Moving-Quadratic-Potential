from torch import nn


class LeNet(nn.Module):
    def __init__(self, image_size, in_channels, num_classes):
        super().__init__()
        feature_size = (image_size // 2 - 4) // 2
        self.features = nn.Sequential(
            nn.Conv2d(in_channels, 6, 5, padding=2), nn.ReLU(), nn.MaxPool2d(2),
            nn.Conv2d(6, 16, 5), nn.ReLU(), nn.MaxPool2d(2),
            nn.Flatten(), nn.Linear(16 * feature_size ** 2, 120), nn.ReLU(),
            nn.Linear(120, 84), nn.ReLU(),
        )
        self.head = nn.Linear(84, num_classes)

    def forward(self, x):
        return self.head(self.features(x))
