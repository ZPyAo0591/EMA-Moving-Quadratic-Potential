# Training Hooks

Optional diagnostics are attached to the optimizer-step boundary in
`tools/trainer.py`. Enable them with `--hook true` and select the
statistics with `--hooks`.

```bash
python main.py --config configs/theory_verification/mnist_diagnostics.yaml --case mlp --seed 0
python main.py --config configs/theory_verification/mnist_diagnostics.yaml --case mlp --seed 0 --spectrum false
```

| Hook | Measurements |
| :--- | :--- |
| `tracking` | Tracking lag and retained path bound. |
| `potential` | Historical potential, center injection and dissipation. |
| `spectrum` | Finite-time spectral bounds and tightness. |
| `prediction_ema` | Prediction discrepancy over fixed windows. |
| `risk_decomposition` | Signed risk components. |
| `generalization_gap` | Clean training and test losses. |
| `logit_norm` | Logit norms. |
| `secant` | Empirical parameter-to-prediction sensitivity. |

Use `--hook_emas risk_minimax ema_0.99` to select EMA models, or
`--hook_emas all` to diagnose every EMA. `--hook false` disables
diagnostics. The alias `ours` selects `risk_minimax` and `regret_minimax`.

Scalar measurements are stored in `data/results.npz`; recursive
hook states are stored in `checkpoints.pth` for training continuation.
See `visualization.ipynb` for plotting.
