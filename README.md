# EMA Theory Roadmap (LaTeX Times Interactive Tree)

Interactive visual roadmap of all **38 numbered theoretical results** in *Exponential Moving Average: Gradient Descent on Moving Quadratic Potentials*, styled in LaTeX Times (`STIX Two Text` / `Times New Roman`) typography and ready for zero-build GitHub Pages deployment.

## 4-Tier Classification (Verified Against Proof Dependencies)

- **Red — 8-Page ICML Main Text (13 items)**: `Def. A.1*`, `Ass. A.2*`, `Prop. A.4`, `Prop. A.5*`, `Prop. B.2`, `Thm. B.4`, `Thm. C.2`, `Prop. F.1`, `Thm. D.4*`, `Rem. D.5*`, `Prop. F.3*`, `Prop. F.4`, `Algorithm 1`.
- **Blue — Required Appendix Bridges (6 items, cannot delete)**: `Lem. A.3`, `Lem. B.1`, `Thm. B.3`, `Lem. C.1`, `Thm. C.5`, `Thm. D.2`. Load-bearing proof bridges between Red theorems.
- **White — Optional Side Branches (6 items, safe to cut)**: `Cor. C.3`, `Rem. C.4`, `Cor. F.2`, `Thm. D.1`, `Thm. D.3`, `Cor. D.6`. Verified zero downstream dependency from any Red or Blue theorem—removing all 6 leaves the derivation chain to `Algorithm 1` 100% intact.
- **Appendix E — Auxiliary Lemmas (12 necessary + 1 trim)**: `Lem. E.1–E.12` support the Red/Blue chain; for `Lem. E.13*`, keep the 1-line `Eq. (E.51)` (`RR ≤ WR`) and trim the heavy cube-root block.

## Deploy to GitHub Pages

1. Unzip `ema-theory-roadmap.zip` and push `index.html`, `styles.css`, and `app.js` to your repository root (or `/docs`).
2. In GitHub: **Settings → Pages → Deploy from a branch** (`main` / `root`) → **Save**.
3. Open on desktop (mouse wheel zoom, drag pan, collapsible right panel) or mobile (pinch-to-zoom, collapsible bottom sheet).
