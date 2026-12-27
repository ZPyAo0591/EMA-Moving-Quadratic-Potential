# EMA Theory Roadmap (Interactive KaTeX Dependency Tree)

Interactive visual roadmap of all **38 numbered theoretical results** in *Exponential Moving Average: Gradient Descent on Moving Quadratic Potentials*, using clean sans-serif typography (matching matplotlib paper figures) paired with authentic **KaTeX LaTeX math** and full unabbreviated result names.

## Synced to Latest Appendix Numbering

- **Stage I · Appendix A (Setting)**: `Definition A.1*`, `Assumption A.2*`, `Lemma A.3`, `Property A.4`, `Property A.5*`.
- **Stage II · Appendix B (Optimization Dynamics)**: `Lemma B.1`, `Proposition B.2`, `Theorem B.3`, `Theorem B.4`.
- **Stage III-A · Branch 1 (Functional Approximation)**: `Lemma C.1 → Theorem C.2 → Theorem C.5 → Proposition E.1` (Shape Law 2: $1-\beta_t \propto \sqrt{\alpha_t}$), with optional leaves `Corollary C.3`, `Remark C.4`, `Corollary E.2`.
- **Stage III-B · Branch 2 (Stability-Driven Generalization)**: `Theorem D.2 → Theorem D.4* → Remark D.5* → Proposition E.3*` (Scale Law 1: $1-\beta_\infty \asymp b/N$), with optional leaves `Theorem D.1`, `Theorem D.3`, `Corollary D.6`.
- **Stage IV · Appendix E (General EMA Law)**: `Proposition E.4 → Algorithm 1`.
- **Stage V · Appendix F (Auxiliary Lemma Bank)**: `Lemma F.1`–`Lemma F.12` (necessary technical tools) + `Lemma F.13*` (keep `Eq. (F.51)`, trim heavy RR block).

## Deploy to GitHub Pages

1. Unzip `ema-theory-roadmap.zip` and push `index.html`, `styles.css`, and `app.js` to your repository root (or `/docs`).
2. Enable **Settings → Pages → Deploy from a branch** (`main` / `root`).
3. Supports desktop (cursor-centered wheel zoom, drag pan, collapsible right panel) and mobile (pinch-to-zoom, collapsible bottom sheet, auto-fit on orientation change).
