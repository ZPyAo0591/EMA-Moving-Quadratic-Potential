# EMA Theory Roadmap (Interactive Dependency Tree)

Interactive visual roadmap of all **38 numbered theoretical results** in *Exponential Moving Average: Gradient Descent on Moving Quadratic Potentials*, structured around the paper's core diamond flow:

1. **Stage I · Appendix A (Setting)**: Variational moving-quadratic lens (`Def. A.1* → Lem. A.3 → Prop. A.4`) and regularity + decoupled weight decay setup (`Def. A.1* → Ass. A.2* → Prop. A.5*`).
2. **Stage II · Appendix B (Optimization Engine)**: Tracking lag (`Lem. B.1`) and historical covariance identity (`Prop. B.2: c_T = 1/2 tr(Σ_T)`) feeding `Thm. B.3 → Thm. B.4`.
3. **Stage III · Two Parallel Branches**:
   - **Branch 1 — Functional Approximation** (`App. C → Prop. F.1`): derives **Law 2** ($1-\beta_t \propto \sqrt{\alpha_t}$).
   - **Branch 2 — Generalization & Stability** (`App. D → Prop. F.3*`): with decoupled weight decay ($\lambda > 0$), derives **Law 1** ($1-\beta_\infty \asymp b/N$).
4. **Stage IV · General EMA Law** (`Prop. F.4 → Algorithm 1`): both branches converge into the zero-hyperparameter General EMA Law.
5. **Stage V · Auxiliary Lemma Bank** (`App. E · Lem. E.1–E.13*`): click any lemma to highlight every downstream theorem that depends on it.

## Deploy to GitHub Pages (Zero Build Step)

1. Unzip `ema-theory-roadmap.zip` and push `index.html`, `styles.css`, and `app.js` to the root (or `/docs`) of a GitHub repository.
2. Go to **Settings → Pages**, select **Deploy from a branch** (`main` / `root`), and click **Save**.
3. Share the generated `https://<username>.github.io/<repo>/` link with collaborators.
