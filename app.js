/* ============================================================================
   EMA Theory Roadmap — Full-Name HTML+SVG Tree with Authentic KaTeX Math
   Synced to latest 53-page PDF numbering:
     Appendix E = Minimax-Optimal Decay Schedules (Prop. E.1–E.4, Algorithm 1)
     Appendix F = Auxiliary Lemmas (Lemma F.1–F.13)
   ============================================================================ */

const SVG_NS = 'http://www.w3.org/2000/svg';
const WORLD_W = 1780;
const WORLD_H = 900;

/* KaTeX macros matching paper LaTeX preamble (\bm is not built into KaTeX by default) */
const KATEX_MACROS = {
  '\\bm': '\\boldsymbol{#1}',
  '\\E': '\\mathbb{E}',
  '\\R': '\\mathbb{R}'
};

/* Render inline $...$ LaTeX expressions via KaTeX (graceful fallback offline) */
function renderTexString(str) {
  if (!str) return '';
  return str.replace(/\$([^$]+)\$/g, (_, tex) => {
    if (window.katex) {
      try {
        return window.katex.renderToString(tex, {
          throwOnError: false,
          strict: false,
          displayMode: false,
          macros: KATEX_MACROS
        });
      } catch (_) {}
    }
    return `<i>${tex}</i>`;
  });
}

const LANES = [
  {
    x: 20, y: 20, w: 250, h: 610, cls: '',
    title: 'Stage I · Appendix A: Setting',
    sub: 'Variational Lens & Decoupled Weight Decay ($\\lambda > 0$)'
  },
  {
    x: 300, y: 20, w: 250, h: 610, cls: '',
    title: 'Stage II · Appendix B: Optimization',
    sub: 'Shared Analysis Engine ($c_T$ & Tracking Lag)'
  },
  {
    x: 580, y: 20, w: 876, h: 292, cls: 'lane-branch-top',
    title: 'Stage III-A · Branch 1: Functional Approximation (Appendix C → Proposition E.1)',
    sub: 'Decaying-LR Regime → Shape Law 2: $1 - \\beta_t \\propto \\sqrt{\\alpha_t}$ and early ramp $\\frac{2}{t+2}$'
  },
  {
    x: 580, y: 338, w: 876, h: 292, cls: 'lane-branch-bot',
    title: 'Stage III-B · Branch 2: Stability-Driven Generalization (Appendix D → Proposition E.3)',
    sub: 'Constant-LR Regime (Decoupled WD $\\lambda > 0$) → Scale Law 1: $1 - \\beta_\\infty \\asymp b/N$'
  },
  {
    x: 1486, y: 20, w: 274, h: 610, cls: 'lane-final',
    title: 'Stage IV · Appendix E: General Law',
    sub: 'Shape + Scale + Lag Converge'
  },
  {
    x: 20, y: 656, w: 1740, h: 224, cls: 'lane-aux',
    title: 'Stage V · Auxiliary Lemma Bank (Appendix F · 12 Necessary Lemmas + 1 Trim)',
    sub: 'Technical lemmas supporting the Red/Blue proof chain — click any lemma to highlight downstream theorems'
  }
];

/* All 38 numbered theoretical results with FULL names (no abbreviations) synced to latest PDF */
const NODES = {
  /* Stage I: Appendix A */
  A1: {
    id: 'A1', name: 'Definition A.1*', shortDesc: 'Optimization dynamics', math: '$\\bm{w}_{t+1}=(1-\\alpha_t\\lambda)\\bm{w}_t-\\alpha_t\\bm{u}_t$',
    x: 36, y: 92, w: 218, h: 78, kind: 'main', stage: 'Stage I · Appendix A', badge: '8-Page Main Text', page: 'p. 7',
    pruning: 'required', pruningText: 'Core Main Text (§2): Root notation of the entire paper.',
    title: 'Definition A.1', subtitle: 'Optimization dynamics',
    desc: 'Unified notation root (§2 Setup) for online iterates $\\bm{w}_t$, EMA iterates $\\widetilde{\\bm{w}}_t$, step sizes $\\alpha_t$, and decay schedule $\\beta_t$. Splits into two parallel tracks: variational (Lemma A.3 → Property A.4) and regularity (Assumption A.2 → Property A.5).',
    edits: [
      'Introduce decoupled weight decay $\\lambda > 0$ directly in the update: $\\bm{w}_{t+1} = (1 - \\alpha_t\\lambda)\\bm{w}_t - \\alpha_t\\bm{u}_t$.',
      'Highlight that this single form covers standard $\\ell_2$-regularized SGD and AdamW simultaneously.'
    ]
  },
  A3: {
    id: 'A3', name: 'Lemma A.3', shortDesc: 'EMA historical expansion', math: '$\\widetilde{\\bm{w}}_T = \\sum_t q_{T,t}\\bm{w}_t$',
    x: 36, y: 194, w: 218, h: 68, kind: 'trunk', stage: 'Stage I · Appendix A', badge: 'Required Bridge (App.)', page: 'p. 8',
    pruning: 'required', pruningText: 'Cannot delete: load-bearing algebraic bridge between Definition A.1 and Property A.4 / Lemma B.1. Defer proof to Appendix A.',
    title: 'Lemma A.3', subtitle: 'EMA expansion',
    desc: 'Pure algebraic historical expansion Eq. (A.8) underpinning the moving quadratic potential. Independent of Assumption A.2.',
    edits: []
  },
  A4: {
    id: 'A4', name: 'Property A.4', shortDesc: 'Variational characterization', math: 'GD on $\\phi_t(\\bm{z})$ with $1-\\beta_t$',
    x: 36, y: 286, w: 218, h: 78, kind: 'main', stage: 'Stage I · Appendix A', badge: '8-Page Main Text', page: 'p. 9',
    pruning: 'required', pruningText: 'Core Main Text (§2): Paper headline variational lens.',
    title: 'Property A.4', subtitle: 'Variational characterization of EMA',
    desc: 'Paper headline lens (§2): EMA is exact gradient descent on the moving quadratic potential $\\phi_t(\\bm{z}) = \\frac{1}{2}\\|\\bm{z} - \\bm{w}_{t+1}\\|_2^2$ with step size $1 - \\beta_t$.',
    edits: []
  },
  A2: {
    id: 'A2', name: 'Assumption A.2*', shortDesc: 'Objective regularity & updates', math: 'Decoupled WD $\\lambda>0$, $\\varrho<\\lambda$',
    x: 36, y: 404, w: 218, h: 86, kind: 'main', stage: 'Stage I · Appendix A', badge: '8-Page Main Text', page: 'p. 7',
    pruning: 'required', pruningText: 'Core Main Text (§2): Replaces global strong convexity across the whole paper.',
    title: 'Assumption A.2', subtitle: 'Objective regularity and stochastic updates',
    desc: 'Core regularity assumptions (§2 Setup) shared across SGD and AdamW without global strong convexity.',
    edits: [
      'Introduce decoupled weight decay $\\lambda > 0$ and replace global strong convexity with local $\\varrho$-weak convexity / flat basin ($\\varrho < \\lambda$).',
      'Simplify unused general $p \\in (1, 2]$ moment conditions to $p = 2$ in the main text.'
    ]
  },
  A5: {
    id: 'A5', name: 'Property A.5*', shortDesc: 'Optimizer update bounds', math: '$\\|\\bm{w}_t\\|_\\infty \\le \\max\\{\\|\\bm{w}_0\\|_\\infty, \\Gamma/\\lambda\\}$',
    x: 36, y: 516, w: 218, h: 86, kind: 'main', stage: 'Stage I · Appendix A', badge: '8-Page Main Text', page: 'p. 10',
    pruning: 'required', pruningText: 'Core Main Text (§2): Instantiates SGD and projection-free AdamW.',
    title: 'Property A.5', subtitle: 'Characterization of optimizer updates',
    desc: 'Maps SGD/Momentum, Clipped SGD, and AdamW into the unified update framework (parallel to Property A.4).',
    edits: [
      'Add 2-line induction for AdamW projection-free boundedness under decoupled WD: $\\|\\bm{w}_t\\|_\\infty \\le \\max\\{\\|\\bm{w}_0\\|_\\infty, \\Gamma/\\lambda\\}$ ($\\varepsilon$-free).',
      'Refine the Adam-type $\\kappa_t$ remark to distinguish the worst-case $1/\\varepsilon$ bound in Eq. (A.34) from typical non-zero $\\hat{\\bm{v}}_t$ trajectories.',
      'Keep Muon / signSGD / normalized $\\ell_p$ proofs in Appendix A.'
    ]
  },

  /* Stage II: Appendix B */
  B1: {
    id: 'B1', name: 'Lemma B.1', shortDesc: 'Pathwise tracking bounds', math: '$\\|\\widetilde{\\bm{w}}_T - \\bm{w}_T\\| \\le \\sum \\alpha_t G_t \\beta_{t:T}$',
    x: 316, y: 96, w: 218, h: 74, kind: 'trunk', stage: 'Stage II · Appendix B', badge: 'Required Bridge (App.)', page: 'p. 12',
    pruning: 'required', pruningText: 'Cannot delete: directly feeds Theorem B.3, Theorem C.5, and Proposition E.4. Summarize in §3, keep full proof in Appendix B.',
    title: 'Lemma B.1', subtitle: 'Pathwise tracking bounds',
    desc: 'Pathwise lag bounds on $\\|\\widetilde{\\bm{w}}_T - \\bm{w}_T\\|$ via mean age $\\tau_T$ and squared weight mass $q_T^{(2)}$ (parallel to Proposition B.2).',
    edits: []
  },
  B2: {
    id: 'B2', name: 'Proposition B.2', shortDesc: 'Historical covariance & potential', math: '$c_T = \\frac{1}{2}\\operatorname{tr}(\\bm{\\Sigma}_T)$',
    x: 316, y: 218, w: 218, h: 84, kind: 'main', stage: 'Stage II · Appendix B', badge: '8-Page Main Text', page: 'p. 13',
    pruning: 'required', pruningText: 'Core Main Text (§3): Central identity connecting moving quadratic energy to historical covariance.',
    title: 'Proposition B.2', subtitle: 'Historical covariance and moving potential',
    desc: 'Main text (§3 Optimization Engine): exact identity $Q_T(\\widetilde{\\bm{w}}_T; \\bm{H}) = \\frac{1}{2}\\operatorname{tr}(\\bm{H}\\bm{\\Sigma}_T)$, specializing to $c_T = \\frac{1}{2}\\operatorname{tr}(\\bm{\\Sigma}_T)$.',
    edits: []
  },
  B3: {
    id: 'B3', name: 'Theorem B.3', shortDesc: 'Sharp directional dispersion', math: '$\\lambda_{\\min}(\\bm{M}_T)\\bm{E}_T \\preceq \\bm{\\Sigma}_T \\preceq \\lambda_{\\max}(\\bm{M}_T)\\bm{E}_T$',
    x: 316, y: 356, w: 218, h: 80, kind: 'trunk', stage: 'Stage II · Appendix B', badge: 'Required Bridge (App.)', page: 'p. 14',
    pruning: 'required', pruningText: 'Cannot delete: spectral dispersion bridge required by Theorem B.4 and Theorem C.5. Keep proof in Appendix B.',
    title: 'Theorem B.3', subtitle: 'Sharp finite-time directional dispersion',
    desc: 'Spectral bounds on $\\bm{\\Sigma}_T = \\bm{U}_T \\bm{K}_T \\bm{U}_T^\\top$. Retain proof and 2-page explicit tridiagonal eigenvalues in Appendix B.',
    edits: []
  },
  B4: {
    id: 'B4', name: 'Theorem B.4', shortDesc: 'Conditional tracking & dispersion', math: '$\\varepsilon$-free cap $G_t = \\Gamma_t$ in Eq. (B.57)',
    x: 316, y: 496, w: 218, h: 92, kind: 'main', stage: 'Stage II · Appendix B', badge: '8-Page Main Text', page: 'p. 18',
    pruning: 'required', pruningText: 'Core Main Text (§3): Key ε-free AdamW dispersion/lag moment bound.',
    title: 'Theorem B.4', subtitle: 'Conditional moments of tracking and historical dispersion',
    desc: 'Main text (§3 Optimization Engine): conditional moment bounds on $\\mathbb{E}[c_T]$ and tracking lag; explicitly emphasize the $\\varepsilon$-free clipped cap $G_t = \\Gamma_t$ in Eq. (B.57).',
    edits: []
  },

  /* Stage III-A: Branch 1 — Functional Approximation */
  C1: {
    id: 'C1', name: 'Lemma C.1', shortDesc: 'Predictive representation', math: '$\\|f(x;\\widetilde{\\bm{w}}_T)-\\bar{f}_T(x)\\|_2 \\le M(x)c_T$',
    x: 600, y: 94, w: 192, h: 84, kind: 'trunk', stage: 'Branch 1 · Functional Approx.', badge: 'Required Bridge (App.)', page: 'p. 21',
    pruning: 'required', pruningText: 'Cannot delete: translates c_T into prediction error for Theorem C.2, Proposition E.1, and Proposition E.4. Keep proof in Appendix C.',
    title: 'Lemma C.1', subtitle: 'Global and local predictive representation',
    desc: 'Bounds EMA-vs-ensemble prediction error by $M(x)Q_T(\\widetilde{\\bm{w}}_T; \\bm{H})$ (reducing to $M(x)c_T$ for $\\bm{H}=\\bm{I}$). Keep full proof in Appendix C.',
    edits: []
  },
  C2: {
    id: 'C2', name: 'Theorem C.2', shortDesc: 'Predictive & risk comparison', math: 'Diversity $(\\mu s_{\\min}^2 - m_\\nu)Q_T$ vs lag $p_T$',
    x: 816, y: 94, w: 192, h: 84, kind: 'main', stage: 'Branch 1 · Functional Approx.', badge: '8-Page Main Text', page: 'p. 23',
    pruning: 'required', pruningText: 'Core Main Text (§4.1): Explains why EMA beats the online iterate via dispersion vs. tracking lag.',
    title: 'Theorem C.2', subtitle: 'Finite-time predictive and objective comparison',
    desc: 'Main text (§4.1 Functional Approximation): prediction-space $\\mu$-strong convexity trade-off between historical dispersion gain and tracking lag $p_T(\\nu)$.',
    edits: []
  },
  C5: {
    id: 'C5', name: 'Theorem C.5', shortDesc: 'Correlated-history benefit', math: '$\\Omega(1 - \\chi_T^\\star(r)) - L_P\\upsilon\\tau_T$',
    x: 1032, y: 94, w: 192, h: 84, kind: 'trunk', stage: 'Branch 1 · Functional Approx.', badge: 'Required Bridge (App.)', page: 'p. 27',
    pruning: 'required', pruningText: 'Cannot delete: Eq. (C.37) feeds directly into Proposition E.1 (Law 2). Keep nested Eq. (C.35) and AR(1) in Appendix C.',
    title: 'Theorem C.5', subtitle: 'Finite-time predictive benefit under correlated history',
    desc: 'Correlated-history lower bound Eq. (C.37) feeding Proposition E.1 and Corollary E.2; keep nested Eq. (C.35) and AR(1) details in Appendix C.',
    edits: []
  },
  E1: {
    id: 'E1', name: 'Proposition E.1', shortDesc: 'Minimax suffix scaling (Law 2)', math: '$1-\\beta_t^\\star \\propto \\sqrt{\\alpha_t}$, ramp $\\frac{2}{t+2}$',
    x: 1248, y: 94, w: 192, h: 84, kind: 'main', stage: 'Branch 1 · Functional Approx.', badge: '8-Page Main Text', page: 'p. 41',
    pruning: 'required', pruningText: 'Core Main Text (§4.1): Branch 1 headline conclusion (Shape Law 2) feeding Algorithm 1.',
    title: 'Proposition E.1', subtitle: 'Finite-time minimax weight functional and detached-suffix scaling',
    desc: 'Main text (§4.1 Branch 1 Conclusion — Shape Law 2): derives $1 - \\beta_t^\\star \\propto \\sqrt{\\alpha_t}$ with automatic early boundary ramp $\\frac{2}{t+2}$.',
    edits: []
  },
  C3: {
    id: 'C3', name: 'Corollary C.3', shortDesc: 'Expected risk comparison', math: 'Expectation form of Eq. (C.18)',
    x: 816, y: 210, w: 192, h: 78, kind: 'branch', stage: 'Branch 1 · Optional Leaf', badge: 'Optional Branch', page: 'p. 25',
    pruning: 'safe', pruningText: 'Safe to cut / keep in Appendix: zero Red or Blue theorems cite Corollary C.3. Removing it does NOT break the chain to Algorithm 1.',
    title: 'Corollary C.3', subtitle: 'Expected risk comparison',
    desc: 'Expectation corollary of Theorem C.2 (using Theorem B.4); optional side leaf.',
    edits: []
  },
  C4: {
    id: 'C4', name: 'Remark C.4', shortDesc: 'Explicit lag & secant bounds', math: 'Squared & cross-entropy cases',
    x: 1032, y: 210, w: 192, h: 78, kind: 'branch', stage: 'Branch 1 · Optional Leaf', badge: 'Optional Branch', page: 'p. 26',
    pruning: 'safe', pruningText: 'Safe to cut / keep in Appendix: terminal leaf. Removing it does NOT break any downstream derivation.',
    title: 'Remark C.4', subtitle: 'Explicit lag and secant bounds',
    desc: 'Explicit lag and secant technical bounds (plus squared-loss and cross-entropy specializations); optional side leaf.',
    edits: []
  },
  E2: {
    id: 'E2', name: 'Corollary E.2', shortDesc: 'Asymptotic constant-$\\beta$ opt.', math: 'Limit off Theorem C.5',
    x: 1248, y: 210, w: 192, h: 78, kind: 'branch', stage: 'Branch 1 · Optional Leaf', badge: 'Optional Branch', page: 'p. 42',
    pruning: 'safe', pruningText: 'Safe to cut / keep in Appendix: terminal leaf off Theorem C.5. Removing it does NOT break the chain to Algorithm 1.',
    title: 'Corollary E.2', subtitle: 'Asymptotic risk-lag optimum for constant β',
    desc: 'Constant-$\\beta$ asymptotic limit branching directly off Theorem C.5 (not Proposition E.1).',
    edits: []
  },

  /* Stage III-B: Branch 2 — Stability-Driven Generalization */
  D2: {
    id: 'D2', name: 'Theorem D.2', shortDesc: 'Sample influence propagation', math: '1st-moment vs 2nd-moment $H_{T,s}(r)$',
    x: 600, y: 412, w: 192, h: 84, kind: 'trunk', stage: 'Branch 2 · Stability → Gen.', badge: 'Required Bridge (App.)', page: 'p. 31',
    pruning: 'required', pruningText: 'Cannot delete: motivates 2nd-moment exposure variance and directly feeds Theorem D.4. Independent of Theorem D.1.',
    title: 'Theorem D.2', subtitle: 'Propagation and cancellation of sample influence',
    desc: 'Independent of Theorem D.1. Shows why 1st-moment stability misses $b/N$ scaling, motivating 2nd-moment exposure variance.',
    edits: []
  },
  D4: {
    id: 'D4', name: 'Theorem D.4*', shortDesc: 'Retained-exposure generalization', math: '$|\\mathcal{L}_P-\\mathcal{L}_S|$ via $M_{T,1}, M_{T,2}$',
    x: 816, y: 412, w: 192, h: 84, kind: 'main', stage: 'Branch 2 · Stability → Gen.', badge: '8-Page Main Text', page: 'p. 36',
    pruning: 'required', pruningText: 'Core Main Text (§4.2): Verified independent of Theorem D.1 & Theorem D.3.',
    title: 'Theorem D.4', subtitle: 'Finite-sample generalization from retained exposure',
    desc: 'Main text (§4.2 Stability-Driven Generalization): minibatch retained-exposure generalization bound Eq. (D.43). Verified independent of Theorem D.1 / D.3.',
    edits: [
      'Keep minibatch Eq. (D.43) cleanly on the main trunk.',
      'Remove the redundant $b = 1$ duplicate statement Eq. (D.42).'
    ]
  },
  D5: {
    id: 'D5', name: 'Remark D.5*', shortDesc: 'WD contraction & AdamW', math: '$r = 1 - \\alpha(\\lambda - \\varrho) < 1$, $\\delta_t = 2\\alpha_t\\kappa_t G/b_t$',
    x: 1032, y: 412, w: 192, h: 84, kind: 'main', stage: 'Branch 2 · Stability → Gen.', badge: '8-Page Main Text', page: 'p. 38',
    pruning: 'required', pruningText: 'Core Main Text (§4.2): Supplies contraction rate r < 1 via decoupled weight decay.',
    title: 'Remark D.5', subtitle: 'Stability regimes and optimizer specializations',
    desc: 'Main text (§4.2): instantiates contraction rate $r$ for SGD and AdamW without global strong convexity.',
    edits: [
      'Replace global $\\lambda$-strongly convex SGD with decoupled weight decay $\\lambda > 0$ + local $\\varrho$-weakly convex basin ($\\varrho < \\lambda$), giving $r = 1 - \\alpha(\\lambda - \\varrho) < 1$.',
      'Specialize $\\delta_t = 2\\alpha_t\\kappa_t G / b_t$ to AdamW under decoupled weight decay $\\lambda > 0$.',
      'Fix all 5 broken Eq. (??) references on pp. 38–39 → Eq. (D.44).'
    ]
  },
  E3: {
    id: 'E3', name: 'Proposition E.3*', shortDesc: 'Stability ceiling (Law 1)', math: '$1 - \\beta_\\infty \\asymp b/N$',
    x: 1248, y: 412, w: 192, h: 84, kind: 'main', stage: 'Branch 2 · Stability → Gen.', badge: '8-Page Main Text', page: 'p. 42',
    pruning: 'required', pruningText: 'Core Main Text (§4.2): Branch 2 headline conclusion (Scale Law 1) feeding Proposition E.4 & Algorithm 1.',
    title: 'Proposition E.3', subtitle: 'General finite-sample stability ceiling',
    desc: 'Main text (§4.2 Branch 2 Conclusion — Scale Law 1): derives the general scaling $1 - \\beta_\\infty \\asymp b/N$.',
    edits: [
      'Replace global strong convexity with decoupled WD contraction $r = 1 - \\alpha(\\lambda - \\varrho)$.',
      'Lead with 2-line expected $L^2$ exposure variance → $1 - \\beta_\\infty \\asymp b/N$ (WR trunk + 1-line Eq. F.51 showing RR variance $\\le$ WR).',
      'Position high-probability bound Eq. (E.9) as single-run calibration; cut/demote heavy RR block Eq. (E.10)–(E.13).',
      'Fix broken Eq. (??) on p. 43 → Eq. (D.44).'
    ]
  },
  D1: {
    id: 'D1', name: 'Theorem D.1', shortDesc: 'Perturbation memory & gap', math: '$|\\widetilde{\\gamma}_T|$ & historical gap diff.',
    x: 600, y: 528, w: 192, h: 78, kind: 'branch', stage: 'Branch 2 · Optional Leaf', badge: 'Optional Branch', page: 'p. 29',
    pruning: 'safe', pruningText: 'Safe to cut / keep in Appendix: only feeds Theorem D.3 and Corollary D.6. Zero Red/Blue theorems depend on it.',
    title: 'Theorem D.1', subtitle: 'Perturbation memory and signed generalization',
    desc: 'Parallel to Theorem D.2. Feeds dataset variance (Theorem D.3) and signed transfer (Corollary D.6), not required for Proposition E.3.',
    edits: []
  },
  D3: {
    id: 'D3', name: 'Theorem D.3', shortDesc: 'Dataset variance reduction', math: '$\\sum q_{T,t}V_t - \\widetilde{V}_T$ (Hoeffding)',
    x: 816, y: 528, w: 192, h: 78, kind: 'branch', stage: 'Branch 2 · Optional Leaf', badge: 'Optional Branch', page: 'p. 33',
    pruning: 'safe', pruningText: 'Safe to cut / keep in Appendix: standalone 4-page Hoeffding/Efron–Stein branch. Verified NOT used by Theorem D.4 or Proposition E.3.',
    title: 'Theorem D.3', subtitle: 'Dataset variance and order-resolved perturbation memory',
    desc: 'Standalone 4-page Hoeffding/Efron–Stein dataset variance decomposition; optional side branch.',
    edits: []
  },
  D6: {
    id: 'D6', name: 'Corollary D.6', shortDesc: 'Signed generalization transfer', math: '$|\\widetilde{\\gamma}_T - \\sum q_{T,t}\\gamma_t|$',
    x: 1032, y: 528, w: 192, h: 78, kind: 'branch', stage: 'Branch 2 · Optional Leaf', badge: 'Optional Branch', page: 'p. 39',
    pruning: 'safe', pruningText: 'Safe to cut / keep in Appendix: terminal leaf. Removing it does NOT break any downstream derivation.',
    title: 'Corollary D.6', subtitle: 'Finite-sample transfer of the signed generalization gap',
    desc: 'Signed generalization gap transfer; optional side leaf (fix its broken ref to Eq. D.44 if kept in Appendix).',
    edits: []
  },

  /* Stage IV: Appendix E — General Law */
  E4: {
    id: 'E4', name: 'Proposition E.4', shortDesc: 'Schedule-independent lag & decay', math: '$\\limsup q_T^{(2)} \\le \\frac{1-\\beta_\\infty}{1+\\beta_\\infty}$, $\\mathbb{E}p_T \\to 0$',
    x: 1506, y: 208, w: 234, h: 98, kind: 'main', stage: 'Stage IV · Appendix E', badge: '8-Page Main Text', page: 'p. 43',
    pruning: 'required', pruningText: 'Core Main Text (§5): Synthesis bridge merging Shape Law 2, Scale Law 1, and Lemma B.1 lag.',
    title: 'Proposition E.4', subtitle: 'Schedule-independent lag, vanishing objective lag, and stability-calibrated minimax decay',
    desc: 'Main text (§5): synthesizes Branch 1 (Proposition E.1) and Branch 2 (Proposition E.3) with tracking lag (Lemma B.1) into a schedule-independent lag bound and closed-form decay rate.',
    edits: []
  },
  ALG1: {
    id: 'ALG1', name: 'Algorithm 1', shortDesc: 'General EMA Law (Minimax Schedule)', math: '$1-\\beta_t = \\max\\!\\left(\\frac{2}{t+2}, (1-\\beta_\\infty)\\sqrt{\\frac{\\alpha_t}{\\max_{s\\le t}\\alpha_s}}\\right)$',
    x: 1506, y: 368, w: 234, h: 126, kind: 'main', stage: 'Stage IV · Appendix E', badge: '8-Page Main Text', page: 'p. 45',
    pruning: 'required', pruningText: 'Headline Deliverable (§5): Final zero-hyperparameter General EMA Law. Keep verbatim.',
    title: 'Algorithm 1', subtitle: 'General EMA Law (Minimax Schedule)',
    desc: 'Main text (§5 Headline Deliverable): zero-hyperparameter, $\\kappa_t$- and $\\varepsilon$-free general EMA scaling law for deep learning. Keep verbatim.',
    edits: []
  },

  /* Stage V: Auxiliary Lemma Bank (Appendix F · 12 Necessary + 1 Trim) */
  F1:  { id: 'F1',  name: 'Lemma F.1',  shortDesc: 'Weighted 2nd-moment identities',   math: '', x: 36,   y: 722, w: 232, h: 64, kind: 'aux', stage: 'Appendix F · Aux. Lemma', badge: 'Necessary Tool', page: 'p. 45', pruning: 'required', pruningText: 'Necessary tool lemma: supports Proposition B.2, Theorem B.3, Lemma C.1.', title: 'Lemma F.1',  subtitle: 'Weighted second-moment identities', desc: 'Algebraic identities converting moving quadratic potential energy into historical covariance trace.', edits: [] },
  F2:  { id: 'F2',  name: 'Lemma F.2',  shortDesc: 'Conditional second moments',       math: '', x: 282,  y: 722, w: 232, h: 64, kind: 'aux', stage: 'Appendix F · Aux. Lemma', badge: 'Necessary Tool', page: 'p. 45', pruning: 'required', pruningText: 'Necessary tool lemma: supports Theorem B.4.', title: 'Lemma F.2',  subtitle: 'Conditional second moments', desc: 'Conditional second-moment decomposition backing Theorem B.4.', edits: [] },
  F3:  { id: 'F3',  name: 'Lemma F.3',  shortDesc: 'Martingale 2nd moment & conc.',    math: '', x: 528,  y: 722, w: 232, h: 64, kind: 'aux', stage: 'Appendix F · Aux. Lemma', badge: 'Necessary Tool', page: 'p. 46', pruning: 'required', pruningText: 'Necessary tool lemma: supports Theorem B.4.', title: 'Lemma F.3',  subtitle: 'Martingale second moment and concentration', desc: 'Martingale variance and concentration bounds for accumulated stochastic noise.', edits: [] },
  F4:  { id: 'F4',  name: 'Lemma F.4',  shortDesc: 'Minibatch conditional moments',    math: '', x: 774,  y: 722, w: 232, h: 64, kind: 'aux', stage: 'Appendix F · Aux. Lemma', badge: 'Necessary Tool', page: 'p. 46', pruning: 'required', pruningText: 'Necessary tool lemma: supports Assumption A.2 and Theorem B.4.', title: 'Lemma F.4',  subtitle: 'Conditional moments of independent minibatches', desc: 'Minibatch conditional moment bounds; simplifies cleanly under $p = 2$.', edits: [] },
  F5:  { id: 'F5',  name: 'Lemma F.5',  shortDesc: 'Retained scalar response',         math: '', x: 1020, y: 722, w: 232, h: 64, kind: 'aux', stage: 'Appendix F · Aux. Lemma', badge: 'Necessary Tool', page: 'p. 47', pruning: 'required', pruningText: 'Necessary tool lemma: supports Theorem D.2 and Theorem D.4.', title: 'Lemma F.5',  subtitle: 'Retained scalar response', desc: 'Unrolls scalar linear recursions for perturbation propagation.', edits: [] },
  F6:  { id: 'F6',  name: 'Lemma F.6',  shortDesc: 'Temporal correlation kernel',      math: '', x: 1266, y: 722, w: 232, h: 64, kind: 'aux', stage: 'Appendix F · Aux. Lemma', badge: 'Necessary Tool', page: 'p. 47', pruning: 'required', pruningText: 'Necessary tool lemma: supports Theorem C.5, Proposition E.3, and Proposition E.4.', title: 'Lemma F.6',  subtitle: 'Temporal correlation kernel', desc: 'Structural bounds on the temporal correlation kernel $\\chi_T(r)$ and $\\chi_T^\\star(r)$.', edits: [] },
  F7:  { id: 'F7',  name: 'Lemma F.7',  shortDesc: 'Conditional temporal moments',     math: '', x: 1512, y: 722, w: 232, h: 64, kind: 'aux', stage: 'Appendix F · Aux. Lemma', badge: 'Necessary Tool', page: 'p. 48', pruning: 'required', pruningText: 'Necessary tool lemma: supports Theorem C.5.', title: 'Lemma F.7',  subtitle: 'Conditional temporal moments', desc: 'Cross-time conditional moment bounds.', edits: [] },
  F8:  { id: 'F8',  name: 'Lemma F.8',  shortDesc: 'Mass of retained impulse response',math: '', x: 36,   y: 800, w: 272, h: 64, kind: 'aux', stage: 'Appendix F · Aux. Lemma', badge: 'Necessary Tool', page: 'p. 49', pruning: 'required', pruningText: 'Necessary tool lemma: supports Theorem D.2, Theorem D.4, Remark D.5.', title: 'Lemma F.8',  subtitle: 'Mass of the retained impulse response', desc: 'Bounds total impulse-response mass for $0 \\le r < 1$; directly reusable under decoupled WD.', edits: [] },
  F9:  { id: 'F9',  name: 'Lemma F.9',  shortDesc: 'Replace-one generalization id.',   math: '', x: 323,  y: 800, w: 272, h: 64, kind: 'aux', stage: 'Appendix F · Aux. Lemma', badge: 'Necessary Tool', page: 'p. 50', pruning: 'required', pruningText: 'Necessary tool lemma: supports Theorem D.2 and Lemma F.11.', title: 'Lemma F.9',  subtitle: 'Replace-one generalization identity', desc: 'Replace-one algorithmic stability identity linking perturbation to generalization.', edits: [] },
  F10: { id: 'F10', name: 'Lemma F.10', shortDesc: 'Bounded differences (McDiarmid)',  math: '', x: 610,  y: 800, w: 272, h: 64, kind: 'aux', stage: 'Appendix F · Aux. Lemma', badge: 'Necessary Tool', page: 'p. 51', pruning: 'required', pruningText: 'Necessary tool lemma: supports Lemma F.11 and Lemma F.12.', title: 'Lemma F.10', subtitle: 'Bounded differences', desc: 'Bounded-differences / McDiarmid concentration helper.', edits: [] },
  F11: { id: 'F11', name: 'Lemma F.11', shortDesc: 'Conditional gen. from exposure',   math: '', x: 897,  y: 800, w: 272, h: 64, kind: 'aux', stage: 'Appendix F · Aux. Lemma', badge: 'Necessary Tool', page: 'p. 51', pruning: 'required', pruningText: 'Necessary tool lemma: supports Theorem D.4.', title: 'Lemma F.11', subtitle: 'Conditional generalization from exposure', desc: 'Translates retained sample exposure directly into conditional generalization bounds.', edits: [] },
  F12: { id: 'F12', name: 'Lemma F.12', shortDesc: 'Retained exposure conc. (WR)',     math: '', x: 1184, y: 800, w: 272, h: 64, kind: 'aux', stage: 'Appendix F · Aux. Lemma', badge: 'Necessary Tool', page: 'p. 52', pruning: 'required', pruningText: 'Necessary tool lemma: supports Theorem D.4 and Proposition E.3 (WR trunk).', title: 'Lemma F.12', subtitle: 'Concentration of retained exposure (WR)', desc: 'With-replacement exposure concentration supporting Eq. (E.9).', edits: [] },
  F13: {
    id: 'F13', name: 'Lemma F.13*', shortDesc: 'RR exposure conc. (Keep Eq. F.51)', math: '', x: 1471, y: 800, w: 272, h: 64,
    kind: 'cut', stage: 'Appendix F · Demote', badge: 'Demote / Trim', page: 'p. 52',
    pruning: 'safe', pruningText: 'Trim heavy RR cube-root block: keep only 1-line Eq. (F.51) showing RR variance ≤ WR.',
    title: 'Lemma F.13', subtitle: 'Exposure concentration under random reshuffling (RR)',
    desc: 'Random reshuffling exposure concentration lemma.',
    edits: [
      'Keep Eq. (F.51) as a 1-line proof that RR expected exposure variance $\\le$ WR.',
      'Demote or prune the heavy high-probability cube-root block together with Eq. (E.10)–(E.13).'
    ]
  }
};

/* Visible DAG edges between stages I–IV (100% verified against latest PDF) */
const VISIBLE_EDGES = [
  /* Stage I: Appendix A */
  { from: 'A1', to: 'A3', kind: 'trunk', route: 'v' },
  { from: 'A3', to: 'A4', kind: 'main',  route: 'v' },
  { from: 'A1', to: 'A2', kind: 'main',  route: 'left-arc' },
  { from: 'A2', to: 'A5', kind: 'main',  route: 'v' },

  /* Stage I -> Stage II */
  { from: 'A2', to: 'B1', kind: 'trunk', route: 'h' },
  { from: 'A4', to: 'B2', kind: 'main',  route: 'h' },
  { from: 'A5', to: 'B4', kind: 'main',  route: 'h' },

  /* Stage II: Appendix B */
  { from: 'B1', to: 'B3', kind: 'trunk', route: 'right-arc' },
  { from: 'B2', to: 'B3', kind: 'trunk', route: 'v' },
  { from: 'B3', to: 'B4', kind: 'main',  route: 'v' },

  /* Stage II -> Stage III (Bifurcation) */
  { from: 'B2', to: 'C1', kind: 'main',   route: 'h' },
  { from: 'B2', to: 'D2', kind: 'main',   route: 'h' },
  { from: 'B2', to: 'D1', kind: 'branch', route: 'h' },

  /* Branch 1: Functional Approximation (App. C -> Prop. E.1) */
  { from: 'C1', to: 'C2', kind: 'main',   route: 'h' },
  { from: 'C2', to: 'C5', kind: 'trunk',  route: 'h' },
  { from: 'C5', to: 'E1', kind: 'main',   route: 'h' },
  { from: 'C2', to: 'C3', kind: 'branch', route: 'v' },
  { from: 'C3', to: 'C4', kind: 'branch', route: 'h' },
  { from: 'C5', to: 'E2', kind: 'branch', route: 'diag-down' },

  /* Branch 2: Stability-Driven Generalization (App. D -> Prop. E.3*) */
  { from: 'D2', to: 'D4', kind: 'main',   route: 'h' },
  { from: 'D4', to: 'D5', kind: 'main',   route: 'h' },
  { from: 'D5', to: 'E3', kind: 'main',   route: 'h' },
  { from: 'D1', to: 'D3', kind: 'branch', route: 'h' },
  { from: 'D3', to: 'D6', kind: 'branch', route: 'h' },

  /* Stage III -> Stage IV: Convergence into General Law */
  { from: 'E1', to: 'E4',   kind: 'main', route: 'h' },
  { from: 'E3', to: 'E4',   kind: 'main', route: 'h' },
  { from: 'E4', to: 'ALG1', kind: 'main', route: 'v' }
];

/* Auxiliary logical dependencies (including App. F lemmas) for click-to-inspect */
const AUX_LINKS = [
  ['A3', 'B1'], ['A2', 'B4'], ['B1', 'C5'], ['B1', 'E4'], ['B3', 'C1'], ['B3', 'C5'],
  ['B4', 'C3'], ['B4', 'D6'], ['A4', 'D1'], ['A5', 'D5'], ['C1', 'E1'], ['C1', 'E4'],
  ['E1', 'ALG1'], ['E3', 'ALG1'],
  ['F1', 'B2'], ['F1', 'B3'], ['F1', 'C1'], ['F1', 'D1'],
  ['F2', 'B4'],
  ['F3', 'B4'], ['F3', 'D3'],
  ['F4', 'A2'], ['F4', 'B4'], ['F4', 'D6'],
  ['F5', 'D2'], ['F5', 'D4'], ['F5', 'D6'],
  ['F6', 'C5'], ['F6', 'E2'], ['F6', 'D3'], ['F6', 'E3'], ['F6', 'E4'], ['F6', 'ALG1'],
  ['F7', 'C4'], ['F7', 'C5'],
  ['F8', 'D2'], ['F8', 'D4'], ['F8', 'D5'],
  ['F9', 'D1'], ['F9', 'D2'], ['F9', 'F11'],
  ['F10', 'F11'], ['F10', 'F12'], ['F10', 'F13'], ['F10', 'D3'],
  ['F11', 'D4'],
  ['F12', 'D4'], ['F12', 'E3'],
  ['F13', 'E3']
];

/* Build full adjacency lists */
const PARENTS = {};
const CHILDREN = {};
Object.keys(NODES).forEach(id => {
  PARENTS[id] = new Set();
  CHILDREN[id] = new Set();
});
VISIBLE_EDGES.forEach(e => {
  CHILDREN[e.from].add(e.to);
  PARENTS[e.to].add(e.from);
});
AUX_LINKS.forEach(([u, v]) => {
  CHILDREN[u].add(v);
  PARENTS[v].add(u);
});

/* State */
let activeFilter = 'all';
let selectedId = 'ALG1';
let zoom = 1;
let panX = 0;
let panY = 0;

/* DOM Elements */
const stagePan = document.getElementById('stage-pan');
const stageWorld = document.getElementById('stage-world');
const SUPPORTS_CSS_ZOOM = typeof CSS !== 'undefined' && CSS.supports && CSS.supports('zoom', '1.5');
const lanesLayer = document.getElementById('lanes-layer');
const edgesLayer = document.getElementById('edges-layer');
const nodesLayer = document.getElementById('nodes-layer');
const canvasPane = document.getElementById('canvas-pane');
const zoomReadout = document.getElementById('zoom-readout');
const workspaceEl = document.getElementById('workspace');
const inspectorEl = document.getElementById('inspector-pane');

function createSvg(tag, attrs = {}) {
  const el = document.createElementNS(SVG_NS, tag);
  for (const [k, v] of Object.entries(attrs)) el.setAttribute(k, v);
  return el;
}

function buildEdgePath(e) {
  const a = NODES[e.from];
  const b = NODES[e.to];

  if (e.route === 'v') {
    const x1 = a.x + a.w / 2, y1 = a.y + a.h;
    const x2 = b.x + b.w / 2, y2 = b.y - 4;
    return `M ${x1} ${y1} L ${x2} ${y2}`;
  }
  if (e.route === 'left-arc') {
    const x1 = a.x, y1 = a.y + a.h / 2;
    const x2 = b.x - 4, y2 = b.y + b.h / 2;
    const cx = a.x - 22;
    return `M ${x1} ${y1} C ${cx} ${y1}, ${cx} ${y2}, ${x2} ${y2}`;
  }
  if (e.route === 'right-arc') {
    const x1 = a.x + a.w, y1 = a.y + a.h / 2;
    const x2 = b.x + b.w + 4, y2 = b.y + b.h / 2;
    const cx = a.x + a.w + 24;
    return `M ${x1} ${y1} C ${cx} ${y1}, ${cx} ${y2}, ${x2} ${y2}`;
  }
  if (e.route === 'diag-down') {
    const x1 = a.x + a.w / 2, y1 = a.y + a.h;
    const x2 = b.x + b.w / 2, y2 = b.y - 4;
    const midY = (y1 + y2) / 2;
    return `M ${x1} ${y1} C ${x1} ${midY}, ${x2} ${midY}, ${x2} ${y2}`;
  }

  const x1 = a.x + a.w;
  const y1 = a.y + a.h / 2;
  const x2 = b.x - 4;
  const y2 = b.y + b.h / 2;
  const dx = Math.max(22, Math.abs(x2 - x1) * 0.48);
  return `M ${x1} ${y1} C ${x1 + dx} ${y1}, ${x2 - dx} ${y2}, ${x2} ${y2}`;
}

function initDiagram() {
  /* 1. Render Lanes (HTML) */
  LANES.forEach(lane => {
    const div = document.createElement('div');
    div.className = `lane-card ${lane.cls}`;
    div.style.left = `${lane.x}px`;
    div.style.top = `${lane.y}px`;
    div.style.width = `${lane.w}px`;
    div.style.height = `${lane.h}px`;
    div.innerHTML = `
      <div class="lane-head">${lane.title}</div>
      <div class="lane-sub">${renderTexString(lane.sub)}</div>
    `;
    lanesLayer.appendChild(div);
  });

  /* 2. Render Edges (SVG) */
  VISIBLE_EDGES.forEach(e => {
    const path = createSvg('path', {
      d: buildEdgePath(e),
      class: `edge-path edge-${e.kind}`,
      'data-from': e.from,
      'data-to': e.to,
      'data-kind': e.kind
    });
    edgesLayer.appendChild(path);
  });

  /* 3. Render Full-Name Cards (HTML + KaTeX) */
  Object.values(NODES).forEach(n => {
    const btn = document.createElement('button');
    btn.type = 'button';
    btn.className = `node-card node-${n.kind}`;
    btn.dataset.node = n.id;
    btn.style.left = `${n.x}px`;
    btn.style.top = `${n.y}px`;
    btn.style.width = `${n.w}px`;
    btn.style.height = `${n.h}px`;

    const dotHtml = n.edits.length > 0 ? '<span class="node-card-dot" title="Has Action TODO"></span>' : '';
    const mathHtml = n.math ? `<div class="node-card-math">${renderTexString(n.math)}</div>` : '';

    btn.innerHTML = `
      <div class="node-card-top">
        <span class="node-card-name">${n.name}</span>
        ${dotHtml}
      </div>
      <div class="node-card-desc">${renderTexString(n.shortDesc)}</div>
      ${mathHtml}
    `;

    btn.addEventListener('click', (ev) => {
      ev.stopPropagation();
      selectNode(n.id, true);
      if (window.innerWidth <= 900) inspectorEl.classList.remove('is-collapsed');
    });

    nodesLayer.appendChild(btn);
  });

  buildGlobalTodoList();
}

function buildGlobalTodoList() {
  const container = document.getElementById('global-todo-list');
  container.replaceChildren();

  Object.values(NODES)
    .filter(n => n.edits.length > 0)
    .forEach(n => {
      const card = document.createElement('div');
      card.className = 'todo-card' + (n.kind === 'cut' ? ' is-cut' : '');
      card.innerHTML = `
        <div class="todo-card-head">
          <span class="todo-card-name">${n.name} · ${n.subtitle}</span>
          <span class="todo-card-page">${n.page}</span>
        </div>
      `;
      const ul = document.createElement('ul');
      ul.className = 'todo-card-ul';
      n.edits.forEach(item => {
        const li = document.createElement('li');
        li.innerHTML = renderTexString(item);
        ul.appendChild(li);
      });
      card.appendChild(ul);
      card.addEventListener('click', () => {
        switchTab('node');
        selectNode(n.id, true);
      });
      container.appendChild(card);
    });
}

function matchesFilter(node) {
  if (activeFilter === 'all') return true;
  if (activeFilter === 'core') return node.kind === 'main' || node.kind === 'trunk' || node.kind === 'aux';
  if (activeFilter === 'main') return node.kind === 'main';
  if (activeFilter === 'prunable') return node.kind === 'branch' || node.kind === 'cut';
  if (activeFilter === 'todo') return node.edits.length > 0;
  return true;
}

function selectNode(id, switchToNodeTab = false) {
  if (!NODES[id]) return;
  selectedId = id;
  if (switchToNodeTab) switchTab('node');
  renderState();
}

function renderState() {
  document.querySelectorAll('.filter-btn').forEach(btn => {
    btn.classList.toggle('is-active', btn.dataset.filter === activeFilter);
  });

  const relParents = PARENTS[selectedId] || new Set();
  const relChildren = CHILDREN[selectedId] || new Set();

  nodesLayer.querySelectorAll('.node-card').forEach(card => {
    const id = card.dataset.node;
    const node = NODES[id];
    const isSel = id === selectedId;
    const isRel = relParents.has(id) || relChildren.has(id);
    const inFilter = matchesFilter(node);

    card.classList.toggle('is-selected', isSel);
    card.classList.toggle('is-related', isRel && !isSel);
    card.classList.toggle('is-dimmed', !inFilter && !isSel && !(activeFilter === 'all' && isRel));
  });

  edgesLayer.querySelectorAll('.edge-path').forEach(p => {
    const u = p.dataset.from;
    const v = p.dataset.to;
    const touchesSel = (u === selectedId || v === selectedId);
    const bothVisible = matchesFilter(NODES[u]) && matchesFilter(NODES[v]);

    p.classList.toggle('is-highlighted', touchesSel && bothVisible);
    p.classList.toggle('is-dimmed', !bothVisible);
  });

  const n = NODES[selectedId];
  const badge = document.getElementById('detail-badge');
  badge.textContent = n.badge;
  badge.className = 'role-badge' +
    (n.kind === 'trunk' ? ' is-trunk' : n.kind === 'branch' ? ' is-branch' : n.kind === 'aux' ? ' is-aux' : n.kind === 'cut' ? ' is-cut' : '');

  document.getElementById('detail-stage').textContent = n.stage;
  document.getElementById('detail-page').textContent = n.page;
  document.getElementById('detail-title').textContent = n.title;
  document.getElementById('detail-subtitle').textContent = n.subtitle;
  document.getElementById('detail-desc').innerHTML = renderTexString(n.desc);

  const pNote = document.getElementById('pruning-note');
  pNote.innerHTML = renderTexString(n.pruningText);
  pNote.className = 'pruning-note ' + (n.pruning === 'safe' ? 'is-safe' : 'is-required');

  const handleLabel = document.getElementById('sheet-handle-label');
  if (handleLabel) {
    const collapsed = inspectorEl.classList.contains('is-collapsed');
    handleLabel.textContent = `${n.title} (${n.badge}) · ${collapsed ? 'Tap to expand' : 'Tap to collapse'}`;
  }

  renderDepChips('detail-parents', Array.from(relParents));
  renderDepChips('detail-children', Array.from(relChildren));

  const editBox = document.getElementById('edit-box');
  const editTitle = document.getElementById('edit-title');
  const editList = document.getElementById('edit-list');
  editList.replaceChildren();

  if (n.edits.length > 0) {
    editBox.className = 'edit-box';
    editTitle.textContent = `Action TODOs (${n.edits.length})`;
    n.edits.forEach(item => {
      const li = document.createElement('li');
      li.innerHTML = renderTexString(item);
      editList.appendChild(li);
    });
  } else {
    editBox.className = 'edit-box is-none';
    editTitle.textContent = 'Revision Status';
    const li = document.createElement('li');
    li.textContent = 'No structural rewrite required for this result; retain as verified.';
    editList.appendChild(li);
  }
}

function renderDepChips(containerId, ids) {
  const box = document.getElementById(containerId);
  box.replaceChildren();
  if (ids.length === 0) {
    const span = document.createElement('span');
    span.className = 'dep-empty';
    span.textContent = 'None (terminal / root)';
    box.appendChild(span);
    return;
  }
  ids.forEach(id => {
    const target = NODES[id];
    const btn = document.createElement('button');
    btn.type = 'button';
    btn.className = 'dep-chip' + (target.kind === 'main' ? ' is-main' : target.kind === 'trunk' ? ' is-trunk' : '');
    btn.textContent = target.title;
    btn.addEventListener('click', () => selectNode(id, true));
    box.appendChild(btn);
  });
}

function switchTab(tab) {
  const isNode = tab === 'node';
  document.getElementById('tab-node').classList.toggle('is-active', isNode);
  document.getElementById('tab-todos').classList.toggle('is-active', !isNode);
  document.getElementById('tab-node').setAttribute('aria-selected', String(isNode));
  document.getElementById('tab-todos').setAttribute('aria-selected', String(!isNode));
  document.getElementById('panel-node').classList.toggle('is-hidden', !isNode);
  document.getElementById('panel-todos').classList.toggle('is-hidden', isNode);
}

/* ============================================================================
   True Viewport Auto-Fit + Smooth Cursor/Pinch Zoom & Drag Pan
   ============================================================================ */
let committedZoom = 1;
let rafId = null;
let zoomCommitTimer = null;
let pendingCommit = false;

function flushTransform() {
  if (SUPPORTS_CSS_ZOOM && stagePan) {
    // 60fps GPU-composited pan (no layout reflow during drag)
    stagePan.style.transform = `translate3d(${Math.round(panX)}px, ${Math.round(panY)}px, 0)`;

    if (pendingCommit) {
      committedZoom = zoom;
      stageWorld.style.zoom = committedZoom.toFixed(4);
      stageWorld.style.transform = 'none';
      pendingCommit = false;
    } else if (Math.abs(zoom - committedZoom) > 0.0005) {
      // Smooth GPU scale while actively zooming; re-rasterize crisply right after pause
      const ratio = zoom / committedZoom;
      stageWorld.style.transform = `scale(${ratio.toFixed(4)})`;
      clearTimeout(zoomCommitTimer);
      zoomCommitTimer = setTimeout(() => applyTransform(true), 110);
    }
  } else {
    stageWorld.style.zoom = '';
    stageWorld.style.transform = `translate3d(${Math.round(panX)}px, ${Math.round(panY)}px, 0) scale(${zoom.toFixed(4)})`;
  }
  zoomReadout.textContent = `${Math.round(zoom * 100)}%`;
}

function applyTransform(immediate = false) {
  if (immediate) {
    pendingCommit = true;
    clearTimeout(zoomCommitTimer);
  }
  if (!rafId) {
    rafId = requestAnimationFrame(() => {
      rafId = null;
      flushTransform();
    });
  }
}

function fitToView() {
  const rect = canvasPane.getBoundingClientRect();
  if (rect.width < 20 || rect.height < 20) return;
  const pad = 20;
  const scaleX = (rect.width - pad * 2) / WORLD_W;
  const scaleY = (rect.height - pad * 2) / WORLD_H;
  zoom = Math.min(scaleX, scaleY, 1.15);
  panX = (rect.width - WORLD_W * zoom) / 2;
  panY = (rect.height - WORLD_H * zoom) / 2;
  applyTransform(true);
}

function setZoomAtClientPoint(nextZoom, clientX, clientY, immediate = false) {
  const rect = canvasPane.getBoundingClientRect();
  const cx = (clientX ?? (rect.left + rect.width / 2)) - rect.left;
  const cy = (clientY ?? (rect.top + rect.height / 2)) - rect.top;
  const clamped = Math.min(2.5, Math.max(0.22, nextZoom));
  const ratio = clamped / zoom;
  panX = cx - (cx - panX) * ratio;
  panY = cy - (cy - panY) * ratio;
  zoom = clamped;
  applyTransform(immediate);
}

function setupPanZoom() {
  const pointers = new Map();
  let lastPinchDist = null;
  let dragStart = null;

  canvasPane.addEventListener('pointerdown', (e) => {
    if (e.target.closest('.node-card')) return;
    pointers.set(e.pointerId, { x: e.clientX, y: e.clientY });
    canvasPane.setPointerCapture(e.pointerId);

    if (pointers.size === 1) {
      dragStart = { x: e.clientX, y: e.clientY, panX, panY };
      canvasPane.classList.add('is-panning');
    } else if (pointers.size === 2) {
      dragStart = null;
      const pts = Array.from(pointers.values());
      lastPinchDist = Math.hypot(pts[1].x - pts[0].x, pts[1].y - pts[0].y);
    }
  });

  canvasPane.addEventListener('pointermove', (e) => {
    if (!pointers.has(e.pointerId)) return;
    pointers.set(e.pointerId, { x: e.clientX, y: e.clientY });

    if (pointers.size === 1 && dragStart) {
      panX = dragStart.panX + (e.clientX - dragStart.x);
      panY = dragStart.panY + (e.clientY - dragStart.y);
      applyTransform();
    } else if (pointers.size === 2) {
      const pts = Array.from(pointers.values());
      const dist = Math.hypot(pts[1].x - pts[0].x, pts[1].y - pts[0].y);
      if (lastPinchDist && dist > 10) {
        const midX = (pts[0].x + pts[1].x) / 2;
        const midY = (pts[0].y + pts[1].y) / 2;
        setZoomAtClientPoint(zoom * (dist / lastPinchDist), midX, midY);
      }
      lastPinchDist = dist;
    }
  });

  const endPointer = (e) => {
    pointers.delete(e.pointerId);
    if (pointers.size < 2) lastPinchDist = null;
    if (pointers.size === 0) {
      dragStart = null;
      canvasPane.classList.remove('is-panning');
    }
    try { canvasPane.releasePointerCapture(e.pointerId); } catch (_) {}
  };
  canvasPane.addEventListener('pointerup', endPointer);
  canvasPane.addEventListener('pointercancel', endPointer);

  canvasPane.addEventListener('wheel', (e) => {
    e.preventDefault();
    const factor = e.deltaY < 0 ? 1.12 : 0.89;
    setZoomAtClientPoint(zoom * factor, e.clientX, e.clientY);
  }, { passive: false });

  document.getElementById('btn-zoom-in').addEventListener('click', () => setZoomAtClientPoint(zoom * 1.18, undefined, undefined, true));
  document.getElementById('btn-zoom-out').addEventListener('click', () => setZoomAtClientPoint(zoom / 1.18, undefined, undefined, true));
  document.getElementById('btn-fit').addEventListener('click', fitToView);
}

/* Wire up UI controls */
document.querySelectorAll('.filter-btn').forEach(btn => {
  btn.addEventListener('click', () => {
    activeFilter = btn.dataset.filter;
    renderState();
  });
});

document.getElementById('tab-node').addEventListener('click', () => switchTab('node'));
document.getElementById('tab-todos').addEventListener('click', () => switchTab('todos'));

const btnToggleSidebar = document.getElementById('btn-toggle-sidebar');
if (btnToggleSidebar) {
  btnToggleSidebar.addEventListener('click', () => {
    const hidden = workspaceEl.classList.toggle('is-sidebar-hidden');
    btnToggleSidebar.classList.toggle('is-active', hidden);
    btnToggleSidebar.textContent = hidden ? 'Show Panel' : 'Panel';
    setTimeout(fitToView, 220);
  });
}

const btnSheetToggle = document.getElementById('btn-sheet-toggle');
if (btnSheetToggle) {
  btnSheetToggle.addEventListener('click', () => {
    inspectorEl.classList.toggle('is-collapsed');
    renderState();
    setTimeout(fitToView, 220);
  });
}

/* Auto-fit on load and resize */
window.addEventListener('DOMContentLoaded', () => {
  initDiagram();
  setupPanZoom();
  renderState();
  fitToView();
});
window.addEventListener('resize', () => fitToView());
window.addEventListener('orientationchange', () => setTimeout(fitToView, 180));

/* Re-render all KaTeX math if KaTeX loads via fallback CDN */
window.__rerenderAllMath = () => {
  if (!window.katex) return;
  buildLanes();
  buildNodes();
  buildGlobalTodos();
  renderState();
};
