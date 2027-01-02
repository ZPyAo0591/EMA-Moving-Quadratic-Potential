/* V35: 29 results (20 core + 9 auxiliary F.1-F.9), synced to manuscript edeedaf. */
window.EMA_ROADMAP = (() => {
const LANES = [
  {
    "x": 20,
    "y": 18,
    "w": 244,
    "h": 606,
    "cls": "",
    "title": "I · Appendix A",
    "sub": "Moving potential · WD ($\\lambda>0$)"
  },
  {
    "x": 288,
    "y": 18,
    "w": 244,
    "h": 606,
    "cls": "",
    "title": "II · Appendix B",
    "sub": "Covariance, kernel & tracking lag"
  },
  {
    "x": 556,
    "y": 18,
    "w": 650,
    "h": 290,
    "cls": "lane-func",
    "title": "III-A · Appendix C — Functional Approximation",
    "sub": "Prediction diversity vs. tracking lag"
  },
  {
    "x": 556,
    "y": 330,
    "w": 650,
    "h": 294,
    "cls": "lane-stab",
    "title": "III-B · Appendix D — Generalization & Stability",
    "sub": "Retained exposure · WD ($\\lambda>\\rho\\ge0$)"
  },
  {
    "x": 1230,
    "y": 18,
    "w": 540,
    "h": 606,
    "cls": "lane-final",
    "title": "IV · Appendix E — Minimax-Optimal Decay Schedules",
    "sub": "Shape (E.1) + scale (E.3) → E.4 → E.5 → Algorithm 1"
  },
  {
    "x": 20,
    "y": 648,
    "w": 1750,
    "h": 284,
    "cls": "lane-aux",
    "title": "V · Appendix F — Auxiliary Lemma Bank",
    "sub": "9 lemmas (F.1–F.9) · Select a lemma to reveal the results it supports"
  }
];

const NODES = {
  /* Stage I: Appendix A (5) */
  A1: {
    id: 'A1', name: 'Definition A.1', shortDesc: 'Optimization & EMA dynamics',
    math: '$\\bm{w}_{t+1}=(1-\\alpha_t\\lambda)\\bm{w}_t-\\alpha_t\\bm{o}_t$',
    formula: '\\bm{w}_{t+1}=(1-\\alpha_t\\lambda)\\bm{w}_t-\\alpha_t\\bm{o}_t,\\qquad \\widetilde{\\bm{w}}_{t+1}=\\beta_t\\widetilde{\\bm{w}}_t+(1-\\beta_t)\\bm{w}_{t+1}',
    x: 38, y: 92, w: 208, h: 88, kind: 'main', pillar: 'opt', stage: 'Stage I · Appendix A', badge: 'Core Result',
    desc: 'Unified update formulation covering SGD with weight decay and AdamW simultaneously, paired with an arbitrary deterministic EMA schedule $\\beta_t \\in [0,1)$.'
  },
  A2: {
    id: 'A2', name: 'Assumption A.2', shortDesc: 'Regularity & local weak convexity',
    math: 'Decoupled WD $\\lambda>0$, local $\\rho$',
    formula: '\\bm{x}\\mapsto \\mathcal{L}(\\bm{x})+\\frac{\\rho}{2}\\|\\bm{x}\\|_2^2\\ \\text{convex on }\\mathbb{W}',
    x: 38, y: 196, w: 208, h: 88, kind: 'main', pillar: 'opt', stage: 'Stage I · Appendix A', badge: 'Core Result',
    desc: 'Core regularity conditions shared across SGD and AdamW without global strong convexity: lower-boundedness, $(L_0,L_1)$-smoothness, independent minibatch variance, and local $\\rho$-weak convexity.'
  },
  A3: {
    id: 'A3', name: 'Lemma A.3', shortDesc: 'EMA historical expansion',
    math: '$\\widetilde{\\bm{w}}_T = \\sum_{t=0}^T q_{T,t}\\bm{w}_t$',
    formula: '\\widetilde{\\bm{w}}_T = \\sum_{t=0}^T q_{T,t}\\bm{w}_t,\\qquad \\widetilde{\\bm{w}}_T-\\bm{w}_T = \\sum_{t=0}^{T-1}\\alpha_t\\beta_{t:T}\\bm{u}_t',
    x: 38, y: 300, w: 208, h: 88, kind: 'trunk', pillar: 'opt', stage: 'Stage I · Appendix A', badge: 'Supporting Bridge',
    desc: 'Exact algebraic expansion expressing EMA weights $q_{T,t}$ and tracking lag $\\widetilde{\\bm{w}}_T - \\bm{w}_T$ in terms of step increments and retention products $\\beta_{t:T}$.'
  },
  A4: {
    id: 'A4', name: 'Property A.4', shortDesc: 'Variational characterization',
    math: 'GD on $\\phi_t(\\bm{z})$ with step $1-\\beta_t$',
    formula: '\\widetilde{\\bm{w}}_{t+1}=\\widetilde{\\bm{w}}_t-(1-\\beta_t)\\nabla\\phi_t(\\widetilde{\\bm{w}}_t),\\quad \\phi_t(\\bm{z})=\\tfrac{1}{2}\\|\\bm{z}-\\bm{w}_{t+1}\\|_2^2',
    x: 38, y: 404, w: 208, h: 88, kind: 'main', pillar: 'opt', stage: 'Stage I · Appendix A', badge: 'Headline Lens',
    desc: 'Paper headline mechanism: every deterministic EMA update is exact gradient descent on a moving quadratic potential $\\phi_t$, with equivalent proximal interpretation.'
  },
  A5: {
    id: 'A5', name: 'Property A.5', shortDesc: 'Optimizer update bounds',
    math: 'Projection-free $\\|\\bm{w}_t\\|\\le R$',
    formula: '\\|\\bm{w}_t\\| \\le \\max\\{\\|\\bm{w}_0\\|,\\, B_o/\\lambda\\} =: R',
    x: 38, y: 508, w: 208, h: 88, kind: 'main', pillar: 'opt', stage: 'Stage I · Appendix A', badge: 'Core Result',
    desc: 'Instantiates SGD, Momentum, Clipped SGD, and AdamW into the unified framework, establishing projection-free invariant ball boundedness under decoupled weight decay $\\lambda > 0$.'
  },

  /* Stage II: Appendix B (4) */
  B1: {
    id: 'B1', name: 'Lemma B.1', shortDesc: 'Pathwise tracking bounds',
    math: '$\\|\\widetilde{\\bm{w}}_T-\\bm{w}_T\\|\\le\\sum \\alpha_t G_t\\beta_{t:T}$',
    formula: '\\|\\widetilde{\\bm{w}}_T-\\bm{w}_T\\|\\le\\sum_{t=0}^{T-1}\\alpha_t G_t\\beta_{t:T}',
    x: 306, y: 110, w: 208, h: 92, kind: 'trunk', pillar: 'opt', stage: 'Stage II · Appendix B', badge: 'Supporting Bridge',
    desc: 'Sharp worst-case pathwise tracking bound and domain-diameter refinement, supplying the lag term for both functional approximation and the schedule-independent lag bound.'
  },
  B2: {
    id: 'B2', name: 'Proposition B.2', shortDesc: 'Historical covariance & potential',
    math: '$Q_T(\\widetilde{\\bm{w}}_T;\\bm{H})=\\tfrac{1}{2}\\operatorname{tr}(\\bm{H}\\bm{\\Sigma}_T)$',
    formula: 'Q_T(\\bm{z};\\bm{H}) = \\tfrac{1}{2}\\|\\bm{z}-\\widetilde{\\bm{w}}_T\\|_{\\bm{H}}^2 + \\tfrac{1}{2}\\operatorname{tr}(\\bm{H}\\bm{\\Sigma}_T)',
    x: 306, y: 240, w: 208, h: 92, kind: 'main', pillar: 'opt', stage: 'Stage II · Appendix B', badge: 'Core Result',
    desc: 'Central variational identity decomposing the historical quadratic potential $Q_T$ into tracking error plus the weighted trajectory covariance $\\bm{\\Sigma}_T$, with $c_T = Q_T(\\widetilde{\\bm{w}}_T;\\bm{I})$.'
  },
  B3: {
    id: 'B3', name: 'Theorem B.3', shortDesc: 'Sharp historical kernel bounds',
    math: '$\\lambda_{\\min}(\\bm{M}_T),\\,\\lambda_{\\max}(\\bm{M}_T)$',
    formula: '\\lambda_{\\min}(\\bm{M}_T)\\,\\bm{E}_T \\preceq \\bm{\\Sigma}_T \\preceq \\lambda_{\\max}(\\bm{M}_T)\\,\\bm{E}_T',
    x: 306, y: 370, w: 208, h: 92, kind: 'trunk', pillar: 'opt', stage: 'Stage II · Appendix B', badge: 'Supporting Bridge',
    desc: 'Exact tridiagonal spectral characterization of the normalized EMA kernel $\\bm{M}_T$, yielding tight two-sided bounds on historical directional dispersion for arbitrary schedules.'
  },
  B4: {
    id: 'B4', name: 'Theorem B.4', shortDesc: 'Conditional tracking & dispersion',
    math: '$\\E c_T$ & $\\varepsilon$-free AdamW moments',
    formula: '\\E[\\|\\bm{e}_T\\|_2^2] \\text{ and } \\E[c_T] \\text{ via } (q_{T,t},\\, \\beta_{t:T},\\, \\sigma_t^2)',
    x: 306, y: 500, w: 208, h: 92, kind: 'main', pillar: 'opt', stage: 'Stage II · Appendix B', badge: 'Core Result',
    desc: 'Finite-time conditional second-moment bounds on tracking error and historical potential $c_T$, holding uniformly for SGD and $\\varepsilon$-free preconditioned AdamW updates.'
  },

  /* Stage III-A: Appendix C (3) */
  C1: {
    id: 'C1', name: 'Lemma C.1', shortDesc: 'Predictive representation',
    math: "$\\|f(x;\\widetilde{\\bm w}_T)-\\bar f_T(x)\\|_2\\le M(x)c_T$",
    formula: "\\|f(x;\\widetilde{\\bm w}_T)-\\bar f_T(x)\\|_2\\le M(x)Q_T(\\widetilde{\\bm w}_T;\\bm H)",
    x: 574, y: 130, w: 190, h: 100, kind: 'trunk', pillar: 'func', stage: 'Stage III-A · Appendix C', badge: 'Supporting Bridge',
    desc: "Under the predictor curvature condition of Lemma C.1, Eq. (C.2) bounds the EMA predictor's discrepancy from the historical prediction ensemble by $M(x)Q_T(\\widetilde{\\bm w}_T;\\bm H)$. For $\\bm H=\\bm I$, this reduces to $M(x)c_T$."
  },
  C2: {
    id: 'C2', name: 'Theorem C.2', shortDesc: 'Pathwise risk comparison',
    math: 'Diversity gain vs. tracking lag',
    formula: "L_\\nu(\\bm w_T)-L_\\nu(\\widetilde{\\bm w}_T)\\ge(\\mu s_{\\min}^2-m_\\nu)Q_T(\\widetilde{\\bm w}_T;\\bm H)-p_T(\\nu)",
    x: 786, y: 130, w: 190, h: 100, kind: 'main', pillar: 'func', stage: 'Stage III-A · Appendix C', badge: 'Core Result',
    desc: "Under the strong-convexity, smoothness and historical secant conditions of Theorem C.2, Eq. (C.18) gives a sufficient condition for lower terminal population risk: the historical diversity contribution must exceed objective lag and the prediction representation error."
  },
  C3: {
    id: 'C3', name: 'Theorem C.3', shortDesc: 'Correlated prediction decay',
    math: 'Controlled by $\\chi_T^\\star(r) \\to 0$',
    formula: '\\mathcal{E}_\\nu(\\bar{f}_T) \\text{ decays at rate governed by } \\chi_T^\\star(r)',
    x: 998, y: 130, w: 190, h: 100, kind: 'trunk', pillar: 'func', stage: 'Stage III-A · Appendix C', badge: 'Supporting Bridge',
    desc: 'Quantifies finite-time predictive variance reduction under temporally correlated SGD/AdamW trajectories through the correlation kernel $\\chi_T^\\star(r)$.'
  },

  /* Stage III-B: Appendix D (3) */
  D1: {
    id: 'D1', name: 'Theorem D.1', shortDesc: 'Sample influence propagation',
    math: '$|\\widetilde{\\gamma}_T|\\le \\tfrac{L_\\ell}{N}\\sum \\zeta_s H_{T,s}(\\bm{r})$',
    formula: '|\\widetilde{\\gamma}_T| \\le \\frac{L_\\ell}{N}\\sum_{s=0}^{T-1}\\zeta_s H_{T,s}(\\bm{r})',
    x: 574, y: 442, w: 190, h: 100, kind: 'trunk', pillar: 'stab', stage: 'Stage III-B · Appendix D', badge: 'Supporting Bridge',
    desc: 'Establishes both first-moment generalization propagation (using sample-averaged perturbation $\\bar{d}_t$ and scalar $\\zeta_t$) and sharp Euclidean second-moment temporal cancellation via the retained response kernel $H_{T,s}(r)$.'
  },
  D2: {
    id: 'D2', name: 'Theorem D.2', shortDesc: 'High-probability generalization',
    math: 'Retained exposure $M_{T,1}, M_{T,2}$',
    formula: "\\begin{aligned}|L_P(\\widetilde{\\bm w}_T)-L_S(\\widetilde{\\bm w}_T)|\\le{}&84L_\\ell\\log(e^2/\\delta)\\left[\\frac{M_{T,1}^2}{N^2}+\\frac{1}{N}\\Bigl\\|\\bm x-\\frac{M_{T,1}}{N}\\bm 1\\Bigr\\|_2^2\\right]^{1/2}\\\\&+B\\sqrt{\\frac{\\log(e^2/\\delta)}{N}}+\\frac{2B\\log(e^2/\\delta)}{N}.\\end{aligned}",
    x: 786, y: 442, w: 190, h: 100, kind: 'main', pillar: 'stab', stage: 'Stage III-B · Appendix D', badge: 'Core Result',
    desc: "Controls the generalization gap with probability at least $1-\\delta-\\eta$ under bounded loss and uniform sensitivity. Centered retained exposure is bounded under both with-replacement sampling and independent per-epoch random reshuffling."
  },
  D3: {
    id: 'D3', name: 'Corollary D.3', shortDesc: 'WD stability regimes',
    math: '$r = 1 - \\alpha(\\lambda - \\rho) < 1$',
    formula: 'r = 1 - \\alpha(\\lambda - \\rho) \\in [0,1),\\quad M_{T,2} \\lesssim \\frac{G^2}{b(\\lambda-\\rho)^2}\\min\\{\\alpha(\\lambda-\\rho),\\, q_T^{(2)}\\}',
    x: 998, y: 442, w: 190, h: 100, kind: 'main', pillar: 'stab', stage: 'Stage III-B · Appendix D', badge: 'Core Result',
    desc: 'Derives contractive minibatch SGD stability from decoupled weight decay $\\lambda > \\rho \\ge 0$ (no global strong convexity), showing how EMA suppresses stochastic exposure variance via $q_T^{(2)}$.'
  },

  /* Stage IV: Appendix E (5 — E1, E2, E3, E5, ALG1) */
  E1: {
    id: 'E1', name: 'Proposition E.1', shortDesc: 'Minimax suffix scaling (Law 2)',
    math: "$1-\\beta_{T-1}^\\star\\asymp T^{-p/2}$ ($0<p<2$)",
    formula: "1-\\beta_{T-1}^\\star=\\begin{cases}\\frac1M+\\frac{c(M-1)}2=\\sqrt{2c}+O(c),&p=0,\\ T\\ge M\\\\ \\sqrt{2c}\\,T^{-p/2}(1+o(1)),&0<p<2\\\\ \\frac{u-1}{(u-1-\\log u)T}(1+o(1)),&p=2.\\end{cases}",
    x: 1248, y: 130, w: 224, h: 100, kind: 'main', pillar: 'sched', stage: 'Stage IV · Appendix E', badge: 'Shape Law 2',
    desc: "Eq. (E.1) minimizes the Schur-relaxed risk-lag functional on the simplex. Its unique optimum has suffix support and successive weight increments $(1-r)\\vartheta_t/[(1+r)(\\mu s_{\\min}^2-m_P)V]$. In Eq. (E.2), $c=(1-r)\\vartheta_0/[(1+r)(\\mu s_{\\min}^2-m_P)V]$, $cM(M-1)<2\\le cM(M+1)$ and $u>1$ solves $u-1-\\log u=c^{-1}$. The $O(c)$ term is as $c\\to0$. The boundary solution $2/(t+2)$ is not Algorithm 1. Remark E.2 (E.6) establishes a positive worst-case surrogate optimality gap when task-specific minimizers differ."
  },
  E2: {
    id: 'E2', name: 'Proposition E.3', shortDesc: 'One-pass stability calibration (Law 1)',
    math: '$1-\\beta_\\infty = \\frac{2b}{N+b},\\ q_\\infty^{(2)}=\\frac{b}{N}$',
    formula: "1-\\beta_\\infty=\\frac{2b}{N+b},\\qquad q_\\infty^{(2)}=\\frac{b}{N},\\qquad \\beta_\\infty=\\frac{N-b}{N+b},\\qquad \\tau_\\infty=\\frac{N-b}{2b}",
    x: 1248, y: 442, w: 224, h: 100, kind: 'main', pillar: 'sched', stage: 'Stage IV · Appendix E', badge: 'Scale Law 1',
    desc: "Eq. (E.8)–(E.9) give the one-pass stability calibration in any constant-parameter contractive minibatch setting ($N\\ge 2, 1\\le b\\le N$). Minimizing stationary mean lag subject to matching the single-pass uniform WR exposure variance yields $\\beta_\\infty=(N-b)/(N+b)$, $1-\\beta_\\infty=2b/(N+b)$, $q_\\infty^{(2)}=b/N$, and finite-sample high-probability bounds for both WR and RR (sharpened by $(1+\\beta_\\infty^{N/b})/2 < (1+e^{-2})/2$ under RR when $m=N/b\\in\\mathbb{N}$, vanishing at $b=N$)."
  },
  E3: {
    id: 'E3', name: 'Proposition E.4', shortDesc: 'Finite-time mass, forgetting & lag',
    math: '$\\frac1T\\le q_T^{(2)}\\le \\frac{b}{N}+\\frac{1-b/N}{n_{T-1}}$',
    formula: "\\begin{gathered}1-\\beta_t=\\max\\left\\{\\frac{a_t}{n_t},\\;\\frac{2b}{N+b}\\,a_t\\right\\},\\\\ \\frac1T\\le q_T^{(2)}\\le\\frac{b}{N}+\\frac{1-b/N}{n_{T-1}},\\qquad \\beta_{m:T}\\le\\frac{n_{m-1}}{n_{T-1}}\\quad(0\\le m<T).\\end{gathered}",
    x: 1510, y: 148, w: 242, h: 108, kind: 'main', pillar: 'sched', stage: 'Stage IV · Appendix E', badge: 'Core Synthesis',
    desc: "Eq. (E.13)–(E.20). With $a_t=\\sqrt{\\alpha_t/\\max_{s\\le t}\\alpha_s}$, $n_t=\\sum_{k=0}^t a_k$, and $1-\\beta_\\infty=2b/(N+b)$, the horizon-free floor schedule initializes with $\\beta_0=0$, freezes at $\\alpha_t=0$, and satisfies the finite-time mass bound (Eq. E.14), forgetting bound, tracking lag bound $\\beta_\\infty/(1-\\beta_\\infty)$ ($b\\le N/3$), and $(2,3/2)$-bicriteria and $9/8$ oracle asymptotic optimality ($b<N/3$)."
  },
  E5: {
    id: 'E5', name: 'Proposition E.5', shortDesc: 'Square-root minimax balancing',
    math: '$1-\\beta_t=\\frac{n_t-n_{t-1}}{n_t}\\max\\{1,\\gamma\\sqrt{\\frac{2bn_t}{N+b}}\\}$',
    formula: "\\begin{gathered}1-\\beta_t=\\frac{n_t-n_{t-1}}{n_t}\\max\\!\\left\\{1,\\,\\gamma\\sqrt{\\frac{2b\\,n_t}{N+b}}\\right\\},\\\\ q_T^{(2)}\\le\\max\\!\\left\\{\\frac{1}{n_{T-1}},\\,\\gamma\\sqrt{\\frac{2b}{(N+b)n_{T-1}}}\\right\\},\\qquad \\frac{1}{\\max_{s<T}\\alpha_s}\\sum_{t=0}^{T-1}\\alpha_t\\beta_{t:T}\\le\\frac{1}{\\gamma}\\sqrt{\\frac{(N+b)n_{T-1}}{2b}}.\\end{gathered}",
    x: 1510, y: 300, w: 242, h: 112, kind: 'main', pillar: 'sched', stage: 'Stage IV · Appendix E', badge: 'Minimax Refinement',
    desc: "Eq. (E.23)–(E.24). Replacing the constant floor in Eq. (E.13) with a square-root floor balances stability mass and tracking lag at the optimal $O(((1-\\beta_\\infty)T)^{-1/2})$ rate. Under $\\max\\{\\|\\bm{q}\\|_2^2/q_\\infty^{(2)},\\,\\varrho\\,\\tau_T(\\bm{q})/T\\}$ ($\\varrho\\in[0,1]$), $\\gamma=1$ is asymptotically Risk-Minimax on $(0,1]$, while $\\gamma^\\star=\\frac{\\sqrt{11}-\\sqrt{2}}{3}\\sqrt{1+b/N}$ is uniquely asymptotically Regret-Minimax."
  },
  ALG1: {
    id: 'ALG1', name: 'Algorithm 1', shortDesc: 'Hyperparameter-Free Risk- / Regret-Minimax EMA',
    math: '$\\gamma\\in\\{1,\\,\\gamma^\\star\\}$, Eq. (E.23)',
    formula: "1-\\beta_t\\gets\\frac{n_t-n_{t-1}}{n_t}\\max\\!\\left\\{1,\\,\\gamma\\sqrt{\\frac{2b\\,n_t}{N+b}}\\right\\},\\qquad \\gamma\\in\\left\\{1,\\,\\frac{\\sqrt{11}-\\sqrt{2}}{3}\\sqrt{1+b/N}\\right\\}",
    x: 1510, y: 456, w: 242, h: 124, kind: 'main', pillar: 'sched', stage: 'Stage IV · Appendix E', badge: 'Headline Deliverable',
    desc: "Hyperparameter-Free Risk- / Regret-Minimax EMA Schedule (Eq. E.23). Initialize $\\widetilde{\\bm w}_0=\\bm w_0$, $n_{-1}=0$, and choose $\\gamma=1$ (Risk-Minimax) or $\\gamma^\\star=\\frac{\\sqrt{11}-\\sqrt{2}}{3}\\sqrt{1+b/N}$ (Regret-Minimax; simplified branch $\\frac{\\sqrt{22}-2}{3}\\sqrt{bn_t/N}$). At each step update $n_t\\gets n_{t-1}+\\sqrt{\\alpha_t/\\max_{s\\le t}\\alpha_s}$, compute $1-\\beta_t$, and update $\\widetilde{\\bm w}_{t+1}$. Reduces to weighted Polyak–Ruppert averaging for $n_t\\le\\gamma^{-2}(1-\\beta_\\infty)^{-1}$ and freezes when $\\alpha_t=0$."
  },

  /* Stage V: Appendix F Auxiliary Lemmas (9: F1-F9) */
  F1: { id: 'F1', name: 'Lemma F.1', shortDesc: 'Weighted second moment identities', math: 'Parallel-axis & pairwise', formula: '\\sum p_i(\\bm{x}_i-\\bm{z})(\\bm{x}_i-\\bm{z})^\\top = \\bm{\\Sigma} + (\\bar{\\bm{x}}-\\bm{z})(\\bar{\\bm{x}}-\\bm{z})^\\top', x: 38, y: 712, w: 330, h: 94, kind: 'aux', pillar: 'opt', stage: 'Stage V · Appendix F', badge: 'Auxiliary Lemma', desc: 'Exact parallel-axis and pairwise weighted covariance identities underpinning Proposition B.2 and Lemma C.1.' },
  F2: { id: 'F2', name: 'Lemma F.2', shortDesc: 'Conditional second moments', math: 'Hilbert bias-variance split', formula: '\\E\\|\\bm{x}-\\bm{y}\\|_2^2 = \\|\\E[\\bm{x}\\mid\\mathcal{G}]-\\bm{y}\\|_2^2 + \\E\\|\\bm{x}-\\E[\\bm{x}\\mid\\mathcal{G}]\\|_2^2', x: 384, y: 712, w: 330, h: 94, kind: 'aux', pillar: 'opt', stage: 'Stage V · Appendix F', badge: 'Auxiliary Lemma', desc: 'Conditional bias-variance decomposition in Hilbert space used in Theorem B.4 and Theorem C.3.' },
  F3: { id: 'F3', name: 'Lemma F.3', shortDesc: 'Retained scalar response', math: 'Unrolling $d_{t+1}\\le r_t d_t+u_t$', formula: '\\sum_{t=1}^T q_{T,t} d_t \\le \\sum_{s=0}^{T-1} u_s H_{T,s}(\\bm{r})', x: 730, y: 712, w: 330, h: 94, kind: 'aux', pillar: 'stab', stage: 'Stage V · Appendix F', badge: 'Auxiliary Lemma', desc: 'Unrolls linear scalar stability recursions through EMA weights into the retained response kernel $H_{T,s}(\\bm{r})$ for Theorems D.1 and D.2.' },
  F4: { id: 'F4', name: 'Lemma F.4', shortDesc: 'Temporal correlation kernel', math: '$\\chi_T^\\star(r) \\le \\frac{1+r}{1-r}q_T^{(2)}$', formula: '\\chi_T^\\star(r) = \\sum_{s,t\\ge 1} q_{T,s}q_{T,t} r^{|s-t|} \\le \\frac{1+r}{1-r} q_T^{(2)}', x: 1076, y: 712, w: 330, h: 94, kind: 'aux', pillar: 'func', stage: 'Stage V · Appendix F', badge: 'Auxiliary Lemma', desc: 'Bounds the temporal correlation kernel by $q_T^{(2)}$ (using late-time upper bound $\\beta_{\\max}<1$), directly supporting Theorem C.3 and Proposition E.4.' },
  F5: { id: 'F5', name: 'Lemma F.5', shortDesc: 'Mass of the retained impulse response', math: '$\\sum H_{T,s}(r)^2 \\le \\min\\{\\frac{1}{1-r^2},\\frac{q_T^{(2)}}{(1-r)^2}\\}$', formula: '\\sum_{s=0}^{T-1} H_{T,s}(r)^2 \\le \\min\\!\\left\\{\\frac{1}{1-r^2},\\;\\frac{q_T^{(2)}}{(1-r)^2}\\right\\}', x: 1422, y: 712, w: 330, h: 94, kind: 'aux', pillar: 'stab', stage: 'Stage V · Appendix F', badge: 'Auxiliary Lemma', desc: 'Exact $\\ell_1$ and $\\ell_2$ mass bounds on $H_{T,s}(r)$ supporting Theorem D.1 and converting contraction into the $q_T^{(2)}$ reduction in Corollary D.3.' },
  F6: { id: 'F6', name: 'Lemma F.6', shortDesc: 'Replace-one generalization identity', math: '$\\widetilde{\\gamma}_T = \\frac{1}{N}\\sum_i \\E[\\ell(\\widetilde{\\bm{w}}_{T,i};Z_i)-\\ell(\\widetilde{\\bm{w}}_T;Z_i)]$', formula: '\\widetilde{\\gamma}_T = \\frac{1}{N}\\sum_{i=1}^N \\E\\bigl[\\ell(\\widetilde{\\bm{w}}_{T,i};Z_i)-\\ell(\\widetilde{\\bm{w}}_T;Z_i)\\bigr]', x: 99, y: 820, w: 380, h: 94, kind: 'aux', pillar: 'stab', stage: 'Stage V · Appendix F', badge: 'Auxiliary Lemma', desc: 'Standard replace-one generalization identity linking expected generalization gap to paired iterate differences in Theorem D.1.' },
  F7: { id: 'F7', name: 'Lemma F.7', shortDesc: 'Exact variance & 2nd-moment concentration', math: 'Isotropic centered sums', formula: '\\operatorname{Var}(\\|\\bm{x}-\\bar{x}\\bm{1}\\|_2^2) \\le \\frac{2}{N-1}(\\E\\|\\bm{x}-\\bar{x}\\bm{1}\\|_2^2)^2', x: 503, y: 820, w: 380, h: 94, kind: 'aux', pillar: 'stab', stage: 'Stage V · Appendix F', badge: 'Auxiliary Lemma', desc: 'Exact variance and second-moment concentration of isotropic centered sums powering exposure concentration in Lemmas F.8, F.9 and Proposition E.3.' },
  F8: { id: 'F8', name: 'Lemma F.8', shortDesc: 'Concentration of retained exposure (WR)', math: 'With-replacement tail bound', formula: '\\Bigl\\|\\bm{x}-\\frac{M_{T,1}}{N}\\bm{1}\\Bigr\\|_2^2 \\le \\Bigl(1+\\sqrt{\\frac{2}{\\eta(N-1)}}\\Bigr)(1-1/N)M_{T,2}', x: 907, y: 820, w: 380, h: 94, kind: 'aux', pillar: 'stab', stage: 'Stage V · Appendix F', badge: 'Auxiliary Lemma', desc: 'High-probability concentration of the retained sample exposure vector under with-replacement minibatch sampling for Theorem D.2 and Proposition E.3.' },
  F9: { id: 'F9', name: 'Lemma F.9', shortDesc: 'Exposure concentration under RR', math: 'Random-reshuffling tail bound', formula: '\\mathbb{E}[\\mathcal{V}_T] \\le \\frac{1+\\beta_\\infty^{N/b}}{2N^2} < \\frac{1+e^{-2}}{2N^2}\\ (\\beta=\\beta_\\infty)', x: 1311, y: 820, w: 380, h: 94, kind: 'aux', pillar: 'stab', stage: 'Stage V · Appendix F', badge: 'Auxiliary Lemma', desc: 'High-probability exposure concentration under independent per-epoch random reshuffling for Theorem D.2 and Proposition E.3.' }
};

const VISIBLE_EDGES = [
  /* Stage I internal */
  { from: 'A1', to: 'A3', kind: 'trunk', curve: 'left-inner' },
  { from: 'A3', to: 'A4', kind: 'main' },
  { from: 'A1', to: 'A5', kind: 'main', curve: 'left-outer' },
  { from: 'A2', to: 'A5', kind: 'main', curve: 'right-inner' },

  /* Stage I -> Stage II & Stage II internal */
  { from: 'A3', to: 'B1', kind: 'trunk' },
  { from: 'A4', to: 'B2', kind: 'main' },
  { from: 'B1', to: 'B3', kind: 'trunk', curve: 'left-inner' },
  { from: 'B2', to: 'B3', kind: 'trunk' },
  { from: 'B3', to: 'B4', kind: 'main' },
  { from: 'A5', to: 'B4', kind: 'main' },

  /* Stage II -> Stage III-A (Functional Branch) */
  { from: 'B2', to: 'C1', kind: 'trunk' },
  { from: 'B3', to: 'C1', kind: 'trunk' },
  { from: 'C1', to: 'C2', kind: 'main' },
  { from: 'C2', to: 'C3', kind: 'trunk' },
  { from: 'B4', to: 'C3', kind: 'trunk', curve: 'mid-corridor' },
  { from: 'C2', to: 'E1', kind: 'main', curve: 'top-arch' },

  /* Stage I/II -> Stage III-B (Stability Branch) */
  { from: 'A5', to: 'D1', kind: 'trunk', curve: 'bottom-bypass' },
  { from: 'D1', to: 'D2', kind: 'main' },
  { from: 'D2', to: 'D3', kind: 'main' },
  { from: 'D3', to: 'E2', kind: 'main' },

  /* Stage IV synthesis: E1 + E2 (+ B1 lag) -> E3 -> E5 -> Algorithm 1 */
  { from: 'E1', to: 'E3', kind: 'main' },
  { from: 'E2', to: 'E3', kind: 'main' },
  { from: 'B1', to: 'E3', kind: 'trunk', curve: 'skyway' },
  { from: 'E3', to: 'E5', kind: 'main' },
  { from: 'E5', to: 'ALG1', kind: 'main' }
];

const AUX_LINKS = [
  ['F1', 'B2'], ['F1', 'C1'],
  ['F2', 'B4'], ['F2', 'C3'],
  ['F3', 'D1'], ['F3', 'D2'],
  ['F4', 'C3'], ['F4', 'E3'],
  ['F5', 'D1'], ['F5', 'D3'],
  ['F6', 'D1'],
  ['F7', 'F8'], ['F7', 'F9'], ['F7', 'E2'],
  ['F8', 'D2'], ['F8', 'E2'],
  ['F9', 'D2'], ['F9', 'E2']
];

const ADDITIONAL_LINKS = [['E1', 'E5'], ['E2', 'E5'], ['E1', 'ALG1'], ['E2', 'ALG1']];
const GRAPH_EDGES = [
  ...VISIBLE_EDGES,
  ...[...ADDITIONAL_LINKS, ...AUX_LINKS].map(([from, to]) => ({ from, to, kind: 'trunk', extra: true }))
];
const PARENTS = {}, CHILDREN = {};
Object.keys(NODES).forEach(id => { PARENTS[id] = new Set(); CHILDREN[id] = new Set(); });
GRAPH_EDGES.forEach(({ from, to }) => { PARENTS[to].add(from); CHILDREN[from].add(to); });

const EDGE_ROUTES = {
  "A1:A3": "M 38 155 L 32.20 155.00 Q 28 155 28.00 159.20 L 28.00 335.80 Q 28 340 32.20 340.00 L 38 340",
  "A3:A4": "M 142 388 L 142 404",
  "A1:A5": "M 38 120 L 21.00 120.00 Q 12 120 12.00 129.00 L 12.00 541.00 Q 12 550 21.00 550.00 L 38 550",
  "A2:A5": "M 246 240 L 254.12 240.00 Q 260 240 260.00 245.88 L 260.00 564.12 Q 260 570 254.12 570.00 L 246 570",
  "A3:B1": "M 246 322 C 279.0 322 273.0 154 306 154",
  "A4:B2": "M 246 448 C 279.0 448 273.0 286 306 286",
  "B1:B3": "M 306 184 L 294.40 184.00 Q 286 184 286.00 192.40 L 286.00 405.60 Q 286 414 294.40 414.00 L 306 414",
  "B2:B3": "M 410 332 L 410 370",
  "B3:B4": "M 410 462 L 410 500",
  "A5:B4": "M 246 530 C 279.0 530 273.0 546 306 546",
  "B2:C1": "M 514 274 C 547.0 274 541.0 160 574 160",
  "B3:C1": "M 514 404 L 538.00 404.00 Q 550 404 550.00 392.00 L 550.00 211.08 Q 550 201 560.08 201.00 L 574 201",
  "C1:C2": "M 764 180 L 786 180",
  "C2:C3": "M 976 180 L 998 180",
  "B4:C3": "M 514 530 L 527.34 530.00 Q 537 530 537.00 520.34 L 537.00 328.00 Q 537 315 550.00 315.00 L 1080.00 315.00 Q 1093 315 1093.00 302.00 L 1093 230",
  "C2:E1": "M 881 130 L 881.00 113.00 Q 881 101 893.00 101.00 L 1348.00 101.00 Q 1360 101 1360.00 113.00 L 1360 130",
  "A5:D1": "M 142 596 L 142.00 606.44 Q 142 614 149.56 614.00 L 557.00 614.00 Q 565 614 565.00 606.00 L 565.00 523.78 Q 565 520 568.78 520.00 L 574 520",
  "D1:D2": "M 764 492 L 786 492",
  "D2:D3": "M 976 492 L 998 492",
  "D3:E2": "M 1188 492 L 1248 492",
  "E1:E3": "M 1472 180 L 1510 180",
  "E2:E3": "M 1472 464 L 1488.00 464.00 Q 1494 464 1494.00 458.00 L 1494.00 236.00 Q 1494 230 1500.00 230.00 L 1510 230",
  "B1:E3": "M 514 130 L 531.00 130.00 Q 541 130 541.00 120.00 L 541.00 18.00 Q 541 8 551.00 8.00 L 1208.00 8.00 Q 1218 8 1218.00 18.00 L 1218.00 79.00 Q 1218 89 1228.00 89.00 L 1621.00 89.00 Q 1631 89 1631.00 99.00 L 1631 148",
  "E3:E5": "M 1631 256 L 1631 300",
  "E5:ALG1": "M 1631 412 L 1631 456",
  "E1:E5": "M 1423 230 L 1423.00 326.00 Q 1423 332 1429.00 332.00 L 1510 332",
  "E2:E5": "M 1472 486 L 1492.00 486.00 Q 1498 486 1498.00 480.00 L 1498.00 386.00 Q 1498 380 1504.00 380.00 L 1510 380",
  "E1:ALG1": "M 1400 230 L 1400.00 420.00 Q 1400 426 1406.00 426.00 L 1478.00 426.00 Q 1484 426 1484.00 432.00 L 1484.00 548.00 Q 1484 554 1490.00 554.00 L 1510 554",
  "E2:ALG1": "M 1472 518 L 1510 518",
  "F1:B2": "M 38 733 L 28.00 733.00 Q 24 733 24.00 729.00 L 24.00 396.00 Q 24 392 28.00 392.00 L 298.00 392.00 Q 302 392 302.00 388.00 L 302.00 314.00 Q 302 312 304.00 312.00 L 306 312",
  "F1:C1": "M 368 785 L 372.00 785.00 Q 376 785 376.00 789.00 L 376.00 806.00 Q 376 810 380.00 810.00 L 602.00 810.00 Q 606 810 606.00 806.00 L 606.00 550.00 Q 606 546 602.00 546.00 L 564.00 546.00 Q 560 546 560.00 542.00 L 560.00 212.00 Q 560 208 564.00 208.00 L 574 208",
  "F2:B4": "M 468 712 L 468 592",
  "F2:C3": "M 541 712 L 541.00 238.00 Q 541 234 545.00 234.00 L 1038.00 234.00 Q 1040 234 1040.00 232.00 L 1040 230",
  "F3:D1": "M 820 712 L 820.00 556.00 Q 820 552 816.00 552.00 L 726.00 552.00 Q 722 552 722.00 548.00 L 722 542",
  "F3:D2": "M 934 712 L 934 542",
  "F4:C3": "M 1234 712 L 1234.00 238.00 Q 1234 234 1230.00 234.00 L 1148.00 234.00 Q 1146 234 1146.00 232.00 L 1146 230",
  "F4:E3": "M 1340 712 L 1340.00 572.00 Q 1340 568 1344.00 568.00 L 1495.00 568.00 Q 1499 568 1499.00 564.00 L 1499.00 248.00 Q 1499 244 1503.00 244.00 L 1510 244",
  "F5:D1": "M 1490 712 L 1490.00 626.00 Q 1490 622 1486.00 622.00 L 654.00 622.00 Q 650 622 650.00 618.00 L 650 542",
  "F5:D3": "M 1440 712 L 1440.00 564.00 Q 1440 560 1436.00 560.00 L 1097.00 560.00 Q 1093 560 1093.00 556.00 L 1093 542",
  "F6:D1": "M 479 845 L 485.00 845.00 Q 489 845 489.00 841.00 L 489.00 816.00 Q 489 812 493.00 812.00 L 608.00 812.00 Q 612 812 612.00 808.00 L 612.00 556.00 Q 612 552 616.00 552.00 L 638.00 552.00 Q 642 552 642.00 548.00 L 642 542",
  "F7:F8": "M 883 867 L 907 867",
  "F7:F9": "M 883 841 L 891.00 841.00 Q 895 841 895.00 837.00 L 895.00 818.00 Q 895 814 899.00 814.00 L 1303.00 814.00 Q 1307 814 1307.00 818.00 L 1307.00 837.00 Q 1307 841 1311.00 841.00 L 1311 841",
  "F7:E2": "M 700 820 L 700.00 814.00 Q 700 810 704.00 810.00 L 1226.00 810.00 Q 1230 810 1230.00 806.00 L 1230.00 562.00 Q 1230 558 1234.00 558.00 L 1272.00 558.00 Q 1276 558 1276.00 554.00 L 1276 542",
  "F8:D2": "M 980 820 L 980.00 814.00 Q 980 810 976.00 810.00 L 906.00 810.00 Q 902 810 902.00 806.00 L 902.00 558.00 Q 902 554 906.00 554.00 L 910.00 554.00 Q 914 554 914.00 550.00 L 914 542",
  "F8:E2": "M 1190 820 L 1190.00 814.00 Q 1190 810 1194.00 810.00 L 1293.00 810.00 Q 1297 810 1297.00 806.00 L 1297 542",
  "F9:D2": "M 1311 854 L 1303.00 854.00 Q 1299 854 1299.00 850.00 L 1299.00 817.00 Q 1299 813 1295.00 813.00 L 984.00 813.00 Q 980 813 980.00 809.00 L 980.00 556.00 Q 980 552 976.00 552.00 L 964.00 552.00 Q 960 552 960.00 548.00 L 960 542",
  "F9:E2": "M 1423 820 L 1423 542"
};

return { LANES, NODES, VISIBLE_EDGES, AUX_LINKS, ADDITIONAL_LINKS, GRAPH_EDGES, PARENTS, CHILDREN, EDGE_ROUTES };
})();
