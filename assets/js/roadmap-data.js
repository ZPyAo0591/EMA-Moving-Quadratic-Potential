/* V34: V33 proof data and route geometry, unchanged. */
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
    "sub": "Shape (E.1) + scale (E.3) → unified EMA schedule"
  },
  {
    "x": 20,
    "y": 648,
    "w": 1750,
    "h": 284,
    "cls": "lane-aux",
    "title": "V · Appendix F — Auxiliary Lemma Bank",
    "sub": "Select a lemma to reveal the results it supports"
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
    desc: 'Establishes both first-moment generalization propagation and sharp Euclidean second-moment temporal cancellation of replace-one perturbations via the retained response kernel $H_{T,s}(r)$.'
  },
  D2: {
    id: 'D2', name: 'Theorem D.2', shortDesc: 'High-probability generalization',
    math: 'Retained exposure $M_{T,1}, M_{T,2}$',
    formula: "\\begin{aligned}|L_P(\\widetilde{\\bm w}_T)-L_S(\\widetilde{\\bm w}_T)|\\le{}&\\frac{84L_\\ell\\log(e^2/\\delta)}{\\sqrt N}\\|\\bm x\\|_2\\\\&+B\\sqrt{\\frac{\\log(e^2/\\delta)}{N}}+\\frac{2B\\log(e^2/\\delta)}{N}.\\end{aligned}",
    x: 786, y: 442, w: 190, h: 100, kind: 'main', pillar: 'stab', stage: 'Stage III-B · Appendix D', badge: 'Core Result',
    desc: "Eq. (D.17), equivalently the compact bound in Eq. (D.22), controls the generalization gap with probability at least $1-\\delta-\\eta$ under the stated bounded-loss and uniform sensitivity assumptions. Eq. (D.18) controls centered retained exposure under with-replacement sampling and independent per-epoch random reshuffling. The bound also includes bounded-loss concentration terms."
  },
  D3: {
    id: 'D3', name: 'Corollary D.3', shortDesc: 'WD stability regimes',
    math: '$r = 1 - \\alpha(\\lambda - \\rho) < 1$',
    formula: 'r = 1 - \\alpha(\\lambda - \\rho) \\in [0,1),\\quad M_{T,2} \\lesssim \\frac{G^2}{b(\\lambda-\\rho)^2}\\min\\{\\alpha(\\lambda-\\rho),\\, q_T^{(2)}\\}',
    x: 998, y: 442, w: 190, h: 100, kind: 'main', pillar: 'stab', stage: 'Stage III-B · Appendix D', badge: 'Core Result',
    desc: 'Derives contractive minibatch SGD stability from decoupled weight decay $\\lambda > \\rho \\ge 0$ (no global strong convexity), showing how EMA suppresses stochastic exposure variance via $q_T^{(2)}$.'
  },

  /* Stage IV: Appendix E (4 — E1, E2, E3, ALG1 all unified here!) */
  E1: {
    id: 'E1', name: 'Proposition E.1', shortDesc: 'Minimax suffix scaling (Law 2)',
    math: "$1-\\beta_{T-1}^\\star\\asymp T^{-p/2}$ ($0<p<2$)",
    formula: "1-\\beta_{T-1}^\\star=\\begin{cases}\\frac1M+\\frac{c(M-1)}2=\\sqrt{2c}+O(c),&p=0,\\ T\\ge M\\\\ \\sqrt{2c}\\,T^{-p/2}(1+o(1)),&0<p<2\\\\ \\frac{u-1}{(u-1-\\log u)T}(1+o(1)),&p=2.\\end{cases}",
    x: 1248, y: 130, w: 224, h: 100, kind: 'main', pillar: 'sched', stage: 'Stage IV · Appendix E', badge: 'Shape Law 2',
    desc: "Eq. (E.1) minimizes the Schur-relaxed risk-lag functional on the simplex. Its unique optimum has suffix support and successive weight increments $(1-r)\\bar\\Delta_t/[(1+r)(\\mu s_{\\min}^2-m_P)V]$. In Eq. (E.2), $c=(1-r)\\Delta_0/[(1+r)(\\mu s_{\\min}^2-m_P)V]$, $cM(M-1)<2\\le cM(M+1)$ and $u>1$ solves $u-1-\\log u=c^{-1}$. The $O(c)$ term is as $c\\to0$. The boundary solution $2/(t+2)$ is not Algorithm 1. Remark E.2 (E.6) establishes a positive worst-case surrogate optimality gap when task-specific minimizers differ."
  },
  E2: {
    id: 'E2', name: "Proposition E.3", shortDesc: 'Universal stability ceiling (Law 1)',
    math: '$1-\\beta_\\infty = \\frac{2b}{N(\\sqrt{1-1/N}+\\sqrt{\\log(e+N/b)})^2+b}$',
    formula: "1-\\beta_\\infty=\\frac{2b}{N\\bigl(\\sqrt{1-1/N}+\\sqrt{\\log(e+N/b)}\\bigr)^2+b}",
    x: 1248, y: 442, w: 224, h: 100, kind: 'main', pillar: 'sched', stage: 'Stage IV · Appendix E', badge: 'Scale Law 1',
    desc: "Eq. (E.7)–(E.9), in the contractive constant-step minibatch SGD regime of Corollary D.3, with constant EMA and $q_\\infty^{(2)}<\\alpha(\\lambda-\\rho)$. For equal-size RR minibatches ($N/b\\in\\mathbb N$), Eq. (E.9) bounds the centered exposure variance by $(1-b/N)M_{T,2}/N$. At $\\eta=(e+N/b)^{-1}$, the normalized asymptotic stochastic exposure terms are at most $1/N^2$ (WR) and $2/N^2$ (RR), giving $O(1/N)$ stability contributions under the stated conditions, not a bound on the entire generalization gap."
  },
  E3: {
    id: 'E3', name: "Proposition E.4", shortDesc: "Finite-time mass, forgetting & lag",
    math: "$\\frac1T\\le q_T^{(2)}\\le q_\\infty^{(2)}+\\frac{1-q_\\infty^{(2)}}{\\sum_{k=0}^{T-1}\\sqrt{\\alpha_k/\\max_{s\\le k}\\alpha_s}}$",
    formula: "\\begin{gathered}\\frac1T\\le q_T^{(2)}\\le q_\\infty^{(2)}+\\frac{1-q_\\infty^{(2)}}{\\sum_{k=0}^{T-1}\\sqrt{\\alpha_k/\\max_{s\\le k}\\alpha_s}},\\\\ \\beta_{m:T}\\le\\frac{\\sum_{k=0}^{m-1}\\sqrt{\\alpha_k/\\max_{s\\le k}\\alpha_s}}{\\sum_{k=0}^{T-1}\\sqrt{\\alpha_k/\\max_{s\\le k}\\alpha_s}}\\quad(0\\le m<T).\\end{gathered}",
    x: 1510, y: 240, w: 242, h: 104, kind: 'main', pillar: 'sched', stage: 'Stage IV · Appendix E', badge: 'Core Synthesis',
    desc: "Eq. (E.10)–(E.16). For nonnegative learning rates with $\\alpha_0>0$ and $T\\ge1$, let $q_\\infty^{(2)}=\\frac{1-\\beta_\\infty}{1+\\beta_\\infty}$. Then $\\beta_0=0$, the finite-time mass and forgetting bounds hold, and $\\|\\widetilde{\\bm w}_T-\\bm w_T\\|\\le G\\max_{s<T}\\alpha_s/(1-\\beta_\\infty)$ under Assumption A.2(4). If $\\sum_{k=0}^{\\infty}\\sqrt{\\alpha_k/\\max_{s\\le k}\\alpha_s}=\\infty$, then $\\mathbb{E}p_T(P)\\to0$ under Assumption A.2(1) with nonnegative summable progress. If additionally $\\alpha_t/\\max_{s\\le t}\\alpha_s\\to0$, then $q_T^{(2)},\\chi_T^\\star(r)\\to0$ for fixed $r<1$."
  },
  ALG1: {
    id: 'ALG1', name: 'Algorithm 1', shortDesc: "Hyperparameter-Free Minimax EMA",
    math: "$1-\\beta_t=\\max\\left\\{\\frac{\\sqrt{\\alpha_t/\\max_{s\\le t}\\alpha_s}}{\\sum_{k=0}^{t}\\sqrt{\\alpha_k/\\max_{s\\le k}\\alpha_s}},(1-\\beta_\\infty)\\sqrt{\\frac{\\alpha_t}{\\max_{s\\le t}\\alpha_s}}\\right\\}$",
    formula: "1-\\beta_t\\gets\\max\\left\\{\\frac{\\sqrt{\\alpha_t/\\max_{s\\le t}\\alpha_s}}{\\sum_{k=0}^{t}\\sqrt{\\alpha_k/\\max_{s\\le k}\\alpha_s}},(1-\\beta_\\infty)\\sqrt{\\frac{\\alpha_t}{\\max_{s\\le t}\\alpha_s}}\\right\\}",
    x: 1510, y: 380, w: 242, h: 116, kind: 'main', pillar: 'sched', stage: 'Stage IV · Appendix E', badge: 'Headline Deliverable',
    desc: "Hyperparameter-Free Minimax EMA Schedule. Eq. (E.10) uses Eq. (E.7) calibration and an effective-time floor (with $0/0=0$). Initialize $\\widetilde{\\bm w}_0=\\bm w_0$; update $\\bm w_{t+1}=\\bm w_t-\\alpha_t\\bm u_t$ and $\\widetilde{\\bm w}_{t+1}=\\beta_t\\widetilde{\\bm w}_t+(1-\\beta_t)\\bm w_{t+1}$. For $\\alpha_0>0$, the first step copies the online model; zero-LR updates freeze the EMA. No planned horizon or task-specific estimator is required."
  },

  /* Stage V: Appendix F Auxiliary Lemmas (11) */
  F1:  { id: 'F1',  name: 'Lemma F.1',  shortDesc: 'Weighted 2nd-moment identities', math: 'Parallel-axis & pairwise', formula: '\\sum p_i(\\bm{x}_i-\\bm{z})(\\bm{x}_i-\\bm{z})^\\top = \\bm{\\Sigma} + (\\bar{\\bm{x}}-\\bm{z})(\\bar{\\bm{x}}-\\bm{z})^\\top', x: 38, y: 712, w: 276, h: 94, kind: 'aux', pillar: 'opt', stage: 'Stage V · Appendix F', badge: 'Auxiliary Lemma', desc: 'Exact parallel-axis and pairwise covariance identities underpinning Proposition B.2 and Lemma C.1.' },
  F2:  { id: 'F2',  name: 'Lemma F.2',  shortDesc: 'Conditional 2nd moments',        math: 'Hilbert bias-variance split', formula: '\\E\\|\\bm{x}-\\bm{y}\\|_2^2 = \\|\\E[\\bm{x}\\mid\\mathcal{G}]-\\bm{y}\\|_2^2 + \\E\\|\\bm{x}-\\E[\\bm{x}\\mid\\mathcal{G}]\\|_2^2', x: 326, y: 712, w: 276, h: 94, kind: 'aux', pillar: 'opt', stage: 'Stage V · Appendix F', badge: 'Auxiliary Lemma', desc: 'Conditional bias-variance decomposition in Hilbert space used in Theorem B.4 and Theorem C.3.' },
  F3:  { id: 'F3',  name: 'Lemma F.3',  shortDesc: 'Independent minibatch moments',  math: 'Variance scales as $1/b_t$', formula: '\\E[\\|\\bm{g}_t-\\nabla\\mathcal{L}(\\bm{w}_t)\\|_2^2\\mid\\mathcal{F}_t] \\le \\sigma_t^2 / b_t', x: 614, y: 712, w: 276, h: 94, kind: 'aux', pillar: 'opt', stage: 'Stage V · Appendix F', badge: 'Auxiliary Lemma', desc: 'Conditional variance scaling of independent minibatches feeding Theorem B.4 and Theorem C.3.' },
  F4:  { id: 'F4',  name: 'Lemma F.4',  shortDesc: 'Retained scalar response',       math: 'Unrolling $d_{t+1}\\le r_t d_t+u_t$', formula: '\\sum_{t=1}^T q_{T,t} d_t \\le \\sum_{s=0}^{T-1} u_s H_{T,s}(\\bm{r})', x: 902, y: 712, w: 276, h: 94, kind: 'aux', pillar: 'stab', stage: 'Stage V · Appendix F', badge: 'Auxiliary Lemma', desc: 'Unrolls linear scalar stability recursions through EMA weights into the retained response kernel $H_{T,s}(\\bm{r})$.' },
  F5:  { id: 'F5',  name: 'Lemma F.5',  shortDesc: 'Temporal correlation kernel',    math: '$\\chi_T^\\star(r) \\le \\frac{1+r}{1-r}q_T^{(2)}$', formula: '\\chi_T^\\star(r) = \\sum_{s,t\\ge 1} q_{T,s}q_{T,t} r^{|s-t|} \\le \\frac{1+r}{1-r} q_T^{(2)}', x: 1190, y: 712, w: 276, h: 94, kind: 'aux', pillar: 'func', stage: 'Stage V · Appendix F', badge: 'Auxiliary Lemma', desc: 'Bounds the temporal correlation kernel by $q_T^{(2)}$, directly supporting Theorem C.3 and Proposition E.4.' },
  F6:  { id: 'F6',  name: 'Lemma F.6',  shortDesc: 'Conditional temporal moments',   math: 'Cross-time covariance bound', formula: '\\sum_{s,t} q_{T,s}q_{T,t}\\E\\langle \\bm{z}_s,\\bm{z}_t\\rangle \\le \\sigma^2\\chi_T(r)', x: 1478, y: 712, w: 276, h: 94, kind: 'aux', pillar: 'func', stage: 'Stage V · Appendix F', badge: 'Auxiliary Lemma', desc: 'Cross-time conditional inner-product bound paired with Lemma F.5 to prove correlated prediction decay in Theorem C.3.' },
  F7:  { id: 'F7',  name: 'Lemma F.7',  shortDesc: 'Impulse response mass',          math: '$\\sum H_{T,s}(r)^2 \\le \\min\\{\\frac{1}{1-r^2},\\frac{q_T^{(2)}}{(1-r)^2}\\}$', formula: '\\sum_{s=0}^{T-1} H_{T,s}(r)^2 \\le \\min\\!\\left\\{\\frac{1}{1-r^2},\\;\\frac{q_T^{(2)}}{(1-r)^2}\\right\\}', x: 38, y: 820, w: 334, h: 94, kind: 'aux', pillar: 'stab', stage: 'Stage V · Appendix F', badge: 'Auxiliary Lemma', desc: 'Exact $\\ell_1$ and $\\ell_2$ mass bounds on $H_{T,s}(r)$ that convert contraction into the $q_T^{(2)}$ stability reduction in Corollary D.3.' },
  F8:  { id: 'F8',  name: 'Lemma F.8',  shortDesc: 'Replace-one identity',           math: '$\\gamma_T = \\frac{1}{N}\\sum_i \\E[\\ell(\\bm{w}_{T,i};Z_i)-\\ell(\\bm{w}_T;Z_i)]$', formula: '\\widetilde{\\gamma}_T = \\frac{1}{N}\\sum_{i=1}^N \\E\\bigl[\\ell(\\widetilde{\\bm{w}}_{T,i};Z_i)-\\ell(\\widetilde{\\bm{w}}_T;Z_i)\\bigr]', x: 384, y: 820, w: 334, h: 94, kind: 'aux', pillar: 'stab', stage: 'Stage V · Appendix F', badge: 'Auxiliary Lemma', desc: 'Standard replace-one generalization identity linking expected generalization gap to paired iterate differences in Theorem D.1.' },
  F9:  { id: 'F9',  name: 'Lemma F.9',  shortDesc: 'Bounded differences',            math: 'McDiarmid / Hoeffding', formula: '\\mathbb{P}(|g-\\E g|\\ge x) \\le 2\\exp\\!\\left(-\\frac{2x^2}{\\sum c_i^2}\\right)', x: 730, y: 820, w: 334, h: 94, kind: 'aux', pillar: 'stab', stage: 'Stage V · Appendix F', badge: 'Auxiliary Lemma', desc: 'Martingale bounded-differences inequality powering concentration of retained exposure in Lemmas F.10 and F.11.' },
  F10: { id: 'F10', name: 'Lemma F.10', shortDesc: 'WR exposure concentration',      math: 'With-replacement tail bound', formula: '\\Bigl\\|\\bm{x}-\\frac{M_{T,1}}{N}\\bm{1}\\Bigr\\|_2 \\le \\bigl(\\sqrt{1-1/N}+\\sqrt{\\log(1/\\eta)}\\bigr)\\sqrt{M_{T,2}}', x: 1076, y: 820, w: 334, h: 94, kind: 'aux', pillar: 'stab', stage: 'Stage V · Appendix F', badge: 'Auxiliary Lemma', desc: 'High-probability concentration of the sample exposure vector under with-replacement minibatch sampling for Theorem D.2 and Proposition E.3.' },
  F11: { id: 'F11', name: 'Lemma F.11', shortDesc: 'RR exposure concentration',      math: 'Random-reshuffling tail bound', formula: '\\frac1N\\sum_j\\left[\\sum_l a_{j,l}^2-\\frac1N(\\sum_l a_{j,l})^2\\right]\\le\\frac{1-b/N}{N}M_{T,2}', x: 1422, y: 820, w: 334, h: 94, kind: 'aux', pillar: 'stab', stage: 'Stage V · Appendix F', badge: 'Auxiliary Lemma', desc: 'Random-reshuffling concentration; Eq. (E.9) uses equal-size minibatches to tighten the centered variance. Proposition E.3 gives $O(1/N)$ stability under WR and RR.' }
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

  /* Stage IV synthesis: E1 + E2 (+ B1 lag) -> E3 -> Algorithm 1 (zero X-crossing) */
  { from: 'E1', to: 'E3', kind: 'main' },
  { from: 'E2', to: 'E3', kind: 'main' },
  { from: 'B1', to: 'E3', kind: 'trunk', curve: 'skyway' },
  { from: 'E3', to: 'ALG1', kind: 'main' }
];

const AUX_LINKS = [
  ['F1', 'B2'], ['F1', 'C1'],
  ['F2', 'B4'], ['F2', 'C3'],
  ['F3', 'B4'], ['F3', 'C3'],
  ['F4', 'D1'], ['F4', 'D2'],
  ['F5', 'C3'], ['F5', 'E3'],
  ['F6', 'C3'],
  ['F7', 'D1'], ['F7', 'D3'],
  ['F8', 'D1'],
  ['F9', 'F10'], ['F9', 'F11'],
  ['F10', 'D2'], ['F10', 'E2'],
  ['F11', 'D2'], ['F11', 'E2']
];

// Additional edges already present in V30; not new mathematical claims.
const ADDITIONAL_LINKS = [['E1','ALG1'],['E2','ALG1']];
const GRAPH_EDGES = [
  ...VISIBLE_EDGES,
  ...[...ADDITIONAL_LINKS,...AUX_LINKS].map(([from,to])=>({from,to,kind:'trunk',extra:true}))
];
const PARENTS = {}, CHILDREN = {};
Object.keys(NODES).forEach(id => { PARENTS[id] = new Set(); CHILDREN[id] = new Set(); });
GRAPH_EDGES.forEach(({from,to})=>{PARENTS[to].add(from);CHILDREN[from].add(to);});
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
  "E1:E3": "M 1472 180 C 1492.9 180 1489.1 266 1510 266",
  "E2:E3": "M 1472 474 C 1492.9 474 1489.1 318 1510 318",
  "B1:E3": "M 514 130 L 531.00 130.00 Q 541 130 541.00 120.00 L 541.00 18.00 Q 541 8 551.00 8.00 L 1208.00 8.00 Q 1218 8 1218.00 18.00 L 1218.00 79.00 Q 1218 89 1228.00 89.00 L 1621.00 89.00 Q 1631 89 1631.00 99.00 L 1631 240",
  "E3:ALG1": "M 1631 344 L 1631 380",
  "E1:ALG1": "M 1423 230 L 1423.00 402.00 Q 1423 406 1427.00 406.00 L 1510 406",
  "E2:ALG1": "M 1472 464 L 1503.48 464.00 Q 1506 464 1506.00 466.52 L 1506.00 468.32 Q 1506 470 1507.68 470.00 L 1510 470",
  "F1:B2": "M 38 733 L 28.00 733.00 Q 24 733 24.00 729.00 L 24.00 396.00 Q 24 392 28.00 392.00 L 298.00 392.00 Q 302 392 302.00 388.00 L 302.00 313.68 Q 302 312 303.68 312.00 L 306 312",
  "F1:C1": "M 314 785 L 318.64 785.00 Q 322 785 322.00 788.36 L 322.00 806.00 Q 322 810 326.00 810.00 L 602.00 810.00 Q 606 810 606.00 806.00 L 606.00 550.00 Q 606 546 602.00 546.00 L 564.00 546.00 Q 560 546 560.00 542.00 L 560.00 212.00 Q 560 208 564.00 208.00 L 574 208",
  "F2:B4": "M 464 712 L 464.00 597.68 Q 464 596 465.68 596.00 L 466.32 596.00 Q 468 596 468.00 594.32 L 468 592",
  "F2:C3": "M 541 712 L 541.00 238.00 Q 541 234 545.00 234.00 L 1038.32 234.00 Q 1040 234 1040.00 232.32 L 1040 230",
  "F3:B4": "M 675 712 L 675.00 576.00 Q 675 572 671.00 572.00 L 514 572",
  "F3:C3": "M 829 712 L 829.00 550.00 Q 829 546 833.00 546.00 L 1198.00 546.00 Q 1202 546 1202.00 542.00 L 1202.00 212.00 Q 1202 208 1198.00 208.00 L 1188 208",
  "F4:D1": "M 963 712 L 963.00 556.00 Q 963 552 959.00 552.00 L 726.00 552.00 Q 722 552 722.00 548.00 L 722 542",
  "F4:D2": "M 1001 712 L 1001.00 563.00 Q 1001 559 997.00 559.00 L 938.00 559.00 Q 934 559 934.00 555.00 L 934 542",
  "F5:C3": "M 1251 712 L 1251.00 550.00 Q 1251 546 1247.00 546.00 L 1238.00 546.00 Q 1234 546 1234.00 542.00 L 1234.00 238.00 Q 1234 234 1230.00 234.00 L 1147.68 234.00 Q 1146 234 1146.00 232.32 L 1146 230",
  "F5:E3": "M 1405 712 L 1405.00 550.00 Q 1405 546 1409.00 546.00 L 1491.00 546.00 Q 1495 546 1495.00 542.00 L 1495.00 325.00 Q 1495 321 1499.00 321.00 L 1510 321",
  "F6:C3": "M 1539 712 L 1539.00 556.00 Q 1539 552 1535.00 552.00 L 1247.00 552.00 Q 1243 552 1243.00 548.00 L 1243.00 198.00 Q 1243 194 1239.00 194.00 L 1188 194",
  "F7:D1": "M 320 820 L 320.00 712.00 Q 320 708 324.00 708.00 L 366.00 708.00 Q 370 708 370.00 704.00 L 370.00 624.00 Q 370 620 374.00 620.00 L 646.00 620.00 Q 650 620 650.00 616.00 L 650 542",
  "F7:D3": "M 372 854 L 374.32 854.00 Q 376 854 376.00 852.32 L 376.00 820.00 Q 376 816 380.00 816.00 L 894.00 816.00 Q 898 816 898.00 812.00 L 898.00 568.00 Q 898 564 902.00 564.00 L 990.00 564.00 Q 994 564 994.00 560.00 L 994.00 521.68 Q 994 520 995.68 520.00 L 998 520",
  "F8:D1": "M 645 820 L 645.00 814.00 Q 645 810 641.00 810.00 L 612.00 810.00 Q 608 810 608.00 806.00 L 608.00 556.00 Q 608 552 612.00 552.00 L 638.00 552.00 Q 642 552 642.00 548.00 L 642 542",
  "F9:F10": "M 1064 867 L 1076 867",
  "F9:F11": "M 1064 841 L 1068.64 841.00 Q 1072 841 1072.00 837.64 L 1072.00 820.00 Q 1072 816 1076.00 816.00 L 1414.00 816.00 Q 1418 816 1418.00 820.00 L 1418.00 839.32 Q 1418 841 1419.68 841.00 L 1422 841",
  "F10:D2": "M 1149 820 L 1149.00 814.00 Q 1149 810 1145.00 810.00 L 901.00 810.00 Q 897 810 897.00 806.00 L 897.00 563.00 Q 897 559 901.00 559.00 L 904.00 559.00 Q 908 559 908.00 555.00 L 908 542",
  "F10:E2": "M 1196 820 L 1196.00 814.00 Q 1196 810 1192.00 810.00 L 1190.00 810.00 Q 1186 810 1186.00 806.00 L 1186.00 563.00 Q 1186 559 1190.00 559.00 L 1293.00 559.00 Q 1297 559 1297.00 555.00 L 1297 542",
  "F11:D2": "M 1422 854 L 1417.36 854.00 Q 1414 854 1414.00 850.64 L 1414.00 817.00 Q 1414 813 1410.00 813.00 L 1186.00 813.00 Q 1182 813 1182.00 809.00 L 1182.00 556.00 Q 1182 552 1178.00 552.00 L 984.00 552.00 Q 980 552 980.00 548.00 L 980.00 521.68 Q 980 520 978.32 520.00 L 976 520",
  "F11:E2": "M 1495 820 L 1495.00 814.00 Q 1495 810 1491.00 810.00 L 1474.00 810.00 Q 1470 810 1470.00 806.00 L 1470.00 563.00 Q 1470 559 1466.00 559.00 L 1427.00 559.00 Q 1423 559 1423.00 555.00 L 1423 542"
};

return {LANES,NODES,VISIBLE_EDGES,AUX_LINKS,ADDITIONAL_LINKS,GRAPH_EDGES,PARENTS,CHILDREN,EDGE_ROUTES};
})();
