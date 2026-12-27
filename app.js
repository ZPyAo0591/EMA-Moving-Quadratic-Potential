/* ============================================================================
   EMA Theory Roadmap — Interactive Diamond Tree & ICML Revision Inspector
   Zero external dependencies; ready for GitHub Pages.
   ============================================================================ */

const SVG_NS = 'http://www.w3.org/2000/svg';
const VIEW_W = 1240;
const VIEW_H = 640;

const LANES = [
  {
    x: 14, y: 14, w: 170, h: 438, cls: 'lane-box',
    title: 'I · App. A: Setting',
    sub: 'Variational Lens & WD Setup'
  },
  {
    x: 202, y: 14, w: 174, h: 438, cls: 'lane-box',
    title: 'II · App. B: Optimization',
    sub: 'Shared Analysis Engine'
  },
  {
    x: 394, y: 14, w: 594, h: 210, cls: 'lane-box-branch-top',
    title: 'III-A · Branch 1: Functional Approximation (App. C → Prop. F.1)',
    sub: 'Decaying-LR Regime → Law 2: 1 − βₜ ∝ √αₜ'
  },
  {
    x: 394, y: 242, w: 594, h: 210, cls: 'lane-box-branch-bot',
    title: 'III-B · Branch 2: Generalization & Stability (App. D → Prop. F.3*)',
    sub: 'Constant-LR Regime (Decoupled WD λ > 0) → Law 1: 1 − β∞ ≍ b/N'
  },
  {
    x: 1006, y: 14, w: 220, h: 438, cls: 'lane-box-final',
    title: 'IV · App. F: General Law',
    sub: 'Two Branches Converge'
  },
  {
    x: 14, y: 470, w: 1212, h: 154, cls: 'lane-box-aux',
    title: 'V · Auxiliary Lemma Bank (Appendix E · 13 Technical Lemmas)',
    sub: 'Click any lemma to inspect which theorems rely on it'
  }
];

/* All 38 numbered theoretical results grounded in icml_paper.pdf (53 pages) */
const NODES = {
  /* Stage I: Appendix A */
  A1: {
    id: 'A1', label: 'Def. A.1*', sub: 'Dynamics + WD', x: 30, y: 74, w: 138, h: 44,
    kind: 'main', stage: 'Stage I · App. A', badge: '8-Page Main Text', page: 'p. 7',
    title: 'Definition A.1', subtitle: 'Optimization dynamics',
    desc: 'Unified notation root (§2 Setup) for online iterates wₜ, EMA iterates w̃ₜ, step sizes αₜ, and decay schedule βₜ. Splits into two parallel tracks: variational (Lem. A.3 → Prop. A.4) and regularity (Ass. A.2* → Prop. A.5*).',
    edits: [
      'Introduce decoupled weight decay λ > 0 directly in the update: wₜ₊₁ = (1 − αₜλ)wₜ − αₜuₜ.',
      'Highlight that this single form covers standard ℓ₂-regularized SGD and AdamW simultaneously.'
    ]
  },
  A3: {
    id: 'A3', label: 'Lem. A.3', sub: 'EMA expansion', x: 30, y: 142, w: 138, h: 40,
    kind: 'trunk', stage: 'Stage I · App. A', badge: 'App. Proof Backbone', page: 'p. 8',
    title: 'Lemma A.3', subtitle: 'EMA expansion',
    desc: 'Pure algebraic historical expansion Eq. (A.8) underpinning the moving quadratic potential. Independent of Ass. A.2.',
    edits: []
  },
  A4: {
    id: 'A4', label: 'Prop. A.4', sub: 'Moving quadratic', x: 30, y: 206, w: 138, h: 44,
    kind: 'main', stage: 'Stage I · App. A', badge: '8-Page Main Text', page: 'p. 9',
    title: 'Property A.4', subtitle: 'Variational characterization of EMA',
    desc: 'Paper headline lens (§2): EMA is exact gradient descent on the moving quadratic potential φₜ with step size 1 − βₜ.',
    edits: []
  },
  A2: {
    id: 'A2', label: 'Ass. A.2*', sub: 'Regularity + WD', x: 30, y: 292, w: 138, h: 44,
    kind: 'main', stage: 'Stage I · App. A', badge: '8-Page Main Text', page: 'p. 7',
    title: 'Assumption A.2', subtitle: 'Objective regularity & stochastic updates',
    desc: 'Core regularity assumptions (§2 Setup) shared across SGD and AdamW without global strong convexity.',
    edits: [
      'Introduce decoupled weight decay λ > 0 and replace global strong convexity with local ϱ-weak convexity / flat basin (ϱ < λ).',
      'Simplify unused general p ∈ (1, 2] moment conditions to p = 2 in the main text.'
    ]
  },
  A5: {
    id: 'A5', label: 'Prop. A.5*', sub: 'SGD & AdamW', x: 30, y: 368, w: 138, h: 44,
    kind: 'main', stage: 'Stage I · App. A', badge: '8-Page Main Text', page: 'p. 10',
    title: 'Property A.5', subtitle: 'Characterization of optimizer updates',
    desc: 'Maps SGD/Momentum, Clipped SGD, and AdamW into the unified update framework (parallel to Prop. A.4).',
    edits: [
      'Add 2-line induction for AdamW projection-free boundedness under decoupled WD: ‖wₜ‖∞ ≤ max{‖w₀‖∞, Γ/λ} (ε-free).',
      'Distinguish worst-case 1/ε from trajectory-level effective sensitivity κₜ,eff ∝ (v̲ₜ¹ᐟ² + ε)⁻¹.',
      'Keep Muon / signSGD / normalized ℓ_p proofs in Appendix A.'
    ]
  },

  /* Stage II: Appendix B */
  B1: {
    id: 'B1', label: 'Lem. B.1', sub: 'Tracking lag', x: 220, y: 80, w: 138, h: 42,
    kind: 'trunk', stage: 'Stage II · App. B', badge: 'App. Proof Backbone', page: 'p. 12',
    title: 'Lemma B.1', subtitle: 'Pathwise tracking bounds',
    desc: 'Pathwise lag bounds on ‖w̃ₜ − wₜ‖ via τₜ and qₜ⁽²⁾ (parallel to Prop. B.2). Keep full proof and arbitrary restart T₀ in Appendix B.',
    edits: []
  },
  B2: {
    id: 'B2', label: 'Prop. B.2', sub: 'cₜ = ½ tr(Σₜ)', x: 220, y: 170, w: 138, h: 44,
    kind: 'main', stage: 'Stage II · App. B', badge: '8-Page Main Text', page: 'p. 13',
    title: 'Proposition B.2', subtitle: 'Historical covariance & moving potential',
    desc: 'Main text (§3 Optimization Engine): exact identity cₜ = ½ tr(Σₜ) equating minimum potential energy to half the covariance trace. Feeds both App. C and App. D.',
    edits: []
  },
  B3: {
    id: 'B3', label: 'Thm. B.3', sub: 'Spectral Σₜ', x: 220, y: 268, w: 138, h: 42,
    kind: 'trunk', stage: 'Stage II · App. B', badge: 'App. Proof Backbone', page: 'p. 14',
    title: 'Theorem B.3', subtitle: 'Sharp finite-time directional dispersion',
    desc: 'Spectral bounds on Σₜ = Uₜ Kₜ Uₜᵀ. Retain proof and 2-page explicit tridiagonal eigenvalues in Appendix B.',
    edits: []
  },
  B4: {
    id: 'B4', label: 'Thm. B.4', sub: 'ε-free moments', x: 220, y: 368, w: 138, h: 44,
    kind: 'main', stage: 'Stage II · App. B', badge: '8-Page Main Text', page: 'p. 18',
    title: 'Theorem B.4', subtitle: 'Conditional moments of tracking & dispersion',
    desc: 'Main text (§3 Optimization Engine): conditional moment bounds on E[cₜ] and tracking lag; explicitly emphasize the ε-free clipped cap Gₜ = Γₜ in Eq. (B.57).',
    edits: []
  },

  /* Stage III-A: Branch 1 — Functional Approximation */
  C1: {
    id: 'C1', label: 'Lem. C.1', sub: 'Pred. error M cₜ', x: 414, y: 74, w: 122, h: 42,
    kind: 'trunk', stage: 'Branch 1 · Func. Approx', badge: 'App. Proof Backbone', page: 'p. 21',
    title: 'Lemma C.1', subtitle: 'Global & local predictive representation',
    desc: 'Bounds EMA-vs-ensemble prediction error by M(x)cₜ (Part 1). Keep full proof in Appendix C.',
    edits: []
  },
  C2: {
    id: 'C2', label: 'Thm. C.2', sub: 'Dispersion vs lag', x: 558, y: 74, w: 124, h: 44,
    kind: 'main', stage: 'Branch 1 · Func. Approx', badge: '8-Page Main Text', page: 'p. 23',
    title: 'Theorem C.2', subtitle: 'Finite-time predictive & objective comparison',
    desc: 'Main text (§4.1 Functional Approximation): prediction-space μ-strong convexity trade-off between historical dispersion gain and tracking lag.',
    edits: []
  },
  C5: {
    id: 'C5', label: 'Thm. C.5', sub: 'Correlated hist.', x: 704, y: 74, w: 122, h: 42,
    kind: 'trunk', stage: 'Branch 1 · Func. Approx', badge: 'App. Proof Backbone', page: 'p. 27',
    title: 'Theorem C.5', subtitle: 'Predictive benefit under correlated history',
    desc: 'Correlated-history lower bound Eq. (C.37) feeding Prop. F.1 and Cor. F.2; keep nested Eq. (C.35) and AR(1) in Appendix C.',
    edits: []
  },
  F1: {
    id: 'F1', label: 'Prop. F.1', sub: 'Law 2: √αₜ', x: 848, y: 74, w: 122, h: 44,
    kind: 'main', stage: 'Branch 1 · Func. Approx', badge: '8-Page Main Text', page: 'p. 49',
    title: 'Proposition F.1', subtitle: 'Minimax weight functional & suffix scaling',
    desc: 'Main text (§4.1 Branch 1 Conclusion — Law 2): derives 1 − βₜ ∝ √αₜ with automatic 2/(t+2) early warmup.',
    edits: []
  },
  C3: {
    id: 'C3', label: 'Cor. C.3', sub: 'Expected risk', x: 558, y: 158, w: 124, h: 40,
    kind: 'branch', stage: 'Branch 1 · Side Leaf', badge: 'Appendix Branch', page: 'p. 25',
    title: 'Corollary C.3', subtitle: 'Expected risk comparison',
    desc: 'Expectation corollary of Thm. C.2 (using Thm. B.4); retain cleanly in Appendix C.',
    edits: []
  },
  C4: {
    id: 'C4', label: 'Rem. C.4', sub: 'Lag & secant', x: 704, y: 158, w: 122, h: 40,
    kind: 'branch', stage: 'Branch 1 · Side Leaf', badge: 'Appendix Branch', page: 'p. 26',
    title: 'Remark C.4', subtitle: 'Explicit lag & secant bounds',
    desc: 'Explicit lag and secant technical bounds; retain in Appendix C.',
    edits: []
  },
  F2: {
    id: 'F2', label: 'Cor. F.2', sub: 'Const-β limit', x: 848, y: 158, w: 122, h: 40,
    kind: 'branch', stage: 'Branch 1 · Side Leaf', badge: 'Appendix Branch', page: 'p. 50',
    title: 'Corollary F.2', subtitle: 'Asymptotic risk-lag optimum (constant β)',
    desc: 'Constant-β asymptotic limit branching directly off Thm. C.5 (not Prop. F.1); retain in Appendix F.',
    edits: []
  },

  /* Stage III-B: Branch 2 — Generalization & Stability */
  D2: {
    id: 'D2', label: 'Thm. D.2', sub: 'Sample influence', x: 414, y: 302, w: 122, h: 42,
    kind: 'trunk', stage: 'Branch 2 · Gen. & Stab.', badge: 'App. Proof Backbone', page: 'p. 31',
    title: 'Theorem D.2', subtitle: 'Propagation & cancellation of sample influence',
    desc: 'Independent of Thm. D.1. Shows why 1st-moment stability misses b/N scaling, motivating 2nd-moment exposure variance. Summarize briefly in §4.2 and keep proof in Appendix D.',
    edits: []
  },
  D4: {
    id: 'D4', label: 'Thm. D.4*', sub: 'Retained exp.', x: 558, y: 302, w: 124, h: 44,
    kind: 'main', stage: 'Branch 2 · Gen. & Stab.', badge: '8-Page Main Text', page: 'p. 36',
    title: 'Theorem D.4', subtitle: 'Finite-sample generalization from retained exposure',
    desc: 'Main text (§4.2 Generalization & Stability): minibatch retained-exposure generalization bound Eq. (D.43).',
    edits: [
      'Keep minibatch Eq. (D.43) cleanly on the main trunk.',
      'Remove the redundant b = 1 duplicate statement Eq. (D.42).'
    ]
  },
  D5: {
    id: 'D5', label: 'Rem. D.5*', sub: 'WD & κₜ,eff', x: 704, y: 302, w: 122, h: 44,
    kind: 'main', stage: 'Branch 2 · Gen. & Stab.', badge: '8-Page Main Text', page: 'p. 38',
    title: 'Remark D.5', subtitle: 'Stability regimes & optimizer specializations',
    desc: 'Main text (§4.2): instantiates contraction rate r for SGD and AdamW without global strong convexity.',
    edits: [
      'Replace global λ-strongly convex SGD with decoupled weight decay λ > 0 + local ϱ-weakly convex basin (ϱ < λ), giving r = 1 − α(λ − ϱ) < 1.',
      'Add trajectory-level small-κₜ,eff AdamW specialization.',
      'Fix all 5 broken Eq. (??) references on pp. 38–39 → Eq. (D.44).'
    ]
  },
  F3: {
    id: 'F3', label: 'Prop. F.3*', sub: 'Law 1: b/N', x: 848, y: 302, w: 122, h: 44,
    kind: 'main', stage: 'Branch 2 · Gen. & Stab.', badge: '8-Page Main Text', page: 'p. 51',
    title: 'Proposition F.3', subtitle: 'General finite-sample stability ceiling',
    desc: 'Main text (§4.2 Branch 2 Conclusion — Law 1): derives the general scaling 1 − β∞ ≍ b/N.',
    edits: [
      'Replace global strong convexity with decoupled WD contraction r = 1 − α(λ − ϱ).',
      'Lead with 2-line expected L² exposure variance → 1 − β∞ ≍ b/N (WR trunk + 1-line Eq. E.51 showing RR variance ≤ WR).',
      'Position high-probability bound Eq. (F.9) as single-run calibration; cut/demote Eq. (F.10)–(F.13).',
      'Fix broken Eq. (??) on p. 51 → Eq. (D.44).'
    ]
  },
  D1: {
    id: 'D1', label: 'Thm. D.1', sub: 'Perturb. memory', x: 414, y: 386, w: 122, h: 40,
    kind: 'branch', stage: 'Branch 2 · Side Leaf', badge: 'Appendix Branch', page: 'p. 29',
    title: 'Theorem D.1', subtitle: 'Perturbation memory & signed generalization',
    desc: 'Parallel to Thm. D.2. Feeds dataset variance (Thm. D.3) and signed transfer (Cor. D.6), not required for Prop. F.3; keep in Appendix D.',
    edits: []
  },
  D3: {
    id: 'D3', label: 'Thm. D.3', sub: 'Dataset variance', x: 558, y: 386, w: 124, h: 40,
    kind: 'branch', stage: 'Branch 2 · Side Leaf', badge: 'Appendix Branch', page: 'p. 33',
    title: 'Theorem D.3', subtitle: 'Dataset variance & order-resolved memory',
    desc: 'Standalone 4-page Hoeffding/Efron–Stein dataset variance decomposition; retain in Appendix D.',
    edits: []
  },
  D6: {
    id: 'D6', label: 'Cor. D.6', sub: 'Signed transfer', x: 704, y: 386, w: 122, h: 40,
    kind: 'branch', stage: 'Branch 2 · Side Leaf', badge: 'Appendix Branch', page: 'p. 39',
    title: 'Corollary D.6', subtitle: 'Finite-sample transfer of signed gap',
    desc: 'Signed generalization gap transfer; retain in Appendix D (fix its broken ref to Eq. D.44).',
    edits: []
  },

  /* Stage IV: Convergence — General Law */
  F4: {
    id: 'F4', label: 'Prop. F.4', sub: 'Calibrated decay', x: 1030, y: 158, w: 172, h: 52,
    kind: 'main', stage: 'Stage IV · General Law', badge: '8-Page Main Text', page: 'p. 52',
    title: 'Proposition F.4', subtitle: 'Schedule-independent lag & calibrated decay',
    desc: 'Main text (§5): synthesizes Branch 1 (Prop. F.1) and Branch 2 (Prop. F.3*) with tracking lag (Lem. B.1) into a schedule-independent lag bound and closed-form decay rate.',
    edits: []
  },
  ALG1: {
    id: 'ALG1', label: 'Algorithm 1', sub: 'General EMA Law', x: 1024, y: 268, w: 184, h: 72,
    kind: 'main', stage: 'Stage IV · General Law', badge: '8-Page Main Text', page: 'p. 53',
    title: 'Algorithm 1', subtitle: 'General EMA Law (Minimax Schedule)',
    desc: 'Main text (§5 Headline Deliverable): zero-hyperparameter, κₜ- and ε-free general EMA scaling law for deep learning. Keep verbatim.',
    edits: []
  },

  /* Stage V: Auxiliary Lemma Bank (Appendix E · 13 Lemmas) */
  E1:  { id: 'E1',  label: 'Lem. E.1',  sub: '2nd-mom. id.',   x: 28,   y: 522, w: 158, h: 38, kind: 'branch', stage: 'App. E · Aux. Lemma', badge: 'Aux. Lemma', page: 'p. 41', title: 'Lemma E.1',  subtitle: 'Weighted second-moment identities', desc: 'Algebraic identities converting moving quadratic potential energy into historical covariance trace.', edits: [] },
  E2:  { id: 'E2',  label: 'Lem. E.2',  sub: 'Cond. 2nd mom.', x: 199,  y: 522, w: 158, h: 38, kind: 'branch', stage: 'App. E · Aux. Lemma', badge: 'Aux. Lemma', page: 'p. 41', title: 'Lemma E.2',  subtitle: 'Conditional second moments', desc: 'Conditional second-moment decomposition backing Thm. B.4.', edits: [] },
  E3:  { id: 'E3',  label: 'Lem. E.3',  sub: 'Martingale conc.',x: 370, y: 522, w: 158, h: 38, kind: 'branch', stage: 'App. E · Aux. Lemma', badge: 'Aux. Lemma', page: 'p. 42', title: 'Lemma E.3',  subtitle: 'Martingale second moment & concentration', desc: 'Martingale variance and concentration bounds for accumulated stochastic noise.', edits: [] },
  E4:  { id: 'E4',  label: 'Lem. E.4',  sub: 'Minibatch mom.', x: 541,  y: 522, w: 158, h: 38, kind: 'branch', stage: 'App. E · Aux. Lemma', badge: 'Aux. Lemma', page: 'p. 42', title: 'Lemma E.4',  subtitle: 'Conditional moments of independent minibatches', desc: 'Minibatch conditional moment bounds; simplifies cleanly under p = 2.', edits: [] },
  E5:  { id: 'E5',  label: 'Lem. E.5',  sub: 'Scalar response',x: 712,  y: 522, w: 158, h: 38, kind: 'branch', stage: 'App. E · Aux. Lemma', badge: 'Aux. Lemma', page: 'p. 43', title: 'Lemma E.5',  subtitle: 'Retained scalar response', desc: 'Unrolls scalar linear recursions for perturbation propagation.', edits: [] },
  E6:  { id: 'E6',  label: 'Lem. E.6',  sub: 'Corr. kernel',   x: 883,  y: 522, w: 158, h: 38, kind: 'branch', stage: 'App. E · Aux. Lemma', badge: 'Aux. Lemma', page: 'p. 43', title: 'Lemma E.6',  subtitle: 'Temporal correlation kernel', desc: 'Structural bounds on the temporal correlation kernel.', edits: [] },
  E7:  { id: 'E7',  label: 'Lem. E.7',  sub: 'Temporal mom.',  x: 1054, y: 522, w: 158, h: 38, kind: 'branch', stage: 'App. E · Aux. Lemma', badge: 'Aux. Lemma', page: 'p. 44', title: 'Lemma E.7',  subtitle: 'Conditional temporal moments', desc: 'Cross-time conditional moment bounds.', edits: [] },
  E8:  { id: 'E8',  label: 'Lem. E.8',  sub: 'Impulse mass',   x: 28,   y: 572, w: 186, h: 38, kind: 'branch', stage: 'App. E · Aux. Lemma', badge: 'Aux. Lemma', page: 'p. 44', title: 'Lemma E.8',  subtitle: 'Mass of the retained impulse response', desc: 'Bounds total impulse-response mass for 0 ≤ r < 1; directly reusable under decoupled WD.', edits: [] },
  E9:  { id: 'E9',  label: 'Lem. E.9',  sub: 'Replace-one id.',x: 227,  y: 572, w: 186, h: 38, kind: 'branch', stage: 'App. E · Aux. Lemma', badge: 'Aux. Lemma', page: 'p. 46', title: 'Lemma E.9',  subtitle: 'Replace-one generalization identity', desc: 'Replace-one algorithmic stability identity linking perturbation to generalization.', edits: [] },
  E10: { id: 'E10', label: 'Lem. E.10', sub: 'Bounded diff.',  x: 426,  y: 572, w: 186, h: 38, kind: 'branch', stage: 'App. E · Aux. Lemma', badge: 'Aux. Lemma', page: 'p. 46', title: 'Lemma E.10', subtitle: 'Bounded differences', desc: 'Bounded-differences / Efron–Stein concentration helper.', edits: [] },
  E11: { id: 'E11', label: 'Lem. E.11', sub: 'Cond. gen.',     x: 625,  y: 572, w: 186, h: 38, kind: 'branch', stage: 'App. E · Aux. Lemma', badge: 'Aux. Lemma', page: 'p. 47', title: 'Lemma E.11', subtitle: 'Conditional generalization from exposure', desc: 'Translates retained sample exposure directly into conditional generalization bounds.', edits: [] },
  E12: { id: 'E12', label: 'Lem. E.12', sub: 'WR exposure',    x: 824,  y: 572, w: 186, h: 38, kind: 'branch', stage: 'App. E · Aux. Lemma', badge: 'Aux. Lemma', page: 'p. 48', title: 'Lemma E.12', subtitle: 'Concentration of retained exposure (WR)', desc: 'With-replacement exposure concentration supporting Eq. (F.9).', edits: [] },
  E13: {
    id: 'E13', label: 'Lem. E.13*', sub: 'RR exposure', x: 1023, y: 572, w: 189, h: 38,
    kind: 'cut', stage: 'App. E · Demote', badge: 'Demote / Trim', page: 'p. 48',
    title: 'Lemma E.13', subtitle: 'Exposure concentration under random reshuffling (RR)',
    desc: 'Random reshuffling exposure concentration lemma.',
    edits: [
      'Keep Eq. (E.51) as a 1-line proof that RR expected exposure variance ≤ WR.',
      'Demote or prune the heavy high-probability cube-root block together with Eq. (F.10)–(F.13).'
    ]
  }
};

/* Visible DAG edges between main stages I–IV */
const VISIBLE_EDGES = [
  /* Stage I: App. A (2 parallel tracks) */
  { from: 'A1', to: 'A3', kind: 'trunk', route: 'v' },
  { from: 'A3', to: 'A4', kind: 'main',  route: 'v' },
  { from: 'A1', to: 'A2', kind: 'main',  route: 'left-arc' },
  { from: 'A2', to: 'A5', kind: 'main',  route: 'v' },

  /* Stage I -> Stage II */
  { from: 'A2', to: 'B1', kind: 'trunk', route: 'h' },
  { from: 'A4', to: 'B2', kind: 'main',  route: 'h' },
  { from: 'A5', to: 'B4', kind: 'main',  route: 'h' },

  /* Stage II: App. B */
  { from: 'B1', to: 'B3', kind: 'trunk', route: 'right-arc' },
  { from: 'B2', to: 'B3', kind: 'trunk', route: 'v' },
  { from: 'B3', to: 'B4', kind: 'main',  route: 'v' },

  /* Stage II -> Stage III (Bifurcation into Functional Approx & Gen/Stab) */
  { from: 'B2', to: 'C1', kind: 'main',   route: 'h' },
  { from: 'B2', to: 'D2', kind: 'main',   route: 'h' },
  { from: 'B2', to: 'D1', kind: 'branch', route: 'h' },

  /* Branch 1: Functional Approximation (App. C -> Prop. F.1) */
  { from: 'C1', to: 'C2', kind: 'main',   route: 'h' },
  { from: 'C2', to: 'C5', kind: 'trunk',  route: 'h' },
  { from: 'C5', to: 'F1', kind: 'main',   route: 'h' },
  { from: 'C2', to: 'C3', kind: 'branch', route: 'v' },
  { from: 'C3', to: 'C4', kind: 'branch', route: 'h' },
  { from: 'C5', to: 'F2', kind: 'branch', route: 'diag-down' },

  /* Branch 2: Generalization & Stability (App. D -> Prop. F.3*) */
  { from: 'D2', to: 'D4', kind: 'main',   route: 'h' },
  { from: 'D4', to: 'D5', kind: 'main',   route: 'h' },
  { from: 'D5', to: 'F3', kind: 'main',   route: 'h' },
  { from: 'D1', to: 'D3', kind: 'branch', route: 'h' },
  { from: 'D3', to: 'D6', kind: 'branch', route: 'h' },
  { from: 'D3', to: 'D4', kind: 'branch', route: 'v-up' },

  /* Stage III -> Stage IV: Two Branches Converge into General Law */
  { from: 'F1', to: 'F4',   kind: 'main', route: 'h' },
  { from: 'F3', to: 'F4',   kind: 'main', route: 'h' },
  { from: 'F4', to: 'ALG1', kind: 'main', route: 'v' }
];

/* Auxiliary logical dependencies (including App. E lemmas) for click-to-inspect & relation highlight */
const AUX_LINKS = [
  ['A3', 'B1'], ['A2', 'B4'], ['B1', 'C5'], ['B1', 'F4'], ['B3', 'C1'], ['B3', 'C5'],
  ['B4', 'C3'], ['B4', 'D6'], ['A4', 'D1'], ['A5', 'D5'], ['C1', 'F1'], ['C1', 'F4'],
  ['F1', 'ALG1'], ['F3', 'ALG1'],
  ['E1', 'B2'], ['E1', 'B3'], ['E1', 'C1'], ['E1', 'D1'],
  ['E2', 'B4'],
  ['E3', 'B4'], ['E3', 'D3'],
  ['E4', 'A2'], ['E4', 'B4'], ['E4', 'D6'],
  ['E5', 'D2'], ['E5', 'D4'], ['E5', 'D6'],
  ['E6', 'C5'], ['E6', 'F2'], ['E6', 'D3'],
  ['E7', 'C4'], ['E7', 'C5'],
  ['E8', 'D2'], ['E8', 'D4'], ['E8', 'D5'],
  ['E9', 'D1'], ['E9', 'D2'], ['E9', 'E11'],
  ['E10', 'E11'], ['E10', 'E12'], ['E10', 'E13'], ['E10', 'D3'],
  ['E11', 'D4'],
  ['E12', 'D4'], ['E12', 'F3'],
  ['E13', 'F3']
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
const svgEl = document.getElementById('dag-svg');
const viewportGroup = document.getElementById('viewport-group');
const lanesLayer = document.getElementById('lanes-layer');
const edgesLayer = document.getElementById('edges-layer');
const nodesLayer = document.getElementById('nodes-layer');
const canvasPane = document.getElementById('canvas-pane');
const zoomReadout = document.getElementById('zoom-readout');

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
    const x2 = b.x + b.w / 2, y2 = b.y - 3;
    return `M ${x1} ${y1} L ${x2} ${y2}`;
  }
  if (e.route === 'v-up') {
    const x1 = a.x + a.w / 2, y1 = a.y;
    const x2 = b.x + b.w / 2, y2 = b.y + b.h + 3;
    return `M ${x1} ${y1} L ${x2} ${y2}`;
  }
  if (e.route === 'left-arc') {
    const x1 = a.x, y1 = a.y + a.h / 2;
    const x2 = b.x - 3, y2 = b.y + b.h / 2;
    const cx = a.x - 16;
    return `M ${x1} ${y1} C ${cx} ${y1}, ${cx} ${y2}, ${x2} ${y2}`;
  }
  if (e.route === 'right-arc') {
    const x1 = a.x + a.w, y1 = a.y + a.h / 2;
    const x2 = b.x + b.w + 3, y2 = b.y + b.h / 2;
    const cx = a.x + a.w + 18;
    return `M ${x1} ${y1} C ${cx} ${y1}, ${cx} ${y2}, ${x2} ${y2}`;
  }
  if (e.route === 'diag-down') {
    const x1 = a.x + a.w / 2, y1 = a.y + a.h;
    const x2 = b.x + b.w / 2, y2 = b.y - 3;
    const midY = (y1 + y2) / 2;
    return `M ${x1} ${y1} C ${x1} ${midY}, ${x2} ${midY}, ${x2} ${y2}`;
  }

  /* Default horizontal smooth cubic curve */
  const x1 = a.x + a.w;
  const y1 = a.y + a.h / 2;
  const x2 = b.x - 3;
  const y2 = b.y + b.h / 2;
  const dx = Math.max(18, Math.abs(x2 - x1) * 0.48);
  return `M ${x1} ${y1} C ${x1 + dx} ${y1}, ${x2 - dx} ${y2}, ${x2} ${y2}`;
}

function initDiagram() {
  /* 1. Render Lanes */
  LANES.forEach(lane => {
    lanesLayer.appendChild(createSvg('rect', {
      x: lane.x, y: lane.y, width: lane.w, height: lane.h, rx: 14, class: lane.cls
    }));
    const t = createSvg('text', { x: lane.x + 14, y: lane.y + 23, class: 'lane-title' });
    t.textContent = lane.title;
    lanesLayer.appendChild(t);

    const s = createSvg('text', { x: lane.x + 14, y: lane.y + 39, class: 'lane-sub' });
    s.textContent = lane.sub;
    lanesLayer.appendChild(s);
  });

  /* 2. Render Edges */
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

  /* 3. Render Nodes */
  Object.values(NODES).forEach(n => {
    const g = createSvg('g', {
      class: `node-group node-${n.kind}`,
      'data-node': n.id,
      tabindex: '0',
      role: 'button',
      'aria-label': `${n.title}: ${n.subtitle}`
    });

    g.appendChild(createSvg('rect', {
      x: n.x, y: n.y, width: n.w, height: n.h, rx: 12, class: 'node-rect'
    }));

    const cy = n.y + (n.sub ? n.h * 0.39 : n.h * 0.52);
    const lbl = createSvg('text', {
      x: n.x + n.w / 2, y: cy, 'text-anchor': 'middle', 'dominant-baseline': 'central', class: 'node-label'
    });
    lbl.textContent = n.label;
    g.appendChild(lbl);

    if (n.sub) {
      const sub = createSvg('text', {
        x: n.x + n.w / 2, y: n.y + n.h * 0.72, 'text-anchor': 'middle', 'dominant-baseline': 'central', class: 'node-sublabel'
      });
      sub.textContent = n.sub;
      g.appendChild(sub);
    }

    if (n.edits.length > 0) {
      g.appendChild(createSvg('circle', {
        cx: n.x + n.w - 8, cy: n.y + 8, r: 4.5, class: 'todo-dot'
      }));
    }

    g.addEventListener('click', (ev) => {
      ev.stopPropagation();
      selectNode(n.id, true);
    });
    g.addEventListener('keydown', (ev) => {
      if (ev.key === 'Enter' || ev.key === ' ') {
        ev.preventDefault();
        selectNode(n.id, true);
      }
    });

    nodesLayer.appendChild(g);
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
          <span class="todo-card-name">${n.label} · ${n.subtitle}</span>
          <span class="todo-card-page">${n.page}</span>
        </div>
      `;
      const ul = document.createElement('ul');
      ul.className = 'todo-card-ul';
      n.edits.forEach(item => {
        const li = document.createElement('li');
        li.textContent = item;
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
  if (activeFilter === 'main') return node.kind === 'main';
  if (activeFilter === 'todo') return node.edits.length > 0;
  if (activeFilter === 'aux') return node.id.startsWith('E');
  return true;
}

function selectNode(id, switchToNodeTab = false) {
  if (!NODES[id]) return;
  selectedId = id;
  if (switchToNodeTab) switchTab('node');
  renderState();
}

function renderState() {
  /* Update Filter Buttons */
  document.querySelectorAll('.filter-btn').forEach(btn => {
    btn.classList.toggle('is-active', btn.dataset.filter === activeFilter);
  });

  const relParents = PARENTS[selectedId] || new Set();
  const relChildren = CHILDREN[selectedId] || new Set();

  /* Update Nodes */
  nodesLayer.querySelectorAll('.node-group').forEach(g => {
    const id = g.dataset.node;
    const node = NODES[id];
    const isSel = id === selectedId;
    const isRel = relParents.has(id) || relChildren.has(id);
    const inFilter = matchesFilter(node);

    g.classList.toggle('is-selected', isSel);
    g.classList.toggle('is-related', isRel && !isSel);
    g.classList.toggle('is-dimmed', !inFilter && !isSel && !isRel);
  });

  /* Update Edges */
  edgesLayer.querySelectorAll('.edge-path').forEach(p => {
    const u = p.dataset.from;
    const v = p.dataset.to;
    const touchesSel = (u === selectedId || v === selectedId);
    const bothVisible = matchesFilter(NODES[u]) && matchesFilter(NODES[v]);

    p.classList.toggle('is-highlighted', touchesSel);
    p.classList.toggle('is-dimmed', !touchesSel && !bothVisible);
  });

  /* Update Inspector Panel */
  const n = NODES[selectedId];
  const badge = document.getElementById('detail-badge');
  badge.textContent = n.badge;
  badge.className = 'role-badge' +
    (n.kind === 'trunk' ? ' is-trunk' : n.kind === 'branch' ? ' is-branch' : n.kind === 'cut' ? ' is-cut' : '');

  document.getElementById('detail-stage').textContent = n.stage;
  document.getElementById('detail-page').textContent = n.page;
  document.getElementById('detail-title').textContent = n.title;
  document.getElementById('detail-subtitle').textContent = n.subtitle;
  document.getElementById('detail-desc').textContent = n.desc;

  renderDepChips('detail-parents', Array.from(relParents));
  renderDepChips('detail-children', Array.from(relChildren));

  const editBox = document.getElementById('edit-box');
  const editTitle = document.getElementById('edit-title');
  const editList = document.getElementById('edit-list');
  editList.replaceChildren();

  if (n.edits.length > 0) {
    editBox.className = 'edit-box';
    editTitle.textContent = `Action TODOs (${n.edits.length})`;
    n.edits.forEach(text => {
      const li = document.createElement('li');
      li.textContent = text;
      editList.appendChild(li);
    });
  } else {
    editBox.className = 'edit-box is-none';
    editTitle.textContent = 'Revision Status';
    const li = document.createElement('li');
    li.textContent = 'No structural rewrite required for this node; retain as verified.';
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
    btn.className = 'dep-chip' + (target.kind === 'main' ? ' is-main' : '');
    btn.textContent = target.label;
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
   Smooth Pan & Zoom (Desktop Mouse Wheel + Drag + Touch Pinch/Pan + Fit)
   ============================================================================ */
function applyTransform() {
  viewportGroup.setAttribute('transform', `translate(${panX.toFixed(2)}, ${panY.toFixed(2)}) scale(${zoom.toFixed(3)})`);
  zoomReadout.textContent = `${Math.round(zoom * 100)}%`;
}

function fitToView() {
  zoom = 1;
  panX = 0;
  panY = 0;
  applyTransform();
}

function setZoomAtCenter(nextZoom) {
  const clamped = Math.min(2.6, Math.max(0.55, nextZoom));
  const cx = VIEW_W / 2;
  const cy = VIEW_H / 2;
  const scaleRatio = clamped / zoom;
  panX = cx - (cx - panX) * scaleRatio;
  panY = cy - (cy - panY) * scaleRatio;
  zoom = clamped;
  applyTransform();
}

function setupPanZoom() {
  let isDragging = false;
  let startX = 0;
  let startY = 0;
  let startPanX = 0;
  let startPanY = 0;

  function clientToSvgDelta(dx, dy) {
    const rect = svgEl.getBoundingClientRect();
    const scaleX = VIEW_W / Math.max(1, rect.width);
    const scaleY = VIEW_H / Math.max(1, rect.height);
    const s = Math.max(scaleX, scaleY);
    return { dx: dx * s, dy: dy * s };
  }

  canvasPane.addEventListener('pointerdown', (e) => {
    if (e.target.closest('.node-group')) return;
    isDragging = true;
    startX = e.clientX;
    startY = e.clientY;
    startPanX = panX;
    startPanY = panY;
    canvasPane.classList.add('is-panning');
    canvasPane.setPointerCapture(e.pointerId);
  });

  canvasPane.addEventListener('pointermove', (e) => {
    if (!isDragging) return;
    const { dx, dy } = clientToSvgDelta(e.clientX - startX, e.clientY - startY);
    panX = startPanX + dx;
    panY = startPanY + dy;
    applyTransform();
  });

  const endDrag = (e) => {
    if (!isDragging) return;
    isDragging = false;
    canvasPane.classList.remove('is-panning');
    try { canvasPane.releasePointerCapture(e.pointerId); } catch (_) {}
  };
  canvasPane.addEventListener('pointerup', endDrag);
  canvasPane.addEventListener('pointercancel', endDrag);

  canvasPane.addEventListener('wheel', (e) => {
    e.preventDefault();
    const factor = e.deltaY < 0 ? 1.12 : 0.89;
    setZoomAtCenter(zoom * factor);
  }, { passive: false });

  document.getElementById('btn-zoom-in').addEventListener('click', () => setZoomAtCenter(zoom * 1.18));
  document.getElementById('btn-zoom-out').addEventListener('click', () => setZoomAtCenter(zoom / 1.18));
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

/* Boot */
initDiagram();
setupPanZoom();
fitToView();
renderState();
