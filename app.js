/* ============================================================================
   EMA Theory Roadmap — LaTeX Times Interactive Dependency Tree
   Zero external runtime dependencies; ready for GitHub Pages & offline use.
   ============================================================================ */

const SVG_NS = 'http://www.w3.org/2000/svg';
const VIEW_W = 1240;
const VIEW_H = 650;

/* Helper: Render lightweight LaTeX-style inline tokens to Times-italic SVG <tspan> or HTML */
function appendSvgMath(textEl, segments) {
  segments.forEach(seg => {
    if (typeof seg === 'string') {
      textEl.appendChild(document.createTextNode(seg));
      return;
    }
    const ts = document.createElementNS(SVG_NS, 'tspan');
    if (seg.it) ts.setAttribute('font-style', 'italic');
    if (seg.sub) {
      ts.setAttribute('dy', '3.2');
      ts.setAttribute('font-size', '8.8');
      if (seg.subIt) ts.setAttribute('font-style', 'italic');
      ts.textContent = seg.sub;
      textEl.appendChild(ts);
      const reset = document.createElementNS(SVG_NS, 'tspan');
      reset.setAttribute('dy', '-3.2');
      reset.textContent = '\u200B';
      textEl.appendChild(reset);
      return;
    }
    if (seg.sup) {
      ts.setAttribute('dy', '-3.6');
      ts.setAttribute('font-size', '8.5');
      ts.textContent = seg.sup;
      textEl.appendChild(ts);
      const reset = document.createElementNS(SVG_NS, 'tspan');
      reset.setAttribute('dy', '3.6');
      reset.textContent = '\u200B';
      textEl.appendChild(reset);
      return;
    }
    ts.textContent = seg.t || '';
    textEl.appendChild(ts);
  });
}

const LANES = [
  {
    x: 14, y: 14, w: 170, h: 444, cls: 'lane-box',
    title: 'I · App. A: Setting',
    sub: ['Variational Lens & ', { t: 'λ', it: true }, ' > 0']
  },
  {
    x: 202, y: 14, w: 174, h: 444, cls: 'lane-box',
    title: 'II · App. B: Optimization',
    sub: ['Shared Analysis Engine']
  },
  {
    x: 394, y: 14, w: 594, h: 214, cls: 'lane-box-branch-top',
    title: 'III-A · Branch 1: Functional Approximation (App. C → Prop. F.1)',
    sub: ['Decaying-LR Regime → Law 2:  1 − ', { t: 'β', it: true }, { sub: 't', subIt: true }, ' ∝ √', { t: 'α', it: true }, { sub: 't', subIt: true }]
  },
  {
    x: 394, y: 244, w: 594, h: 214, cls: 'lane-box-branch-bot',
    title: 'III-B · Branch 2: Generalization & Stability (App. D → Prop. F.3*)',
    sub: ['Constant-LR (Decoupled WD ', { t: 'λ', it: true }, ' > 0) → Law 1:  1 − ', { t: 'β', it: true }, { sub: '∞' }, ' ≍ ', { t: 'b', it: true }, '/', { t: 'N', it: true }]
  },
  {
    x: 1006, y: 14, w: 220, h: 444, cls: 'lane-box-final',
    title: 'IV · App. F: General Law',
    sub: ['Two Branches Converge']
  },
  {
    x: 14, y: 476, w: 1212, h: 158, cls: 'lane-box-aux',
    title: 'V · Auxiliary Lemma Bank (Appendix E · 12 Necessary Lemmas + 1 Trim)',
    sub: ['Technical lemmas supporting the Red/Blue derivation chain — click any lemma to highlight dependencies']
  }
];

/* All 38 numbered theoretical results verified against icml_paper.pdf (53 pages) */
const NODES = {
  /* Stage I: Appendix A */
  A1: {
    id: 'A1', label: 'Def. A.1*', sub: ['Dynamics + ', { t: 'λ', it: true }], x: 30, y: 74, w: 138, h: 44,
    kind: 'main', stage: 'Stage I · App. A', badge: '8-Page Main Text', page: 'p. 7',
    pruning: 'required',
    pruningText: 'Core Main Text (§2): Root notation of the entire paper.',
    title: 'Definition A.1', subtitle: 'Optimization dynamics',
    descHtml: 'Unified notation root (§2 Setup) for online iterates <span class="math"><var>w</var><sub><var>t</var></sub></span>, EMA iterates <span class="math"><var>w̃</var><sub><var>t</var></sub></span>, step sizes <span class="math"><var>α</var><sub><var>t</var></sub></span>, and decay schedule <span class="math"><var>β</var><sub><var>t</var></sub></span>. Splits into two parallel tracks: variational (Lem. A.3 → Prop. A.4) and regularity (Ass. A.2* → Prop. A.5*).',
    edits: [
      'Introduce decoupled weight decay <span class="math"><var>λ</var> &gt; 0</span> directly in the update: <span class="math"><var>w</var><sub><var>t</var>+1</sub> = (1 − <var>α</var><sub><var>t</var></sub><var>λ</var>)<var>w</var><sub><var>t</var></sub> − <var>α</var><sub><var>t</var></sub><var>u</var><sub><var>t</var></sub></span>.',
      'Highlight that this single form covers standard <span class="math">ℓ<sub>2</sub></span>-regularized SGD and AdamW simultaneously.'
    ]
  },
  A3: {
    id: 'A3', label: 'Lem. A.3', sub: ['EMA expansion'], x: 30, y: 144, w: 138, h: 40,
    kind: 'trunk', stage: 'Stage I · App. A', badge: 'Required Bridge (App.)', page: 'p. 8',
    pruning: 'required',
    pruningText: 'Cannot cut: load-bearing algebraic bridge between Def. A.1 and Prop. A.4 / Lem. B.1. Defer proof to Appendix A.',
    title: 'Lemma A.3', subtitle: 'EMA expansion',
    descHtml: 'Pure algebraic historical expansion Eq. (A.8) underpinning the moving quadratic potential. Independent of Ass. A.2.',
    edits: []
  },
  A4: {
    id: 'A4', label: 'Prop. A.4', sub: ['Moving ', { t: 'φ', it: true }, { sub: 't', subIt: true }], x: 30, y: 208, w: 138, h: 44,
    kind: 'main', stage: 'Stage I · App. A', badge: '8-Page Main Text', page: 'p. 9',
    pruning: 'required',
    pruningText: 'Core Main Text (§2): Paper headline variational lens.',
    title: 'Property A.4', subtitle: 'Variational characterization of EMA',
    descHtml: 'Paper headline lens (§2): EMA is exact gradient descent on the moving quadratic potential <span class="math"><var>φ</var><sub><var>t</var></sub></span> with step size <span class="math">1 − <var>β</var><sub><var>t</var></sub></span>.',
    edits: []
  },
  A2: {
    id: 'A2', label: 'Ass. A.2*', sub: ['Regularity + ', { t: 'λ', it: true }], x: 30, y: 296, w: 138, h: 44,
    kind: 'main', stage: 'Stage I · App. A', badge: '8-Page Main Text', page: 'p. 7',
    pruning: 'required',
    pruningText: 'Core Main Text (§2): Replaces global strong convexity across the whole paper.',
    title: 'Assumption A.2', subtitle: 'Objective regularity & stochastic updates',
    descHtml: 'Core regularity assumptions (§2 Setup) shared across SGD and AdamW without global strong convexity.',
    edits: [
      'Introduce decoupled weight decay <span class="math"><var>λ</var> &gt; 0</span> and replace global strong convexity with local <span class="math"><var>ϱ</var></span>-weak convexity / flat basin (<span class="math"><var>ϱ</var> &lt; <var>λ</var></span>).',
      'Simplify unused general <span class="math"><var>p</var> ∈ (1, 2]</span> moment conditions to <span class="math"><var>p</var> = 2</span> in the main text.'
    ]
  },
  A5: {
    id: 'A5', label: 'Prop. A.5*', sub: ['SGD & AdamW'], x: 30, y: 374, w: 138, h: 44,
    kind: 'main', stage: 'Stage I · App. A', badge: '8-Page Main Text', page: 'p. 10',
    pruning: 'required',
    pruningText: 'Core Main Text (§2): Instantiates SGD and projection-free AdamW.',
    title: 'Property A.5', subtitle: 'Characterization of optimizer updates',
    descHtml: 'Maps SGD/Momentum, Clipped SGD, and AdamW into the unified update framework (parallel to Prop. A.4).',
    edits: [
      'Add 2-line induction for AdamW projection-free boundedness under decoupled WD: <span class="math">‖<var>w</var><sub><var>t</var></sub>‖<sub>∞</sub> ≤ max{‖<var>w</var><sub>0</sub>‖<sub>∞</sub>, <var>Γ</var>/<var>λ</var>}</span> (<span class="math"><var>ε</var></span>-free).',
      'Distinguish worst-case <span class="math">1/<var>ε</var></span> from trajectory-level effective sensitivity <span class="math"><var>κ</var><sub><var>t</var>,eff</sub> ∝ (<var>v̲</var><sub><var>t</var></sub><sup>1/2</sup> + <var>ε</var>)<sup>−1</sup></span>.',
      'Keep Muon / signSGD / normalized <span class="math">ℓ<sub><var>p</var></sub></span> proofs in Appendix A.'
    ]
  },

  /* Stage II: Appendix B */
  B1: {
    id: 'B1', label: 'Lem. B.1', sub: ['Tracking lag'], x: 220, y: 80, w: 138, h: 42,
    kind: 'trunk', stage: 'Stage II · App. B', badge: 'Required Bridge (App.)', page: 'p. 12',
    pruning: 'required',
    pruningText: 'Cannot cut: directly feeds Thm. B.3, Thm. C.5, and Prop. F.4. Summarize in §3, keep full proof in Appendix B.',
    title: 'Lemma B.1', subtitle: 'Pathwise tracking bounds',
    descHtml: 'Pathwise lag bounds on <span class="math">‖<var>w̃</var><sub><var>t</var></sub> − <var>w</var><sub><var>t</var></sub>‖</span> via <span class="math"><var>τ</var><sub><var>t</var></sub></span> and <span class="math"><var>q</var><sub><var>t</var></sub><sup>(2)</sup></span> (parallel to Prop. B.2).',
    edits: []
  },
  B2: {
    id: 'B2', label: 'Prop. B.2', sub: [{ t: 'c', it: true }, { sub: 'T', subIt: true }, ' = ½ tr(', { t: 'Σ', it: true }, { sub: 'T', subIt: true }, ')'], x: 220, y: 172, w: 138, h: 44,
    kind: 'main', stage: 'Stage II · App. B', badge: '8-Page Main Text', page: 'p. 13',
    pruning: 'required',
    pruningText: 'Core Main Text (§3): Central identity connecting moving quadratic energy to historical covariance.',
    title: 'Proposition B.2', subtitle: 'Historical covariance & moving potential',
    descHtml: 'Main text (§3 Optimization Engine): exact identity <span class="math"><var>c</var><sub><var>T</var></sub> = ½ tr(<var>Σ</var><sub><var>T</var></sub>)</span> equating minimum potential energy to half the covariance trace.',
    edits: []
  },
  B3: {
    id: 'B3', label: 'Thm. B.3', sub: ['Spectral ', { t: 'Σ', it: true }, { sub: 'T', subIt: true }], x: 220, y: 270, w: 138, h: 42,
    kind: 'trunk', stage: 'Stage II · App. B', badge: 'Required Bridge (App.)', page: 'p. 14',
    pruning: 'required',
    pruningText: 'Cannot cut: spectral dispersion bridge required by Thm. B.4 and Thm. C.5. Keep proof in Appendix B.',
    title: 'Theorem B.3', subtitle: 'Sharp finite-time directional dispersion',
    descHtml: 'Spectral bounds on <span class="math"><var>Σ</var><sub><var>T</var></sub> = <var>U</var><sub><var>T</var></sub><var>K</var><sub><var>T</var></sub><var>U</var><sub><var>T</var></sub><sup>⊤</sup></span>. Retain proof and 2-page explicit tridiagonal eigenvalues in Appendix B.',
    edits: []
  },
  B4: {
    id: 'B4', label: 'Thm. B.4', sub: [{ t: 'ε', it: true }, '-free moments'], x: 220, y: 374, w: 138, h: 44,
    kind: 'main', stage: 'Stage II · App. B', badge: '8-Page Main Text', page: 'p. 18',
    pruning: 'required',
    pruningText: 'Core Main Text (§3): Key ε-free AdamW dispersion/lag moment bound.',
    title: 'Theorem B.4', subtitle: 'Conditional moments of tracking & dispersion',
    descHtml: 'Main text (§3 Optimization Engine): conditional moment bounds on <span class="math">𝔼[<var>c</var><sub><var>T</var></sub>]</span> and tracking lag; explicitly emphasize the <span class="math"><var>ε</var></span>-free clipped cap <span class="math"><var>G</var><sub><var>t</var></sub> = <var>Γ</var><sub><var>t</var></sub></span> in Eq. (B.57).',
    edits: []
  },

  /* Stage III-A: Branch 1 — Functional Approximation */
  C1: {
    id: 'C1', label: 'Lem. C.1', sub: ['Pred. error ', { t: 'M c', it: true }, { sub: 'T', subIt: true }], x: 414, y: 74, w: 122, h: 42,
    kind: 'trunk', stage: 'Branch 1 · Func. Approx', badge: 'Required Bridge (App.)', page: 'p. 21',
    pruning: 'required',
    pruningText: 'Cannot cut: translates c_T into prediction error for Thm. C.2, Prop. F.1, and Prop. F.4. Keep proof in Appendix C.',
    title: 'Lemma C.1', subtitle: 'Global & local predictive representation',
    descHtml: 'Bounds EMA-vs-ensemble prediction error by <span class="math"><var>M</var>(<var>x</var>)<var>c</var><sub><var>T</var></sub></span> (Part 1). Keep full proof in Appendix C.',
    edits: []
  },
  C2: {
    id: 'C2', label: 'Thm. C.2', sub: ['Dispersion vs lag'], x: 558, y: 74, w: 124, h: 44,
    kind: 'main', stage: 'Branch 1 · Func. Approx', badge: '8-Page Main Text', page: 'p. 23',
    pruning: 'required',
    pruningText: 'Core Main Text (§4.1): Explains why EMA beats the online iterate via dispersion vs. tracking lag.',
    title: 'Theorem C.2', subtitle: 'Finite-time predictive & objective comparison',
    descHtml: 'Main text (§4.1 Functional Approximation): prediction-space <span class="math"><var>μ</var></span>-strong convexity trade-off between historical dispersion gain and tracking lag.',
    edits: []
  },
  C5: {
    id: 'C5', label: 'Thm. C.5', sub: ['Correlated hist.'], x: 704, y: 74, w: 122, h: 42,
    kind: 'trunk', stage: 'Branch 1 · Func. Approx', badge: 'Required Bridge (App.)', page: 'p. 27',
    pruning: 'required',
    pruningText: 'Cannot cut: Eq. (C.37) feeds directly into Prop. F.1 (Law 2). Keep nested Eq. (C.35) and AR(1) in Appendix C.',
    title: 'Theorem C.5', subtitle: 'Predictive benefit under correlated history',
    descHtml: 'Correlated-history lower bound Eq. (C.37) feeding Prop. F.1 and Cor. F.2; keep nested Eq. (C.35) and AR(1) in Appendix C.',
    edits: []
  },
  F1: {
    id: 'F1', label: 'Prop. F.1', sub: ['Law 2: √', { t: 'α', it: true }, { sub: 't', subIt: true }], x: 848, y: 74, w: 122, h: 44,
    kind: 'main', stage: 'Branch 1 · Func. Approx', badge: '8-Page Main Text', page: 'p. 49',
    pruning: 'required',
    pruningText: 'Core Main Text (§4.1): Branch 1 headline conclusion feeding Algorithm 1.',
    title: 'Proposition F.1', subtitle: 'Minimax weight functional & suffix scaling',
    descHtml: 'Main text (§4.1 Branch 1 Conclusion — Law 2): derives <span class="math">1 − <var>β</var><sub><var>t</var></sub> ∝ √<var>α</var><sub><var>t</var></sub></span> with automatic <span class="math">2/(<var>t</var>+2)</span> early warmup.',
    edits: []
  },
  C3: {
    id: 'C3', label: 'Cor. C.3', sub: ['Expected risk'], x: 558, y: 162, w: 124, h: 40,
    kind: 'branch', stage: 'Branch 1 · Optional Leaf', badge: 'Optional Branch', page: 'p. 25',
    pruning: 'safe',
    pruningText: 'Safe to cut / keep in Appendix: zero Red or Blue theorems cite Cor. C.3. Removing it does NOT break the chain to Algorithm 1.',
    title: 'Corollary C.3', subtitle: 'Expected risk comparison',
    descHtml: 'Expectation corollary of Thm. C.2 (using Thm. B.4); optional side leaf.',
    edits: []
  },
  C4: {
    id: 'C4', label: 'Rem. C.4', sub: ['Lag & secant'], x: 704, y: 162, w: 122, h: 40,
    kind: 'branch', stage: 'Branch 1 · Optional Leaf', badge: 'Optional Branch', page: 'p. 26',
    pruning: 'safe',
    pruningText: 'Safe to cut / keep in Appendix: terminal leaf. Removing it does NOT break any downstream derivation.',
    title: 'Remark C.4', subtitle: 'Explicit lag & secant bounds',
    descHtml: 'Explicit lag and secant technical bounds; optional side leaf.',
    edits: []
  },
  F2: {
    id: 'F2', label: 'Cor. F.2', sub: ['Const-', { t: 'β', it: true }, ' limit'], x: 848, y: 162, w: 122, h: 40,
    kind: 'branch', stage: 'Branch 1 · Optional Leaf', badge: 'Optional Branch', page: 'p. 50',
    pruning: 'safe',
    pruningText: 'Safe to cut / keep in Appendix: terminal leaf off Thm. C.5. Removing it does NOT break the chain to Algorithm 1.',
    title: 'Corollary F.2', subtitle: 'Asymptotic risk-lag optimum (constant β)',
    descHtml: 'Constant-<span class="math"><var>β</var></span> asymptotic limit branching directly off Thm. C.5 (not Prop. F.1).',
    edits: []
  },

  /* Stage III-B: Branch 2 — Generalization & Stability */
  D2: {
    id: 'D2', label: 'Thm. D.2', sub: ['Sample influence'], x: 414, y: 306, w: 122, h: 42,
    kind: 'trunk', stage: 'Branch 2 · Gen. & Stab.', badge: 'Required Bridge (App.)', page: 'p. 31',
    pruning: 'required',
    pruningText: 'Cannot cut: motivates 2nd-moment exposure variance and directly feeds Thm. D.4*. Independent of Thm. D.1.',
    title: 'Theorem D.2', subtitle: 'Propagation & cancellation of sample influence',
    descHtml: 'Independent of Thm. D.1. Shows why 1st-moment stability misses <span class="math"><var>b</var>/<var>N</var></span> scaling, motivating 2nd-moment exposure variance.',
    edits: []
  },
  D4: {
    id: 'D4', label: 'Thm. D.4*', sub: ['Retained exp.'], x: 558, y: 306, w: 124, h: 44,
    kind: 'main', stage: 'Branch 2 · Gen. & Stab.', badge: '8-Page Main Text', page: 'p. 36',
    pruning: 'required',
    pruningText: 'Core Main Text (§4.2): Verified independent of Thm. D.1 & Thm. D.3.',
    title: 'Theorem D.4', subtitle: 'Finite-sample generalization from retained exposure',
    descHtml: 'Main text (§4.2 Generalization & Stability): minibatch retained-exposure generalization bound Eq. (D.43). Verified independent of Thm. D.1 / D.3.',
    edits: [
      'Keep minibatch Eq. (D.43) cleanly on the main trunk.',
      'Remove the redundant <span class="math"><var>b</var> = 1</span> duplicate statement Eq. (D.42).'
    ]
  },
  D5: {
    id: 'D5', label: 'Rem. D.5*', sub: ['WD & ', { t: 'κ', it: true }, { sub: 't,eff' }], x: 704, y: 306, w: 122, h: 44,
    kind: 'main', stage: 'Branch 2 · Gen. & Stab.', badge: '8-Page Main Text', page: 'p. 38',
    pruning: 'required',
    pruningText: 'Core Main Text (§4.2): Supplies contraction rate r < 1 via decoupled weight decay.',
    title: 'Remark D.5', subtitle: 'Stability regimes & optimizer specializations',
    descHtml: 'Main text (§4.2): instantiates contraction rate <span class="math"><var>r</var></span> for SGD and AdamW without global strong convexity.',
    edits: [
      'Replace global <span class="math"><var>λ</var></span>-strongly convex SGD with decoupled weight decay <span class="math"><var>λ</var> &gt; 0</span> + local <span class="math"><var>ϱ</var></span>-weakly convex basin (<span class="math"><var>ϱ</var> &lt; <var>λ</var></span>), giving <span class="math"><var>r</var> = 1 − <var>α</var>(<var>λ</var> − <var>ϱ</var>) &lt; 1</span>.',
      'Add trajectory-level small-<span class="math"><var>κ</var><sub><var>t</var>,eff</sub></span> AdamW specialization.',
      'Fix all 5 broken Eq. (??) references on pp. 38–39 → Eq. (D.44).'
    ]
  },
  F3: {
    id: 'F3', label: 'Prop. F.3*', sub: ['Law 1: ', { t: 'b', it: true }, '/', { t: 'N', it: true }], x: 848, y: 306, w: 122, h: 44,
    kind: 'main', stage: 'Branch 2 · Gen. & Stab.', badge: '8-Page Main Text', page: 'p. 51',
    pruning: 'required',
    pruningText: 'Core Main Text (§4.2): Branch 2 headline conclusion feeding Prop. F.4 & Algorithm 1.',
    title: 'Proposition F.3', subtitle: 'General finite-sample stability ceiling',
    descHtml: 'Main text (§4.2 Branch 2 Conclusion — Law 1): derives the general scaling <span class="math">1 − <var>β</var><sub>∞</sub> ≍ <var>b</var>/<var>N</var></span>.',
    edits: [
      'Replace global strong convexity with decoupled WD contraction <span class="math"><var>r</var> = 1 − <var>α</var>(<var>λ</var> − <var>ϱ</var>)</span>.',
      'Lead with 2-line expected <span class="math"><var>L</var><sup>2</sup></span> exposure variance → <span class="math">1 − <var>β</var><sub>∞</sub> ≍ <var>b</var>/<var>N</var></span> (WR trunk + 1-line Eq. E.51 showing RR variance ≤ WR).',
      'Position high-probability bound Eq. (F.9) as single-run calibration; cut/demote Eq. (F.10)–(F.13).',
      'Fix broken Eq. (??) on p. 51 → Eq. (D.44).'
    ]
  },
  D1: {
    id: 'D1', label: 'Thm. D.1', sub: ['Perturb. memory'], x: 414, y: 392, w: 122, h: 40,
    kind: 'branch', stage: 'Branch 2 · Optional Leaf', badge: 'Optional Branch', page: 'p. 29',
    pruning: 'safe',
    pruningText: 'Safe to cut / keep in Appendix: only feeds Thm. D.3 and Cor. D.6. Zero Red/Blue theorems depend on it.',
    title: 'Theorem D.1', subtitle: 'Perturbation memory & signed generalization',
    descHtml: 'Parallel to Thm. D.2. Feeds dataset variance (Thm. D.3) and signed transfer (Cor. D.6), not required for Prop. F.3.',
    edits: []
  },
  D3: {
    id: 'D3', label: 'Thm. D.3', sub: ['Dataset variance'], x: 558, y: 392, w: 124, h: 40,
    kind: 'branch', stage: 'Branch 2 · Optional Leaf', badge: 'Optional Branch', page: 'p. 33',
    pruning: 'safe',
    pruningText: 'Safe to cut / keep in Appendix: standalone 4-page Hoeffding/Efron–Stein branch. Verified NOT used by Thm. D.4 or Prop. F.3.',
    title: 'Theorem D.3', subtitle: 'Dataset variance & order-resolved memory',
    descHtml: 'Standalone 4-page Hoeffding/Efron–Stein dataset variance decomposition; optional side branch.',
    edits: []
  },
  D6: {
    id: 'D6', label: 'Cor. D.6', sub: ['Signed transfer'], x: 704, y: 392, w: 122, h: 40,
    kind: 'branch', stage: 'Branch 2 · Optional Leaf', badge: 'Optional Branch', page: 'p. 39',
    pruning: 'safe',
    pruningText: 'Safe to cut / keep in Appendix: terminal leaf. Removing it does NOT break any downstream derivation.',
    title: 'Corollary D.6', subtitle: 'Finite-sample transfer of signed gap',
    descHtml: 'Signed generalization gap transfer; optional side leaf (fix its broken ref to Eq. D.44 if kept in Appendix).',
    edits: []
  },

  /* Stage IV: Convergence — General Law */
  F4: {
    id: 'F4', label: 'Prop. F.4', sub: ['Calibrated decay'], x: 1030, y: 162, w: 172, h: 52,
    kind: 'main', stage: 'Stage IV · General Law', badge: '8-Page Main Text', page: 'p. 52',
    pruning: 'required',
    pruningText: 'Core Main Text (§5): Synthesis bridge merging Law 1 and Law 2.',
    title: 'Proposition F.4', subtitle: 'Schedule-independent lag & calibrated decay',
    descHtml: 'Main text (§5): synthesizes Branch 1 (Prop. F.1) and Branch 2 (Prop. F.3*) with tracking lag (Lem. B.1) into a schedule-independent lag bound and closed-form decay rate.',
    edits: []
  },
  ALG1: {
    id: 'ALG1', label: 'Algorithm 1', sub: ['General EMA Law'], x: 1024, y: 272, w: 184, h: 72,
    kind: 'main', stage: 'Stage IV · General Law', badge: '8-Page Main Text', page: 'p. 53',
    pruning: 'required',
    pruningText: 'Headline Deliverable (§5): Final zero-hyperparameter General EMA Law. Keep verbatim.',
    title: 'Algorithm 1', subtitle: 'General EMA Law (Minimax Schedule)',
    descHtml: 'Main text (§5 Headline Deliverable): zero-hyperparameter, <span class="math"><var>κ</var><sub><var>t</var></sub></span>- and <span class="math"><var>ε</var></span>-free general EMA scaling law for deep learning. Keep verbatim.',
    edits: []
  },

  /* Stage V: Auxiliary Lemma Bank (Appendix E · 12 Necessary + 1 Trim) */
  E1:  { id: 'E1',  label: 'Lem. E.1',  sub: ['2nd-mom. id.'],    x: 28,   y: 528, w: 158, h: 38, kind: 'aux', stage: 'App. E · Aux. Lemma', badge: 'Necessary Tool', page: 'p. 41', pruning: 'required', pruningText: 'Necessary tool lemma: supports Prop. B.2, Thm. B.3, Lem. C.1.', title: 'Lemma E.1',  subtitle: 'Weighted second-moment identities', descHtml: 'Algebraic identities converting moving quadratic potential energy into historical covariance trace.', edits: [] },
  E2:  { id: 'E2',  label: 'Lem. E.2',  sub: ['Cond. 2nd mom.'],  x: 199,  y: 528, w: 158, h: 38, kind: 'aux', stage: 'App. E · Aux. Lemma', badge: 'Necessary Tool', page: 'p. 41', pruning: 'required', pruningText: 'Necessary tool lemma: supports Thm. B.4.', title: 'Lemma E.2',  subtitle: 'Conditional second moments', descHtml: 'Conditional second-moment decomposition backing Thm. B.4.', edits: [] },
  E3:  { id: 'E3',  label: 'Lem. E.3',  sub: ['Martingale conc.'],x: 370,  y: 528, w: 158, h: 38, kind: 'aux', stage: 'App. E · Aux. Lemma', badge: 'Necessary Tool', page: 'p. 42', pruning: 'required', pruningText: 'Necessary tool lemma: supports Thm. B.4.', title: 'Lemma E.3',  subtitle: 'Martingale second moment & concentration', descHtml: 'Martingale variance and concentration bounds for accumulated stochastic noise.', edits: [] },
  E4:  { id: 'E4',  label: 'Lem. E.4',  sub: ['Minibatch mom.'],  x: 541,  y: 528, w: 158, h: 38, kind: 'aux', stage: 'App. E · Aux. Lemma', badge: 'Necessary Tool', page: 'p. 42', pruning: 'required', pruningText: 'Necessary tool lemma: supports Ass. A.2* and Thm. B.4.', title: 'Lemma E.4',  subtitle: 'Conditional moments of independent minibatches', descHtml: 'Minibatch conditional moment bounds; simplifies cleanly under <span class="math"><var>p</var> = 2</span>.', edits: [] },
  E5:  { id: 'E5',  label: 'Lem. E.5',  sub: ['Scalar response'], x: 712,  y: 528, w: 158, h: 38, kind: 'aux', stage: 'App. E · Aux. Lemma', badge: 'Necessary Tool', page: 'p. 43', pruning: 'required', pruningText: 'Necessary tool lemma: supports Thm. D.2 and Thm. D.4*.', title: 'Lemma E.5',  subtitle: 'Retained scalar response', descHtml: 'Unrolls scalar linear recursions for perturbation propagation.', edits: [] },
  E6:  { id: 'E6',  label: 'Lem. E.6',  sub: ['Corr. kernel'],    x: 883,  y: 528, w: 158, h: 38, kind: 'aux', stage: 'App. E · Aux. Lemma', badge: 'Necessary Tool', page: 'p. 43', pruning: 'required', pruningText: 'Necessary tool lemma: supports Thm. C.5, Prop. F.3*, and Algorithm 1.', title: 'Lemma E.6',  subtitle: 'Temporal correlation kernel', descHtml: 'Structural bounds on the temporal correlation kernel.', edits: [] },
  E7:  { id: 'E7',  label: 'Lem. E.7',  sub: ['Temporal mom.'],   x: 1054, y: 528, w: 158, h: 38, kind: 'aux', stage: 'App. E · Aux. Lemma', badge: 'Necessary Tool', page: 'p. 44', pruning: 'required', pruningText: 'Necessary tool lemma: supports Thm. C.5.', title: 'Lemma E.7',  subtitle: 'Conditional temporal moments', descHtml: 'Cross-time conditional moment bounds.', edits: [] },
  E8:  { id: 'E8',  label: 'Lem. E.8',  sub: ['Impulse mass'],    x: 28,   y: 578, w: 186, h: 38, kind: 'aux', stage: 'App. E · Aux. Lemma', badge: 'Necessary Tool', page: 'p. 44', pruning: 'required', pruningText: 'Necessary tool lemma: supports Thm. D.2, Thm. D.4*, Rem. D.5*.', title: 'Lemma E.8',  subtitle: 'Mass of the retained impulse response', descHtml: 'Bounds total impulse-response mass for <span class="math">0 ≤ <var>r</var> &lt; 1</span>; directly reusable under decoupled WD.', edits: [] },
  E9:  { id: 'E9',  label: 'Lem. E.9',  sub: ['Replace-one id.'], x: 227,  y: 578, w: 186, h: 38, kind: 'aux', stage: 'App. E · Aux. Lemma', badge: 'Necessary Tool', page: 'p. 46', pruning: 'required', pruningText: 'Necessary tool lemma: supports Thm. D.2 and Lem. E.11.', title: 'Lemma E.9',  subtitle: 'Replace-one generalization identity', descHtml: 'Replace-one algorithmic stability identity linking perturbation to generalization.', edits: [] },
  E10: { id: 'E10', label: 'Lem. E.10', sub: ['Bounded diff.'],   x: 426,  y: 578, w: 186, h: 38, kind: 'aux', stage: 'App. E · Aux. Lemma', badge: 'Necessary Tool', page: 'p. 46', pruning: 'required', pruningText: 'Necessary tool lemma: supports Lem. E.11 and Lem. E.12.', title: 'Lemma E.10', subtitle: 'Bounded differences', descHtml: 'Bounded-differences / Efron–Stein concentration helper.', edits: [] },
  E11: { id: 'E11', label: 'Lem. E.11', sub: ['Cond. gen.'],      x: 625,  y: 578, w: 186, h: 38, kind: 'aux', stage: 'App. E · Aux. Lemma', badge: 'Necessary Tool', page: 'p. 47', pruning: 'required', pruningText: 'Necessary tool lemma: supports Thm. D.4*.', title: 'Lemma E.11', subtitle: 'Conditional generalization from exposure', descHtml: 'Translates retained sample exposure directly into conditional generalization bounds.', edits: [] },
  E12: { id: 'E12', label: 'Lem. E.12', sub: ['WR exposure'],     x: 824,  y: 578, w: 186, h: 38, kind: 'aux', stage: 'App. E · Aux. Lemma', badge: 'Necessary Tool', page: 'p. 48', pruning: 'required', pruningText: 'Necessary tool lemma: supports Thm. D.4* and Prop. F.3* (WR trunk).', title: 'Lemma E.12', subtitle: 'Concentration of retained exposure (WR)', descHtml: 'With-replacement exposure concentration supporting Eq. (F.9).', edits: [] },
  E13: {
    id: 'E13', label: 'Lem. E.13*', sub: ['RR exposure'], x: 1023, y: 578, w: 189, h: 38,
    kind: 'cut', stage: 'App. E · Demote', badge: 'Demote / Trim', page: 'p. 48',
    pruning: 'safe',
    pruningText: 'Trim heavy RR cube-root block: keep only 1-line Eq. (E.51) showing RR variance ≤ WR.',
    title: 'Lemma E.13', subtitle: 'Exposure concentration under random reshuffling (RR)',
    descHtml: 'Random reshuffling exposure concentration lemma.',
    edits: [
      'Keep Eq. (E.51) as a 1-line proof that RR expected exposure variance ≤ WR.',
      'Demote or prune the heavy high-probability cube-root block together with Eq. (F.10)–(F.13).'
    ]
  }
};

/* Visible DAG edges between stages I–IV (100% verified against icml_paper.pdf — no spurious D3->D4 edge) */
const VISIBLE_EDGES = [
  /* Stage I: App. A */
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

  /* Stage II -> Stage III (Bifurcation) */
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

  /* Stage III -> Stage IV: Two Branches Converge into General Law */
  { from: 'F1', to: 'F4',   kind: 'main', route: 'h' },
  { from: 'F3', to: 'F4',   kind: 'main', route: 'h' },
  { from: 'F4', to: 'ALG1', kind: 'main', route: 'v' }
];

/* Auxiliary logical dependencies (including App. E lemmas) for click-to-inspect */
const AUX_LINKS = [
  ['A3', 'B1'], ['A2', 'B4'], ['B1', 'C5'], ['B1', 'F4'], ['B3', 'C1'], ['B3', 'C5'],
  ['B4', 'C3'], ['B4', 'D6'], ['A4', 'D1'], ['A5', 'D5'], ['C1', 'F1'], ['C1', 'F4'],
  ['F1', 'ALG1'], ['F3', 'ALG1'],
  ['E1', 'B2'], ['E1', 'B3'], ['E1', 'C1'], ['E1', 'D1'],
  ['E2', 'B4'],
  ['E3', 'B4'], ['E3', 'D3'],
  ['E4', 'A2'], ['E4', 'B4'], ['E4', 'D6'],
  ['E5', 'D2'], ['E5', 'D4'], ['E5', 'D6'],
  ['E6', 'C5'], ['E6', 'F2'], ['E6', 'D3'], ['E6', 'F3'], ['E6', 'ALG1'],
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
    const x2 = b.x + b.w / 2, y2 = b.y - 3;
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
    const t = createSvg('text', { x: lane.x + 14, y: lane.y + 24, class: 'lane-title' });
    t.textContent = lane.title;
    lanesLayer.appendChild(t);

    const s = createSvg('text', { x: lane.x + 14, y: lane.y + 41, class: 'lane-sub' });
    appendSvgMath(s, lane.sub);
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
      appendSvgMath(sub, n.sub);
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
      if (window.innerWidth <= 900) inspectorEl.classList.remove('is-collapsed');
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
        li.innerHTML = item;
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

  nodesLayer.querySelectorAll('.node-group').forEach(g => {
    const id = g.dataset.node;
    const node = NODES[id];
    const isSel = id === selectedId;
    const isRel = relParents.has(id) || relChildren.has(id);
    const inFilter = matchesFilter(node);

    g.classList.toggle('is-selected', isSel);
    g.classList.toggle('is-related', isRel && !isSel);
    g.classList.toggle('is-dimmed', !inFilter && !isSel && !(activeFilter === 'all' && isRel));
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
  document.getElementById('detail-desc').innerHTML = n.descHtml;

  const pNote = document.getElementById('pruning-note');
  pNote.textContent = n.pruningText;
  pNote.className = 'pruning-note ' + (n.pruning === 'safe' ? 'is-safe' : 'is-required');

  const handleLabel = document.getElementById('sheet-handle-label');
  if (handleLabel) {
    const collapsed = inspectorEl.classList.contains('is-collapsed');
    handleLabel.textContent = `${n.label} (${n.badge}) · ${collapsed ? 'Tap to expand' : 'Tap to collapse'}`;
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
    n.edits.forEach(html => {
      const li = document.createElement('li');
      li.innerHTML = html;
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
    btn.className = 'dep-chip' + (target.kind === 'main' ? ' is-main' : target.kind === 'trunk' ? ' is-trunk' : '');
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
   Smooth Pan & Zoom (Desktop Wheel/Drag + Mobile Single-Finger Pan & Pinch)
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

function setZoomAtPoint(nextZoom, svgCx = VIEW_W / 2, svgCy = VIEW_H / 2) {
  const clamped = Math.min(3.0, Math.max(0.55, nextZoom));
  const ratio = clamped / zoom;
  panX = svgCx - (svgCx - panX) * ratio;
  panY = svgCy - (svgCy - panY) * ratio;
  zoom = clamped;
  applyTransform();
}

function setupPanZoom() {
  const pointers = new Map();
  let lastPinchDist = null;
  let dragStart = null;

  function clientToSvg(clientX, clientY) {
    const pt = svgEl.createSVGPoint();
    pt.x = clientX;
    pt.y = clientY;
    const ctm = svgEl.getScreenCTM();
    return ctm ? pt.matrixTransform(ctm.inverse()) : { x: VIEW_W / 2, y: VIEW_H / 2 };
  }

  canvasPane.addEventListener('pointerdown', (e) => {
    if (e.target.closest('.node-group')) return;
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
      const p0 = clientToSvg(dragStart.x, dragStart.y);
      const p1 = clientToSvg(e.clientX, e.clientY);
      panX = dragStart.panX + (p1.x - p0.x);
      panY = dragStart.panY + (p1.y - p0.y);
      applyTransform();
    } else if (pointers.size === 2) {
      const pts = Array.from(pointers.values());
      const dist = Math.hypot(pts[1].x - pts[0].x, pts[1].y - pts[0].y);
      if (lastPinchDist && dist > 10) {
        const midX = (pts[0].x + pts[1].x) / 2;
        const midY = (pts[0].y + pts[1].y) / 2;
        const svgMid = clientToSvg(midX, midY);
        setZoomAtPoint(zoom * (dist / lastPinchDist), svgMid.x, svgMid.y);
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
    const svgPt = clientToSvg(e.clientX, e.clientY);
    setZoomAtPoint(zoom * factor, svgPt.x, svgPt.y);
  }, { passive: false });

  document.getElementById('btn-zoom-in').addEventListener('click', () => setZoomAtPoint(zoom * 1.18));
  document.getElementById('btn-zoom-out').addEventListener('click', () => setZoomAtPoint(zoom / 1.18));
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
  });
}

const btnSheetToggle = document.getElementById('btn-sheet-toggle');
if (btnSheetToggle) {
  btnSheetToggle.addEventListener('click', () => {
    inspectorEl.classList.toggle('is-collapsed');
    renderState();
  });
}

window.addEventListener('orientationchange', () => setTimeout(fitToView, 180));

/* Boot */
initDiagram();
setupPanZoom();
fitToView();
renderState();
