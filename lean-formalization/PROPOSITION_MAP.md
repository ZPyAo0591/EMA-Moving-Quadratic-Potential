# Complete One-to-One Proposition Correspondence (Paper vs. Lean 4)

This document provides an **unabbreviated, line-by-line correspondence** between all **31 numbered results** (Appendices A–E) in *Exponential Moving Average: Gradient Descent on Moving Quadratic Potentials* and their exact Lean 4 theorem signatures in this repository.

Every Lean 4 declaration below is extracted verbatim with **no omitted hypotheses or conclusions**, so any reader or reviewer can directly verify statement fidelity against the paper. All proofs are complete with no `sorry` and depend only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Library Separation Note

* **`EMA/`** contains exclusively the formalization of our paper's results.

* **`External/NguyenCung2026/`** contains the standalone verification of the external cited result (Nguyen-Cung & Nguyen, 2026, Corollary 6) used to discharge the `StabilityConcentration P N` hypothesis in Theorem D.6.

## Core Notation and Definitions

| Paper Notation | Mathematical Definition | Lean Declaration | 
| ----- | ----- | ----- | 
| $q_{T,0},\, q_{T,t}$ | $q_{T,0}=eta^T$, $q_{T,t}=(1-eta)eta^{T-t}$ ($1\le t\le T$) | `EMA.weight β T t` | 
| $w_{t+1}$ | $w_0$ given, $w_{t+1}=w_t-lpha_t u_t$ | `EMA.online w₀ α u` | 
| \$	ilde{w}\_{t+1}$\vert{}$	ilde{w}*0=w_0\$,$	ilde{w}*{t+1}=eta	ilde{w}*t+(1-eta)w*{t+1}\$ | `EMA.ema β w` |  | 
| $e_t$ | $e_t = 	ilde{w}_t - w_t$ | `EMA.lag β w t` | 
| $\phi_t(z; H)$\\vert{}\$rac{1}{2}\\langle z - w\_{t+1}, H(z - w\_{t+1}) |  |  | 
| angle\$ | `EMA.phi H w t z` |  | 
| $Q_T(z; H)$ | $\sum_{t=0}^T q_{T,t}\phi_{t-1}(z;H)$ (indexed via `quadPot H (w t) z`) | `EMA.histPot β H w T z` | 
| $c_T$ | $c_T = Q_T(	ilde{w}_T; I) = \min_z Q_T(z; I)$ | `EMA.histMin β w T` | 
| $\Sigma_T$ | $\sum_{t=0}^T q_{T,t}(w_t-	ilde{w}_T)(w_t-	ilde{w}_T)^	op$ | `EMA.histCov` / `EMA.histCovMat` | 
| $E_T$ | $(1-eta)\sum_{t=0}^{T-1}lpha_t^2 eta^{T-t} u_t u_t^	op$ | `EMA.updateEnergy` / `EMA.updateEnergyMat` | 
| $(K_T)_{i,j}$ | $eta^{T-\min(i,j)}(1-eta^{T-\max(i,j)})$ | `EMA.histKernel β T i j` | 
| $\mathcal{L}_P,\ \mathcal{L}_S,\ p_T$ | Population risk, empirical risk, objective lag $\sum_{t=0}^T q_{T,t}\mathcal{L}(w_t)-\mathcal{L}(w_T)$ | `EMA.popRisk`, `EMA.empRisk`, `EMA.objLag` | 
| \$h_k,\\ |  |  | 
| ho_T(r)\$ | Response kernel $h_k$ and finite-horizon remainder $ho_T(r)$ | `EMA.responseKernel`, `EMA.rhoT` | 
| $\chi_T(eta, r),\ \chi_T^*(eta, r)$ | Temporal correlation kernel and stationary history factor | `EMA.chiT`, `EMA.chiStar` | 
| $p_\delta,\ c_\eta$ | $p_\delta=\log(e^2/\delta)$, $c_\eta=\sqrt{1-1/N}+\sqrt{\log(1/\eta)}$ | `EMA.pDelta`, `EMA.cEta` | 

## Appendix A

### 1. Lemma A.3 (EMA expansion)

**Paper Statement**

For $T \ge 0$ and $\beta \in (0,1)$, let $q_{T,0} = \beta^T$ and $q_{T,t} = (1-\beta)\beta^{T-t}$ for $1 \le t \le T$. Then:

1. $q_{T,t} > 0$ for all $0 \le t \le T$ and $\sum_{t=0}^T q_{T,t} = 1$;

2. $\tilde{w}_T = \sum_{t=0}^T q_{T,t} w_t = w_0 - \sum_{t=0}^{T-1}\alpha_t(1-\beta^{T-t}) u_t$.

**Lean 4 Declarations (Verbatim)**

* **`EMA.ema_expansion`** — [EMA/Tracking/Expansion.lean#L56](https://www.google.com/search?q=EMA/Tracking/Expansion.lean%23L56)

```
theorem ema_expansion {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (w₀ : E) (α : ℕ → ℝ)
    (u : ℕ → E) (T : ℕ) :
    (∀ t ≤ T, 0 < weight β T t) ∧
    ∑ t ∈ range (T + 1), weight β T t = 1 ∧
    ema β (online w₀ α u) T = ∑ t ∈ range (T + 1), weight β T t • online w₀ α u t ∧
    ∑ t ∈ range (T + 1), weight β T t • online w₀ α u t
      = w₀ - ∑ t ∈ range T, (α t * (1 - β ^ (T - t))) • u t

```

**Correspondence Note:** Stated in a general real normed space `E` (strictly generalizing $\mathbb{R}^d$). `range (T + 1)` indexes $0 \le t \le T$ and `range T` indexes $0 \le t \le T - 1$.

### 2. Property A.4 (Variational characterization of EMA)

**Paper Statement**

EMA is gradient descent on $\phi_t(z) = \frac{1}{2}\Vert{}z - w_{t+1}\Vert{}^2$ with step size $1-\beta$, admits the update expansion, and is the unique proximal minimizer:

$$
\tilde{w}_{t+1} - \tilde{w}_t = -(1-\beta)\nabla\phi_t(\tilde{w}_t) = -(1-\beta)\sum_{s=0}^t \alpha_s \beta^{t-s} u_s,
$$

$$
\{\tilde{w}_{t+1}\} = \arg\min_{z}\left\{\phi_t(z) + \frac{\beta}{2(1-\beta)}\Vert{}z - \tilde{w}_t\Vert{}^2\right\}.
$$

**Lean 4 Declarations (Verbatim)**

* **`EMA.moving_quadratic_potential`** — [EMA/Tracking/Variational.lean#L150](https://www.google.com/search?q=EMA/Tracking/Variational.lean%23L150)

```
theorem moving_quadratic_potential [CompleteSpace E] {β : ℝ} (_hβ0 : 0 < β) (hβ1 : β < 1)
    (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (t : ℕ) :
    ema β (online w₀ α u) (t + 1) - ema β (online w₀ α u) t
        = -(1 - β) • gradient (phi Id (online w₀ α u) t) (ema β (online w₀ α u) t) ∧
    -(1 - β) • gradient (phi Id (online w₀ α u) t) (ema β (online w₀ α u) t)
        = -(1 - β) • ∑ s ∈ range (t + 1), (α s * β ^ (t - s)) • u s ∧
    {z : E | ∀ y : E,
        phi Id (online w₀ α u) t z + β / (2 * (1 - β)) * ‖z - ema β (online w₀ α u) t‖ ^ 2
          ≤ phi Id (online w₀ α u) t y
            + β / (2 * (1 - β)) * ‖y - ema β (online w₀ α u) t‖ ^ 2}
      = {ema β (online w₀ α u) (t + 1)}

```

**Correspondence Note:** `[CompleteSpace E]` ensures the Riesz gradient exists in an arbitrary real Hilbert space (automatic for $\mathbb{R}^d$). Equality of the minimizer set to the singleton `{ema β ... (t + 1)}` encodes existence and uniqueness.

### 3. Property A.5 (Characterization of optimizer updates)

**Paper Statement**

Under Assumption A.2(4) ($\Vert{}g_t\Vert{}_2 \le G$), $\beta_1, \beta_2 \in [0,1)$, $\varepsilon > 0$, and parameter shape $p \times q$ ($d = pq$):

* **SGD**: $\Vert{}g_t\Vert{}_2 \le G$, $\kappa_t = 1$;

* **Momentum**: $\Vert{}m_t\Vert{}_2 \le G(1-\beta_1^{t+1})$, $\kappa_t = 1-\beta_1$;

* **Adam**: $\Vert{}u_t\Vert{}_\infty \le C_{\text{Adam},\infty}(t)$, $\Vert{}u_t\Vert{}_2 \le C_{\text{Adam},2}(t)$, and $\kappa_t = \kappa_{\text{Adam}}(t)$ (with $0/0=0$ and $a^2/0=+\infty$);

* **signSGD**: $\Vert{}\operatorname{sign}(g_t)\Vert{}_2 \le \sqrt{pq}$, $\kappa_t = +\infty$;

* **Muon**: $\Vert{}\operatorname{pol}(M_t)\Vert{}_F \le \sqrt{\min(p,q)}$ where $\operatorname{pol}(P D R^\top) = P R^\top$ for any compact SVD, $\kappa_t = +\infty$;

* Uniform envelope Eq. (A.23), $t$-independent bound $\max\{G, \sqrt{pq}, G/\varepsilon\}$, and measurability of the SGD/Momentum/Adam maps.

**Lean 4 Declarations (Verbatim)**

* **`EMA.optimizer_updates`** (all 5 optimizer rows) — [EMA/Foundations/OptimizerUpdates.lean#L63](https://www.google.com/search?q=EMA/Foundations/OptimizerUpdates.lean%23L63)

```
theorem optimizer_updates {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {β₁ β₂ ε G : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (hε : 0 < ε) (hG : 0 < G)
    (g : ℕ → Fin p × Fin q → ℝ) (hg : ∀ t, l2norm (g t) ≤ G) (t : ℕ) :
    -- Adam ∞-norm bound
    (∀ j, |adamUpdate β₁ β₂ ε g t j| ≤ adamConst β₁ β₂ G ε t) ∧
    -- SGD
    (l2norm (g t) ≤ G ∧
      ∀ g' : ℕ → Fin p × Fin q → ℝ, l2norm (g t - g' t) ≤ 1 * l2norm (g t - g' t)) ∧
    -- Momentum
    (l2norm (momentum β₁ g t) ≤ G * (1 - β₁ ^ (t + 1)) ∧
      ∀ g' : ℕ → Fin p × Fin q → ℝ, (∀ s < t, g s = g' s) →
        l2norm (momentum β₁ g t - momentum β₁ g' t) ≤ (1 - β₁) * l2norm (g t - g' t)) ∧
    -- Adam
    (l2norm (adamUpdate β₁ β₂ ε g t) ≤ adamNormConst β₁ β₂ G ε (p * q) t ∧
      ∀ g' : ℕ → Fin p × Fin q → ℝ, (∀ s < t, g s = g' s) → l2norm (g' t) ≤ G →
        l2norm (adamUpdate β₁ β₂ ε g t - adamUpdate β₁ β₂ ε g' t)
          ≤ adamKappa β₁ β₂ G ε t * l2norm (g t - g' t)) ∧
    -- signSGD
    (l2norm (signUpdate (g t)) ≤ √((p * q : ℕ) : ℝ) ∧
      ∀ κ : ℝ, ∃ x y : Fin p × Fin q → ℝ, l2norm x ≤ G ∧ l2norm y ≤ G ∧
        κ * l2norm (x - y) < l2norm (signUpdate x - signUpdate y)) ∧
    -- Muon
    (l2norm (muonUpdate β₁ g t) ≤ √(min p q : ℝ) ∧
      ∀ κ : ℝ, ∃ x y : ℕ → Fin p × Fin q → ℝ, (∀ s < t, x s = y s) ∧
        (∀ s, l2norm (x s) ≤ G) ∧ (∀ s, l2norm (y s) ≤ G) ∧
        κ * l2norm (x t - y t) < l2norm (muonUpdate β₁ x t - muonUpdate β₁ y t))

```

* **`EMA.optimizer_uniform_bound`** (Eq. A.23 and t-independent envelope) — [EMA/Foundations/OptimizerUpdates.lean#L209](https://www.google.com/search?q=EMA/Foundations/OptimizerUpdates.lean%23L209)

```
theorem optimizer_uniform_bound {p q : ℕ} (hq : 0 < q) {β₁ β₂ ε G : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (hε : 0 < ε) (hG : 0 < G)
    (g : ℕ → Fin p × Fin q → ℝ) (hg : ∀ t, l2norm (g t) ≤ G) (t : ℕ) :
    -- SGD
    (l2norm (g t) ≤ G ∧ G ≤ optimizerEnvelope β₁ β₂ G ε (p * q) t) ∧
    -- Momentum
    (l2norm (momentum β₁ g t) ≤ G * (1 - β₁ ^ (t + 1)) ∧
      G * (1 - β₁ ^ (t + 1)) ≤ optimizerEnvelope β₁ β₂ G ε (p * q) t) ∧
    -- Adam
    (l2norm (adamUpdate β₁ β₂ ε g t) ≤ adamNormConst β₁ β₂ G ε (p * q) t ∧
      adamNormConst β₁ β₂ G ε (p * q) t ≤ optimizerEnvelope β₁ β₂ G ε (p * q) t) ∧
    -- signSGD
    (l2norm (signUpdate (g t)) ≤ √((p * q : ℕ) : ℝ) ∧
      √((p * q : ℕ) : ℝ) ≤ optimizerEnvelope β₁ β₂ G ε (p * q) t) ∧
    -- Muon
    (l2norm (muonUpdate β₁ g t) ≤ √(min p q : ℝ) ∧
      √(min p q : ℝ) ≤ optimizerEnvelope β₁ β₂ G ε (p * q) t) ∧
    -- uniform-in-`t` bound of the closing remark
    (G ≤ max (max G √((p * q : ℕ) : ℝ)) (G / ε) ∧
      G * (1 - β₁ ^ (t + 1)) ≤ max (max G √((p * q : ℕ) : ℝ)) (G / ε) ∧
      adamNormConst β₁ β₂ G ε (p * q) t ≤ max (max G √((p * q : ℕ) : ℝ)) (G / ε) ∧
      √((p * q : ℕ) : ℝ) ≤ max (max G √((p * q : ℕ) : ℝ)) (G / ε) ∧
      √(min p q : ℝ) ≤ max (max G √((p * q : ℕ) : ℝ)) (G / ε))

```

* **`EMA.optimizer_maps_measurable`** (measurability in Assumption A.2(7)) — [EMA/Foundations/OptimizerUpdates.lean#L177](https://www.google.com/search?q=EMA/Foundations/OptimizerUpdates.lean%23L177)

```
theorem optimizer_maps_measurable (β₁ β₂ : ℝ) {ε : ℝ} (hε : 0 < ε) (t : ℕ) :
    Measurable (fun g : ℕ → ι → ℝ => g t) ∧
    Measurable (fun g : ℕ → ι → ℝ => momentum β₁ g t) ∧
    Measurable (fun g : ℕ → ι → ℝ => adamUpdate β₁ β₂ ε g t)

```

* **`EMA.pol_of_svd`** (equivalence of spectral polar factor with compact SVD) — [EMA/Foundations/Polar.lean#L150](https://www.google.com/search?q=EMA/Foundations/Polar.lean%23L150)

```
theorem pol_of_svd {r : ℕ} (P : Matrix (Fin p) (Fin r) ℝ) (R : Matrix (Fin q) (Fin r) ℝ)
    (σ : Fin r → ℝ) (hP : Pᵀ * P = 1) (hR : Rᵀ * R = 1) (hσ : ∀ i, 0 < σ i) :
    pol (P * diagonal σ * Rᵀ) = P * Rᵀ

```

**Correspondence Note:** $\kappa_t = +\infty$ for signSGD and Muon is formalized as: for every finite $\kappa \in \mathbb{R}$, there exist admissible gradients (sharing identical history for Muon) violating $\kappa$-Lipschitzness. `pol` is defined spectrally and proved equal to $P R^\top$ for any compact SVD via `pol_of_svd`.

## Appendix B

### 4. Lemma B.1 (Deterministic tracking bounds)

**Paper Statement**

Under Assumption A.2(6) ($\Vert{}u_t\Vert{} \le G$, $\alpha_t > 0$), for $T \ge 1$:

1. $\Vert{}\tilde{w}_T - w_T\Vert{} \le G\sum_{t=0}^{T-1}\alpha_t\beta^{T-t}$, which is sharp without a domain diameter constraint;

2. If all iterates stay in a set $W$ of diameter at most $D$ (Eq. B.1):
   

   $$
   \Vert{}\tilde{w}_T - w_T\Vert{} \le \sum_{t=0}^{T-1} q_{T,t}\min\Big\{D,\, G\sum_{s=t}^{T-1}\alpha_s\Big\} \le \min\Big\{\beta D,\, G\sum_{t=0}^{T-1}\alpha_t\beta^{T-t}\Big\}.
   $$

**Lean 4 Declarations (Verbatim)**

* **`EMA.worst_case`** — [EMA/Tracking/WorstCase.lean#L126](https://www.google.com/search?q=EMA/Tracking/WorstCase.lean%23L126)

```
theorem worst_case [Nontrivial E] {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {G : ℝ} (w₀ : E)
    {α : ℕ → ℝ} (hα : ∀ t, 0 < α t) (u : ℕ → E) (hu : ∀ t, ‖u t‖ ≤ G) {T : ℕ} (hT : 1 ≤ T) :
    ‖lag β (online w₀ α u) T‖ ≤ G * ∑ t ∈ range T, α t * β ^ (T - t) ∧
    (∃ u' : ℕ → E, (∀ t, ‖u' t‖ ≤ G) ∧
      ‖lag β (online w₀ α u') T‖ = G * ∑ t ∈ range T, α t * β ^ (T - t)) ∧
    ∀ (W : Set E) (D : ℝ), (∀ x ∈ W, ∀ y ∈ W, ‖x - y‖ ≤ D) →
      (∀ t, online w₀ α u t ∈ W) →
      ‖lag β (online w₀ α u) T‖
          ≤ ∑ t ∈ range T, weight β T t * min D (G * ∑ s ∈ Ico t T, α s) ∧
      ∑ t ∈ range T, weight β T t * min D (G * ∑ s ∈ Ico t T, α s)
          ≤ min (β * D) (G * ∑ t ∈ range T, α t * β ^ (T - t))

```

**Correspondence Note:** `[Nontrivial E]` ensures a unit vector exists for the sharpness witness (automatic for $\mathbb{R}^d$, $d \ge 1$). `Ico t T` is $\{s \mid t \le s < T\}$.

### 5. Proposition B.2 (Evolution and accumulation of the moving potential)

**Paper Statement**

With $c_T = Q_T(\tilde{w}_T; I)$:

1. $c_T = \min_z Q_T(z; I)$ and $c_T = (1-\beta)\sum_{t=0}^{T-1}\beta^{T-t}\phi_t(\tilde{w}_t; I)$;

2. For every symmetric $H$ and $0 \le T_0 \le T$ (Eq. B.9):
   

   $$
   Q_T(\tilde{w}_T; H) = \beta^{T-T_0}\Big(Q_{T_0}(\tilde{w}_{T_0}; H) + (1-\beta^{T-T_0})\phi_{T_0-1}(\tilde{w}_{T_0}; H)\Big) + \sum_{t=T_0}^{T-1}\beta^{T-t}(1-\beta^{T-t})\big(\phi_t(\tilde{w}_t; H) - \phi_{t-1}(\tilde{w}_t; H)\big).
   $$

**Lean 4 Declarations (Verbatim)**

* **`EMA.potential_evolution`** — [EMA/Tracking/PotentialEvolution.lean#L112](https://www.google.com/search?q=EMA/Tracking/PotentialEvolution.lean%23L112)

```
theorem potential_evolution (β : ℝ) (w : ℕ → E) (T : ℕ) :
    IsLeast (Set.range (histPot β Id w T)) (histMin β w T) ∧
    histMin β w T = (1 - β) * ∑ t ∈ range T, β ^ (T - t) * phi Id w t (ema β w t) ∧
    ∀ H : E →L[ℝ] E, (H : E →ₗ[ℝ] E).IsSymmetric → ∀ T₀ : ℕ, T₀ ≤ T →
      histPot β H w T (ema β w T)
        = β ^ (T - T₀) * (histPot β H w T₀ (ema β w T₀)
            + (1 - β ^ (T - T₀)) * quadPot H (w T₀) (ema β w T₀))
          + ∑ t ∈ Ico T₀ T, β ^ (T - t) * (1 - β ^ (T - t))
              * (phi H w t (ema β w t) - quadPot H (w t) (ema β w t))

```

**Correspondence Note:** `quadPot H (w T₀) (ema β w T₀)` represents $\phi_{T_0-1}(\tilde{w}_{T_0}; H)$ without negative indices. Holds algebraically for any $\beta \in \mathbb{R}$.

### 6. Lemma B.3 (Conditional update fluctuations)

**Paper Statement**

For square-integrable adapted updates $u_t = A_t(s_t, g_t)$ with $\Vert{}u_t\Vert{} \le G$ a.s., conditional gradient variance $\mathbb{E}[\Vert{}g_t - \mathbb{E}[g_t\mid\mathcal{F}_t]\Vert{}^2 \mid \mathcal{F}_t] \le \sigma_t^2$ a.s., and $\kappa_t$-Lipschitz sensitivity on the support of the conditional law of $g_t \mid \mathcal{F}_t$:

$$
\mathbb{E}\Big\Vert{}\sum_{t=0}^{T-1}\alpha_t\beta^{T-t}(u_t - \mathbb{E}[u_t\mid\mathcal{F}_t])\Big\Vert{}^2 \le \sum_{t=0}^{T-1}\alpha_t^2\beta^{2(T-t)}\min\{G^2,\, \kappa_t^2\sigma_t^2\}.
$$

**Lean 4 Declarations (Verbatim)**

* **`EMA.tracking_fluctuations`** — [EMA/Tracking/Fluctuations.lean#L167](https://www.google.com/search?q=EMA/Tracking/Fluctuations.lean%23L167)

```
theorem tracking_fluctuations [IsProbabilityMeasure μ]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ℱ : MeasureTheory.Filtration ℕ m₀) (α : ℕ → ℝ) (β : ℝ) {u g : ℕ → Ω → E}
    (hadapt : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t)) (hu : ∀ t, MemLp (u t) 2 μ) {G : ℝ}
    (hG : ∀ t, ∀ᵐ ω ∂μ, ‖u t ω‖ ≤ G) (hg : ∀ t, Measurable (g t)) (hgL : ∀ t, MemLp (g t) 2 μ)
    (σ : ℕ → ℝ) (hvar : ∀ t, μ[fun ω => ‖g t ω - μ[g t | ℱ t] ω‖ ^ 2 | ℱ t] ≤ᵐ[μ] fun _ => σ t ^ 2)
    {S : ℕ → Type*} [∀ t, MeasurableSpace (S t)]
    (s : ∀ t, Ω → S t) (hs : ∀ t, Measurable[ℱ t] (s t)) (A : ∀ t, S t × E → E)
    (hA : ∀ t, Measurable (A t)) (hupd : ∀ t ω, u t ω = A t (s t ω, g t ω)) (κ : ℕ → ℝ)
    (hκ : ∀ t, 0 ≤ κ t)
    (hsens : ∀ t, ∀ᵐ ω ∂μ, ∀ x ∈ (condLaw (ℱ t) (g t) μ ω).support,
      ∀ y ∈ (condLaw (ℱ t) (g t) μ ω).support,
        ‖A t (s t ω, x) - A t (s t ω, y)‖ ≤ κ t * ‖x - y‖) (T : ℕ) :
    ∫ ω, ‖fluctSum ℱ μ α β u T ω‖ ^ 2 ∂μ
      ≤ ∑ t ∈ range T, α t ^ 2 * β ^ (2 * (T - t)) * min (G ^ 2) (κ t ^ 2 * σ t ^ 2)

```

**Correspondence Note:** Holds on an arbitrary probability space $(\Omega, \mu)$ using the topological support of the regular conditional law `(condLaw (ℱ t) (g t) μ ω).support`.

## Appendix C

### 7. Theorem C.1 (Sharp finite-time directional dispersion)

**Paper Statement**

For $T \ge 1$ and $\beta \in (0,1)$:

1. There exist unique roots $\theta_T \in (\frac{\pi}{2T+1}, \frac{\pi}{T+1})$ of $\sin((T+1)\theta) - \sqrt{\beta}\sin(T\theta) = 0$ and $\theta'_T \in (\frac{\pi}{T+1}, \frac{2\pi}{2T+1})$ of $\sin((T+1)\theta') + \sqrt{\beta}\sin(T\theta') = 0$;

2. In the Loewner order (Eqs. C.1–C.2):
   

   $$
   \frac{1}{1+\beta+2\sqrt{\beta}\cos\theta'_T} E_T \preceq \Sigma_T \preceq \frac{1}{1+\beta-2\sqrt{\beta}\cos\theta_T} E_T, \qquad \frac{1}{(1+\sqrt{\beta})^2} E_T \preceq \Sigma_T \preceq \frac{1}{(1-\sqrt{\beta})^2} E_T,
   $$

   
   and all four constants are optimal even for constant step size $\alpha > 0$ and bounded updates $\Vert{}u_t\Vert{} \le G$.

**Lean 4 Declarations (Verbatim)**

* **`EMA.geometry_energy`** (general real Hilbert space operator form) — [EMA/Geometry/GeometryEnergy.lean#L342](https://www.google.com/search?q=EMA/Geometry/GeometryEnergy.lean%23L342)

```
theorem geometry_energy [Nontrivial E] {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {T : ℕ}
    (hT : 1 ≤ T) :
    (∃! θ, θ ∈ Set.Ioo (π / (2 * T + 1)) (π / (T + 1)) ∧
      sin ((T + 1) * θ) - √β * sin (T * θ) = 0) ∧
    (∃! θ, θ ∈ Set.Ioo (π / (T + 1)) (2 * π / (2 * T + 1)) ∧
      sin ((T + 1) * θ) + √β * sin (T * θ) = 0) ∧
    (∀ θ θ' : ℝ, θ ∈ Set.Ioo (π / (2 * T + 1)) (π / (T + 1)) →
      sin ((T + 1) * θ) - √β * sin (T * θ) = 0 →
      θ' ∈ Set.Ioo (π / (T + 1)) (2 * π / (2 * T + 1)) →
      sin ((T + 1) * θ') + √β * sin (T * θ') = 0 →
      (∀ (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E),
        (1 + β + 2 * √β * cos θ')⁻¹ • updateEnergy β α u T ≤ histCov β (online w₀ α u) T ∧
        histCov β (online w₀ α u) T ≤ (1 + β - 2 * √β * cos θ)⁻¹ • updateEnergy β α u T) ∧
      (∀ (w₀ : E) (α G : ℝ), 0 < α → 0 < G →
        (∃ u : ℕ → E, (∀ t, ‖u t‖ ≤ G) ∧ ∀ C : ℝ,
          histCov β (online w₀ (fun _ => α) u) T ≤ C • updateEnergy β (fun _ => α) u T →
            (1 + β - 2 * √β * cos θ)⁻¹ ≤ C) ∧
        (∃ u : ℕ → E, (∀ t, ‖u t‖ ≤ G) ∧ ∀ C : ℝ,
          C • updateEnergy β (fun _ => α) u T ≤ histCov β (online w₀ (fun _ => α) u) T →
            C ≤ (1 + β + 2 * √β * cos θ')⁻¹))) ∧
    (∀ (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E),
      ((1 + √β) ^ 2)⁻¹ • updateEnergy β α u T ≤ histCov β (online w₀ α u) T ∧
      histCov β (online w₀ α u) T ≤ ((1 - √β) ^ 2)⁻¹ • updateEnergy β α u T) ∧
    (∀ (w₀ : E) (α G : ℝ), 0 < α → 0 < G →
      (∀ C : ℝ, (∀ T', 1 ≤ T' → ∀ u : ℕ → E, (∀ t, ‖u t‖ ≤ G) →
          histCov β (online w₀ (fun _ => α) u) T' ≤ C • updateEnergy β (fun _ => α) u T') →
        ((1 - √β) ^ 2)⁻¹ ≤ C) ∧
      (∀ C : ℝ, (∀ T', 1 ≤ T' → ∀ u : ℕ → E, (∀ t, ‖u t‖ ≤ G) →
          C • updateEnergy β (fun _ => α) u T' ≤ histCov β (online w₀ (fun _ => α) u) T') →
        C ≤ ((1 + √β) ^ 2)⁻¹))

```

* **`EMA.geometry_energy_matrix`** (literal ℝ^{d×d} Matrix.PosSemidef form) — [EMA/Geometry/MatrixForm.lean#L106](https://www.google.com/search?q=EMA/Geometry/MatrixForm.lean%23L106)

```
theorem geometry_energy_matrix (hd : 1 ≤ d) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {T : ℕ}
    (hT : 1 ≤ T) :
    (∃! θ, θ ∈ Set.Ioo (π / (2 * T + 1)) (π / (T + 1)) ∧
      sin ((T + 1) * θ) - √β * sin (T * θ) = 0) ∧
    (∃! θ, θ ∈ Set.Ioo (π / (T + 1)) (2 * π / (2 * T + 1)) ∧
      sin ((T + 1) * θ) + √β * sin (T * θ) = 0) ∧
    (∀ θ θ' : ℝ, θ ∈ Set.Ioo (π / (2 * T + 1)) (π / (T + 1)) →
      sin ((T + 1) * θ) - √β * sin (T * θ) = 0 →
      θ' ∈ Set.Ioo (π / (T + 1)) (2 * π / (2 * T + 1)) →
      sin ((T + 1) * θ') + √β * sin (T * θ') = 0 →
      (∀ (w₀ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin d)),
        (histCovMat β (online w₀ α u) T
            - (1 + β + 2 * √β * cos θ')⁻¹ • updateEnergyMat β α u T).PosSemidef ∧
        ((1 + β - 2 * √β * cos θ)⁻¹ • updateEnergyMat β α u T
            - histCovMat β (online w₀ α u) T).PosSemidef) ∧
      (∀ (w₀ : EuclideanSpace ℝ (Fin d)) (α G : ℝ), 0 < α → 0 < G →
        (∃ u : ℕ → EuclideanSpace ℝ (Fin d), (∀ t, ‖u t‖ ≤ G) ∧ ∀ C : ℝ,
          (C • updateEnergyMat β (fun _ => α) u T
              - histCovMat β (online w₀ (fun _ => α) u) T).PosSemidef →
            (1 + β - 2 * √β * cos θ)⁻¹ ≤ C) ∧
        (∃ u : ℕ → EuclideanSpace ℝ (Fin d), (∀ t, ‖u t‖ ≤ G) ∧ ∀ C : ℝ,
          (histCovMat β (online w₀ (fun _ => α) u) T
              - C • updateEnergyMat β (fun _ => α) u T).PosSemidef →
            C ≤ (1 + β + 2 * √β * cos θ')⁻¹))) ∧
    (∀ (w₀ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin d)),
      (histCovMat β (online w₀ α u) T - ((1 + √β) ^ 2)⁻¹ • updateEnergyMat β α u T).PosSemidef ∧
      (((1 - √β) ^ 2)⁻¹ • updateEnergyMat β α u T - histCovMat β (online w₀ α u) T).PosSemidef) ∧
    (∀ (w₀ : EuclideanSpace ℝ (Fin d)) (α G : ℝ), 0 < α → 0 < G →
      (∀ C : ℝ, (∀ T', 1 ≤ T' → ∀ u : ℕ → EuclideanSpace ℝ (Fin d), (∀ t, ‖u t‖ ≤ G) →
          (C • updateEnergyMat β (fun _ => α) u T'
            - histCovMat β (online w₀ (fun _ => α) u) T').PosSemidef) →
        ((1 - √β) ^ 2)⁻¹ ≤ C) ∧
      (∀ C : ℝ, (∀ T', 1 ≤ T' → ∀ u : ℕ → EuclideanSpace ℝ (Fin d), (∀ t, ‖u t‖ ≤ G) →
          (histCovMat β (online w₀ (fun _ => α) u) T'
            - C • updateEnergyMat β (fun _ => α) u T').PosSemidef) →
        C ≤ ((1 + √β) ^ 2)⁻¹))

```

**Correspondence Note:** Both the coordinate-free operator form and the literal $\mathbb{R}^{d\times d}$ `Matrix.PosSemidef` form are provided.

### 8. Theorem C.2 (Finite-time historical potential)

**Paper Statement**

Under Assumptions A.2(1)–(7), with $\bar{u}_t = \mathbb{E}[u_t\mid\mathcal{F}_t]$:

1. Three-term upper bound Eq. (C.15) combining diameter, spectral, and mean–noise kernel bounds on $\mathbb{E}[c_T]$;

2. Lower bound $\frac{1-\beta}{2}\sum_{t<T}\alpha_t^2\beta^{T-t}\varsigma_t^2 \le \mathbb{E}[c_T]$ and second-moment bound $\mathbb{E}[c_T^2] \le \frac{\beta D^2(1-\beta^{2T})}{2(1+\beta)}\mathbb{E}[c_T]$ (Eq. C.16);

3. Constant-step minibatch specialization Eq. (C.17) with batch size $b_0 \ge 1$, $\kappa_t \le \kappa$, and $\Vert{}\bar{u}_t\Vert{}_{L^2} \le U$.

**Lean 4 Declarations (Verbatim)**

* **`EMA.explicit_history`** (Eqs. C.15–C.16) — [EMA/Geometry/StochasticHistory.lean#L457](https://www.google.com/search?q=EMA/Geometry/StochasticHistory.lean%23L457)

```
theorem explicit_history [IsProbabilityMeasure μ] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ℱ : Filtration ℕ m₀) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {α : ℕ → ℝ}
    (hα : ∀ t, 0 < α t) (w₀ : Ω → E) {u g : ℕ → Ω → E}
    (hadapt : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t))
    (W : Set E) {D : ℝ} (hW : ∀ x ∈ W, ∀ y ∈ W, ‖x - y‖ ≤ D)
    (hiter : ∀ᵐ ω ∂μ, ∀ t, online (w₀ ω) α (fun s => u s ω) t ∈ W)
    {G : ℝ} (hG : ∀ t, ∀ᵐ ω ∂μ, ‖u t ω‖ ≤ G)
    (hg : ∀ t, Measurable (g t)) (hgL : ∀ t, MemLp (g t) 2 μ) (σ : ℕ → ℝ)
    (hvar : ∀ t, μ[fun ω => ‖g t ω - μ[g t | ℱ t] ω‖ ^ 2 | ℱ t] ≤ᵐ[μ] fun _ => σ t ^ 2)
    {S : ℕ → Type*} [∀ t, MeasurableSpace (S t)]
    (s : ∀ t, Ω → S t) (hs : ∀ t, Measurable[ℱ t] (s t)) (A : ∀ t, S t × E → E)
    (hA : ∀ t, Measurable (A t)) (hupd : ∀ t ω, u t ω = A t (s t ω, g t ω)) (κ : ℕ → ℝ)
    (hκ : ∀ t, 0 ≤ κ t)
    (hsens : ∀ t, ∀ᵐ ω ∂μ, ∀ x ∈ (condLaw (ℱ t) (g t) μ ω).support,
      ∀ y ∈ (condLaw (ℱ t) (g t) μ ω).support,
        ‖A t (s t ω, x) - A t (s t ω, y)‖ ≤ κ t * ‖x - y‖) :
    -- (1a) `eq:explicit_history_constants`, every `T ≥ 1`, `θ = θ_T`
    (∀ T : ℕ, 1 ≤ T → ∀ θ : ℝ, θ ∈ Set.Ioo (π / (2 * T + 1)) (π / (T + 1)) →
      sin ((T + 1) * θ) - √β * sin (T * θ) = 0 →
      ∫ ω, histMin β (online (w₀ ω) α fun t => u t ω) T ∂μ
        ≤ 1 / 2 * min (min (β * D ^ 2 * (1 - β ^ (2 * T)) / (1 + β))
            ((1 - β) * G ^ 2 / (1 + β - 2 * √β * cos θ) * ∑ t ∈ range T, α t ^ 2 * β ^ (T - t)))
          ((√(∑ i ∈ range T, ∑ j ∈ range T, α i * α j * histKernel β T i j
              * √(∫ ω, ‖μ[u i | ℱ i] ω‖ ^ 2 ∂μ) * √(∫ ω, ‖μ[u j | ℱ j] ω‖ ^ 2 ∂μ))
            + √(∑ t ∈ range T, α t ^ 2 * histKernel β T t t
              * min (G ^ 2 - ∫ ω, ‖μ[u t | ℱ t] ω‖ ^ 2 ∂μ) (κ t ^ 2 * σ t ^ 2))) ^ 2)) ∧
    -- (1b) the diameter and mean–noise terms for every `T` (no root needed)
    (∀ T : ℕ, ∫ ω, histMin β (online (w₀ ω) α fun t => u t ω) T ∂μ
        ≤ 1 / 2 * min (β * D ^ 2 * (1 - β ^ (2 * T)) / (1 + β))
          ((√(∑ i ∈ range T, ∑ j ∈ range T, α i * α j * histKernel β T i j
              * √(∫ ω, ‖μ[u i | ℱ i] ω‖ ^ 2 ∂μ) * √(∫ ω, ‖μ[u j | ℱ j] ω‖ ^ 2 ∂μ))
            + √(∑ t ∈ range T, α t ^ 2 * histKernel β T t t
              * min (G ^ 2 - ∫ ω, ‖μ[u t | ℱ t] ω‖ ^ 2 ∂μ) (κ t ^ 2 * σ t ^ 2))) ^ 2)) ∧
    -- (2) lower bound of `eq:explicit_history`
    (∀ ς : ℕ → ℝ,
      (∀ t, ς t ^ 2 ≤ ∫ ω, μ[fun ω => ‖u t ω - μ[u t | ℱ t] ω‖ ^ 2 | ℱ t] ω ∂μ) →
      ∀ T : ℕ, (1 - β) / 2 * ∑ t ∈ range T, α t ^ 2 * β ^ (T - t) * ς t ^ 2
        ≤ ∫ ω, histMin β (online (w₀ ω) α fun t => u t ω) T ∂μ) ∧
    -- (3) second moment of `eq:explicit_history`
    (∀ T : ℕ, ∫ ω, histMin β (online (w₀ ω) α fun t => u t ω) T ^ 2 ∂μ
        ≤ β * D ^ 2 * (1 - β ^ (2 * T)) / (2 * (1 + β))
          * ∫ ω, histMin β (online (w₀ ω) α fun t => u t ω) T ∂μ) ∧
    -- (4) "substituting `eq:explicit_history_constants` into the second inequality"
    (∀ T : ℕ, 1 ≤ T → ∀ θ : ℝ, θ ∈ Set.Ioo (π / (2 * T + 1)) (π / (T + 1)) →
      sin ((T + 1) * θ) - √β * sin (T * θ) = 0 →
      ∫ ω, histMin β (online (w₀ ω) α fun t => u t ω) T ^ 2 ∂μ
        ≤ β * D ^ 2 * (1 - β ^ (2 * T)) / (2 * (1 + β))
          * (1 / 2 * min (min (β * D ^ 2 * (1 - β ^ (2 * T)) / (1 + β))
            ((1 - β) * G ^ 2 / (1 + β - 2 * √β * cos θ) * ∑ t ∈ range T, α t ^ 2 * β ^ (T - t)))
          ((√(∑ i ∈ range T, ∑ j ∈ range T, α i * α j * histKernel β T i j
              * √(∫ ω, ‖μ[u i | ℱ i] ω‖ ^ 2 ∂μ) * √(∫ ω, ‖μ[u j | ℱ j] ω‖ ^ 2 ∂μ))
            + √(∑ t ∈ range T, α t ^ 2 * histKernel β T t t
              * min (G ^ 2 - ∫ ω, ‖μ[u t | ℱ t] ω‖ ^ 2 ∂μ) (κ t ^ 2 * σ t ^ 2))) ^ 2)))

```

* **`EMA.history_constant`** (Eq. C.17 constant-step minibatch specialization) — [EMA/Geometry/StochasticHistory.lean#L657](https://www.google.com/search?q=EMA/Geometry/StochasticHistory.lean%23L657)

```
theorem history_constant [IsProbabilityMeasure μ] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ℱ : Filtration ℕ m₀) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {α : ℝ} (hα : 0 < α)
    (w₀ : Ω → E) {u g : ℕ → Ω → E}
    (hadapt : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t))
    {G : ℝ} (hG : ∀ t, ∀ᵐ ω ∂μ, ‖u t ω‖ ≤ G)
    {b₀ : ℕ} (hb₀ : 1 ≤ b₀) (gs : ℕ → Fin b₀ → Ω → E) (hgs : ∀ t i, Measurable (gs t i))
    (hgsL : ∀ t i, MemLp (gs t i) 2 μ)
    (hind : ∀ t i j, i ≠ j → ∀ᵐ ω ∂μ, condLaw (ℱ t) (fun ω => (gs t i ω, gs t j ω)) μ ω
      = (condLaw (ℱ t) (gs t i) μ ω).prod (condLaw (ℱ t) (gs t j) μ ω))
    (grad : ℕ → Ω → E) (hgrad : ∀ t, StronglyMeasurable[ℱ t] (grad t))
    (hmean : ∀ t i, μ[gs t i | ℱ t] =ᵐ[μ] grad t) (hg_eq : ∀ t, g t = minibatch (gs t))
    (σ : ℝ) (hsv : ∀ t i, μ[fun ω => ‖gs t i ω - grad t ω‖ ^ 2 | ℱ t] ≤ᵐ[μ] fun _ => σ ^ 2)
    {S : ℕ → Type*} [∀ t, MeasurableSpace (S t)]
    (s : ∀ t, Ω → S t) (hs : ∀ t, Measurable[ℱ t] (s t)) (A : ∀ t, S t × E → E)
    (hA : ∀ t, Measurable (A t)) (hupd : ∀ t ω, u t ω = A t (s t ω, g t ω)) (κt : ℕ → ℝ)
    (hκt : ∀ t, 0 ≤ κt t)
    (hsens : ∀ t, ∀ᵐ ω ∂μ, ∀ x ∈ (condLaw (ℱ t) (g t) μ ω).support,
      ∀ y ∈ (condLaw (ℱ t) (g t) μ ω).support,
        ‖A t (s t ω, x) - A t (s t ω, y)‖ ≤ κt t * ‖x - y‖)
    {κ : ℝ} (hκ : ∀ t, κt t ≤ κ)
    {U : ℝ} (hU : ∀ t, √(∫ ω, ‖μ[u t | ℱ t] ω‖ ^ 2 ∂μ) ≤ U) (T : ℕ) :
    -- (1) `eq:history_constant_explicit`
    ∫ ω, histMin β (online (w₀ ω) (fun _ => α) fun t => u t ω) T ∂μ
      ≤ α ^ 2 * β / 2 * (U * √((1 - β ^ T) * (1 + β ^ (T + 1)) - 2 * T * (1 - β) * β ^ T)
          / (1 - β)
        + √((1 - β ^ T) * (1 - β ^ (T + 1)) / (1 - β ^ 2) * min (G ^ 2) (κ ^ 2 * σ ^ 2 / b₀)))
          ^ 2 ∧
    -- (2) constant lower bound
    (∀ ς : ℝ, (∀ t < T, ς ^ 2 ≤ ∫ ω, μ[fun ω => ‖u t ω - μ[u t | ℱ t] ω‖ ^ 2 | ℱ t] ω ∂μ) →
      α ^ 2 * β * (1 - β ^ T) * ς ^ 2 / 2
        ≤ ∫ ω, histMin β (online (w₀ ω) (fun _ => α) fun t => u t ω) T ∂μ) ∧
    -- (3) minimum with the diameter and spectral bounds
    (∀ (W : Set E) (D : ℝ), (∀ x ∈ W, ∀ y ∈ W, ‖x - y‖ ≤ D) →
      (∀ᵐ ω ∂μ, ∀ t, online (w₀ ω) (fun _ => α) (fun s => u s ω) t ∈ W) →
      1 ≤ T → ∀ θ : ℝ, θ ∈ Set.Ioo (π / (2 * T + 1)) (π / (T + 1)) →
      sin ((T + 1) * θ) - √β * sin (T * θ) = 0 →
      ∫ ω, histMin β (online (w₀ ω) (fun _ => α) fun t => u t ω) T ∂μ
        ≤ min (min (α ^ 2 * β / 2 * (U * √((1 - β ^ T) * (1 + β ^ (T + 1))
                - 2 * T * (1 - β) * β ^ T) / (1 - β)
              + √((1 - β ^ T) * (1 - β ^ (T + 1)) / (1 - β ^ 2)
                * min (G ^ 2) (κ ^ 2 * σ ^ 2 / b₀))) ^ 2)
            (β * D ^ 2 * (1 - β ^ (2 * T)) / (2 * (1 + β))))
          (1 / 2 * ((1 - β) * G ^ 2 / (1 + β - 2 * √β * cos θ)
            * ∑ t ∈ range T, α ^ 2 * β ^ (T - t))))

```

**Correspondence Note:** In `history_constant`, minibatch conditional independence is stated via pairwise product of regular conditional laws `condLaw` so the theorem holds on general probability spaces; no $U \le G$ assumption is needed.

### 9. Lemma C.3 (Predictive memory defect)

**Paper Statement**

With $\bar{f}_T = \sum_{t=0}^T q_{T,t} f(w_t)$:

1. Global bound Eq. (C.30): if $J_f$ is $M$-Lipschitz on $\operatorname{conv}\{w_0,\dots,w_T\}$, then $\Vert{}f(\tilde{w}_T) - \bar{f}_T\Vert{} \le M c_T = M(1-\beta)\sum_{t<T}\beta^{T-t}\phi_t(\tilde{w}_t)$, sharp for $f(z)=\frac{M}{2}\Vert{}z\Vert{}^2$ with optimal coefficient $1$, and $0$ for affine $f$;

2. Local bound Eq. (C.31): if $J_f$ is $M_t$-Lipschitz on each segment $[\tilde{w}_t, w_{t+1}]$, then $\Vert{}\bar{f}_T - f(\tilde{w}_T)\Vert{} \le (1-\beta)\sum_{t<T}\beta^{T-t} M_t\phi_t(\tilde{w}_t)$, sharp with optimal coefficient $1$.

**Lean 4 Declarations (Verbatim)**

* **`EMA.predictive_memory`** (global, local, sharpness, and affine identity) — [EMA/Geometry/PredictiveMemory.lean#L287](https://www.google.com/search?q=EMA/Geometry/PredictiveMemory.lean%23L287)

```
theorem predictive_memory {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (w : ℕ → E) (T : ℕ) :
    (∀ (f : E → F) (J : E → E →L[ℝ] F) (M : ℝ),
      (∀ z ∈ convexHull ℝ (histSet w T),
        HasFDerivWithinAt f (J z) (convexHull ℝ (histSet w T)) z) →
      (∀ a ∈ convexHull ℝ (histSet w T), ∀ b ∈ convexHull ℝ (histSet w T),
        ‖J a - J b‖ ≤ M * ‖a - b‖) →
      ‖f (ema β w T) - predAvg β f w T‖ ≤ M * histMin β w T ∧
        M * histMin β w T
          = M * ((1 - β) * ∑ t ∈ range T,
              β ^ (T - t) * phi (ContinuousLinearMap.id ℝ E) w t (ema β w t))) ∧
    (∀ M : ℝ, 0 ≤ M →
      (∀ z : E, HasFDerivAt (sqModel M) (sqModelJac M z) z) ∧
      (∀ a b : E, ‖sqModelJac M a - sqModelJac M b‖ ≤ M * ‖a - b‖) ∧
      ‖sqModel M (ema β w T) - predAvg β (sqModel M) w T‖ = M * histMin β w T) ∧
    (∀ (A : E →L[ℝ] F) (b : F), predAvg β (fun z => A z + b) w T = A (ema β w T) + b) ∧
    (∀ (f : E → F) (J : E → E →L[ℝ] F) (M : ℕ → ℝ),
      (∀ t < T, ∀ z ∈ segment ℝ (ema β w t) (w (t + 1)),
        HasFDerivWithinAt f (J z) (segment ℝ (ema β w t) (w (t + 1))) z) →
      (∀ t < T, ∀ a ∈ segment ℝ (ema β w t) (w (t + 1)),
        ∀ b ∈ segment ℝ (ema β w t) (w (t + 1)), ‖J a - J b‖ ≤ M t * ‖a - b‖) →
      ‖predAvg β f w T - f (ema β w T)‖
        ≤ (1 - β) * ∑ t ∈ range T,
            β ^ (T - t) * M t * phi (ContinuousLinearMap.id ℝ E) w t (ema β w t)) ∧
    (∀ M : ℝ, 0 ≤ M →
      ‖predAvg β (sqModel M) w T - sqModel M (ema β w T)‖
        = (1 - β) * ∑ t ∈ range T,
            β ^ (T - t) * M * phi (ContinuousLinearMap.id ℝ E) w t (ema β w t))

```

* **`EMA.predictive_memory_coeff_optimal`** (global coefficient 1 ≤ C optimality) — [EMA/Geometry/PredictiveSharpness.lean#L24](https://www.google.com/search?q=EMA/Geometry/PredictiveSharpness.lean%23L24)

```
theorem predictive_memory_coeff_optimal {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (w : ℕ → E)
    (T : ℕ) {M : ℝ} (hM : 0 < M) (hc : 0 < histMin β w T) (C : ℝ)
    (hC : ∀ (f : E → ℝ) (J : E → E →L[ℝ] ℝ),
      (∀ z ∈ convexHull ℝ (histSet w T),
        HasFDerivWithinAt f (J z) (convexHull ℝ (histSet w T)) z) →
      (∀ a ∈ convexHull ℝ (histSet w T), ∀ b ∈ convexHull ℝ (histSet w T),
        ‖J a - J b‖ ≤ M * ‖a - b‖) →
      ‖f (ema β w T) - predAvg β f w T‖ ≤ C * (M * histMin β w T)) :
    1 ≤ C

```

* **`EMA.predictive_memory_local_coeff_optimal`** (local coefficient 1 ≤ C optimality) — [EMA/Geometry/PredictiveSharpness.lean#L41](https://www.google.com/search?q=EMA/Geometry/PredictiveSharpness.lean%23L41)

```
theorem predictive_memory_local_coeff_optimal {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (w : ℕ → E) (T : ℕ) {M : ℝ} (hM : 0 < M) (hc : 0 < histMin β w T) (C : ℝ)
    (hC : ∀ (f : E → ℝ) (J : E → E →L[ℝ] ℝ),
      (∀ t < T, ∀ z ∈ segment ℝ (ema β w t) (w (t + 1)),
        HasFDerivWithinAt f (J z) (segment ℝ (ema β w t) (w (t + 1))) z) →
      (∀ t < T, ∀ a ∈ segment ℝ (ema β w t) (w (t + 1)),
        ∀ b ∈ segment ℝ (ema β w t) (w (t + 1)), ‖J a - J b‖ ≤ M * ‖a - b‖) →
      ‖predAvg β f w T - f (ema β w T)‖
        ≤ C * ((1 - β) * ∑ t ∈ range T,
            β ^ (T - t) * M * phi (ContinuousLinearMap.id ℝ E) w t (ema β w t))) :
    1 ≤ C

```

**Correspondence Note:** Covers both attainment by the scalar quadratic model and optimality of the leading constant $C \ge 1$.

## Appendix D

### 10. Theorem D.1 (Finite-time predictive and objective comparison)

**Paper Statement**

For prediction risk $\mathcal{L}_\nu(w) = \int \ell_p(f(x;w), y)\,d\nu$, objective lag $p_T$, predictive diversity $D_{\text{pred}}$, and $m_\nu = \int a(x,y) M(x)\,d\nu$:

1. Eq. (D.3): $\vert{}\mathcal{L}_\nu(\tilde{w}_T) - \mathcal{L}_\nu(w_T) - p_T + D_{\text{pred}}\vert{} \le m_\nu c_T$, yielding strict improvement $\mathcal{L}_\nu(\tilde{w}_T) < \mathcal{L}_\nu(w_T)$ when $p_T + m_\nu c_T < D_{\text{pred}}$, and exact $0$ for affine predictors;

2. Eq. (D.4): Under `ComparisonConditions` ($\mu, H, s_\ell, s_u$), $(\mu s_\ell^2 - m_\nu) c_T - p_T \le \mathcal{L}_\nu(w_T) - \mathcal{L}_\nu(\tilde{w}_T) \le (H s_u^2 + m_\nu) c_T - p_T$;

3. Eq. (D.5): Explicit expected comparison bounds substituting Theorem C.2 and $p_\ell \le \mathbb{E}[p_T] \le p_u$.

**Lean 4 Declarations (Verbatim)**

* **`EMA.historical_learning_gap`** (Eq. D.3) — [EMA/Generalization/HistoricalLearning.lean#L159](https://www.google.com/search?q=EMA/Generalization/HistoricalLearning.lean%23L159)

```
theorem historical_learning_gap {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (ν : Measure (X × Y))
    (ℓp : F → Y → ℝ) (f : X → E → F) (J : X → E → E →L[ℝ] F) (M : X → ℝ) (a : X → Y → ℝ)
    (w : ℕ → E) (T : ℕ)
    (hf : ∀ x, ∀ z ∈ convexHull ℝ (histSet w T),
      HasFDerivWithinAt (f x) (J x z) (convexHull ℝ (histSet w T)) z)
    (hJ : ∀ x, ∀ b ∈ convexHull ℝ (histSet w T), ∀ c ∈ convexHull ℝ (histSet w T),
      ‖J x b - J x c‖ ≤ M x * ‖b - c‖)
    (ha : ∀ x y, 0 ≤ a x y)
    (hℓ : ∀ x y, ∀ p ∈ segment ℝ (f x (ema β w T)) (predAvg β (f x) w T),
      ∀ q ∈ segment ℝ (f x (ema β w T)) (predAvg β (f x) w T),
        |ℓp p y - ℓp q y| ≤ a x y * ‖p - q‖)
    (hm : Integrable (fun p : X × Y => a p.1 p.2 * M p.1) ν)
    (hI1 : Integrable (fun p : X × Y => ℓp (f p.1 (ema β w T)) p.2) ν)
    (hI2 : Integrable (fun p : X × Y => ℓp (predAvg β (f p.1) w T) p.2) ν) :
    |predRisk ν ℓp f (ema β w T) - predRisk ν ℓp f (w T)
        - objLag β (predRisk ν ℓp f) w T + predDiversity ν ℓp f β w T|
      ≤ (∫ p, a p.1 p.2 * M p.1 ∂ν) * histMin β w T ∧
    (∫ p, a p.1 p.2 * M p.1 ∂ν) * histMin β w T
      = (∫ p, a p.1 p.2 * M p.1 ∂ν) * ((1 - β) * ∑ t ∈ range T,
          β ^ (T - t) * phi (ContinuousLinearMap.id ℝ E) w t (ema β w t))

```

* **`EMA.historical_learning_improves`** (strict improvement criterion) — [EMA/Generalization/HistoricalLearning.lean#L199](https://www.google.com/search?q=EMA/Generalization/HistoricalLearning.lean%23L199)

```
theorem historical_learning_improves {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (ν : Measure (X × Y)) (ℓp : F → Y → ℝ) (f : X → E → F) (J : X → E → E →L[ℝ] F)
    (M : X → ℝ) (a : X → Y → ℝ) (w : ℕ → E) (T : ℕ)
    (hf : ∀ x, ∀ z ∈ convexHull ℝ (histSet w T),
      HasFDerivWithinAt (f x) (J x z) (convexHull ℝ (histSet w T)) z)
    (hJ : ∀ x, ∀ b ∈ convexHull ℝ (histSet w T), ∀ c ∈ convexHull ℝ (histSet w T),
      ‖J x b - J x c‖ ≤ M x * ‖b - c‖)
    (ha : ∀ x y, 0 ≤ a x y)
    (hℓ : ∀ x y, ∀ p ∈ segment ℝ (f x (ema β w T)) (predAvg β (f x) w T),
      ∀ q ∈ segment ℝ (f x (ema β w T)) (predAvg β (f x) w T),
        |ℓp p y - ℓp q y| ≤ a x y * ‖p - q‖)
    (hm : Integrable (fun p : X × Y => a p.1 p.2 * M p.1) ν)
    (hI1 : Integrable (fun p : X × Y => ℓp (f p.1 (ema β w T)) p.2) ν)
    (hI2 : Integrable (fun p : X × Y => ℓp (predAvg β (f p.1) w T) p.2) ν)
    (hD : objLag β (predRisk ν ℓp f) w T + (∫ p, a p.1 p.2 * M p.1 ∂ν) * histMin β w T
      < predDiversity ν ℓp f β w T) :
    predRisk ν ℓp f (ema β w T) < predRisk ν ℓp f (w T)

```

* **`EMA.historical_learning_affine`** (exact zero defect for affine predictors) — [EMA/Generalization/HistoricalLearning.lean#L222](https://www.google.com/search?q=EMA/Generalization/HistoricalLearning.lean%23L222)

```
theorem historical_learning_affine (ν : Measure (X × Y)) (ℓp : F → Y → ℝ)
    (A : X → E →L[ℝ] F) (b : X → F) (β : ℝ) (w : ℕ → E) (T : ℕ) :
    predRisk ν ℓp (fun x z => A x z + b x) (ema β w T)
        - predRisk ν ℓp (fun x z => A x z + b x) (w T)
        - objLag β (predRisk ν ℓp (fun x z => A x z + b x)) w T
        + predDiversity ν ℓp (fun x z => A x z + b x) β w T = 0

```

* **`EMA.predictive_benefit`** (Eq. D.4 two-sided comparison) — [EMA/Generalization/HistoricalLearning.lean#L477](https://www.google.com/search?q=EMA/Generalization/HistoricalLearning.lean%23L477)

```
theorem predictive_benefit {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {ν : Measure (X × Y)}
    {ℓp : F → Y → ℝ} {gl : Y → F → F →L[ℝ] ℝ} {f : X → E → F} {J : X → E → E →L[ℝ] F} {M : X → ℝ}
    {a : X → Y → ℝ} {μ H sl su : ℝ} {w : ℕ → E} {T : ℕ}
    (hC : ComparisonConditions β ν ℓp gl f J M a μ H sl su w T) :
    (μ * sl ^ 2 - ∫ p, a p.1 p.2 * M p.1 ∂ν) * histMin β w T
        - objLag β (predRisk ν ℓp f) w T
      ≤ predRisk ν ℓp f (w T) - predRisk ν ℓp f (ema β w T) ∧
    predRisk ν ℓp f (w T) - predRisk ν ℓp f (ema β w T)
      ≤ (H * su ^ 2 + ∫ p, a p.1 p.2 * M p.1 ∂ν) * histMin β w T
        - objLag β (predRisk ν ℓp f) w T

```

* **`EMA.explicit_predictive_benefit`** (Eq. D.5 expected comparison) — [EMA/Generalization/HistoricalLearningExpected.lean#L37](https://www.google.com/search?q=EMA/Generalization/HistoricalLearningExpected.lean%23L37)

```
theorem explicit_predictive_benefit [IsProbabilityMeasure μ] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ℱ : Filtration ℕ m₀) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {α : ℕ → ℝ}
    (hα : ∀ t, 0 < α t) (w₀ : Ω → E) {u g : ℕ → Ω → E}
    (hadapt : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t))
    (W : Set E) {D : ℝ} (hW : ∀ x ∈ W, ∀ y ∈ W, ‖x - y‖ ≤ D)
    (hiter : ∀ᵐ ω ∂μ, ∀ t, online (w₀ ω) α (fun s => u s ω) t ∈ W)
    {G : ℝ} (hG : ∀ t, ∀ᵐ ω ∂μ, ‖u t ω‖ ≤ G)
    (hg : ∀ t, Measurable (g t)) (hgL : ∀ t, MemLp (g t) 2 μ) (σ : ℕ → ℝ)
    (hvar : ∀ t, μ[fun ω => ‖g t ω - μ[g t | ℱ t] ω‖ ^ 2 | ℱ t] ≤ᵐ[μ] fun _ => σ t ^ 2)
    {S : ℕ → Type*} [∀ t, MeasurableSpace (S t)]
    (s : ∀ t, Ω → S t) (hs : ∀ t, Measurable[ℱ t] (s t)) (A : ∀ t, S t × E → E)
    (hA : ∀ t, Measurable (A t)) (hupd : ∀ t ω, u t ω = A t (s t ω, g t ω)) (κ : ℕ → ℝ)
    (hκ : ∀ t, 0 ≤ κ t)
    (hsens : ∀ t, ∀ᵐ ω ∂μ, ∀ x ∈ (condLaw (ℱ t) (g t) μ ω).support,
      ∀ y ∈ (condLaw (ℱ t) (g t) μ ω).support,
        ‖A t (s t ω, x) - A t (s t ω, y)‖ ≤ κ t * ‖x - y‖)
    -- horizon and spectral root `θ_T`
    {T : ℕ} (hT : 1 ≤ T) {θ : ℝ} (hθ : θ ∈ Set.Ioo (π / (2 * T + 1)) (π / (T + 1)))
    (hroot : sin ((T + 1) * θ) - √β * sin (T * θ) = 0)
    -- deterministic comparison data, valid for every realised history
    (ν : Measure (X × Y)) (ℓp : F → Y → ℝ) (gl : Y → F → F →L[ℝ] ℝ) (f : X → E → F)
    (J : X → E → E →L[ℝ] F) (M : X → ℝ) (hM : ∀ x, 0 ≤ M x) (a : X → Y → ℝ)
    {μc H sl su : ℝ}
    (hC : ∀ ω, ComparisonConditions β ν ℓp gl f J M a μc H sl su
      (online (w₀ ω) α fun t => u t ω) T)
    (hXint : Integrable (fun ω => predRisk ν ℓp f (online (w₀ ω) α (fun t => u t ω) T)
      - predRisk ν ℓp f (ema β (online (w₀ ω) α fun t => u t ω) T)) μ)
    (hpint : Integrable (fun ω => objLag β (predRisk ν ℓp f)
      (online (w₀ ω) α fun t => u t ω) T) μ)
    {pl pu : ℝ}
    (hpl : pl ≤ ∫ ω, objLag β (predRisk ν ℓp f) (online (w₀ ω) α fun t => u t ω) T ∂μ)
    (hpu : ∫ ω, objLag β (predRisk ν ℓp f) (online (w₀ ω) α fun t => u t ω) T ∂μ ≤ pu)
    (ς : ℕ → ℝ)
    (hς : ∀ t, ς t ^ 2 ≤ ∫ ω, μ[fun ω => ‖u t ω - μ[u t | ℱ t] ω‖ ^ 2 | ℱ t] ω ∂μ) :
    max (μc * sl ^ 2 - ∫ p, a p.1 p.2 * M p.1 ∂ν) 0
          * ((1 - β) / 2 * ∑ t ∈ range T, α t ^ 2 * β ^ (T - t) * ς t ^ 2) - pu
        - max (∫ p, a p.1 p.2 * M p.1 ∂ν - μc * sl ^ 2) 0 / 2
          * min (min (β * D ^ 2 * (1 - β ^ (2 * T)) / (1 + β))
            ((1 - β) * G ^ 2 / (1 + β - 2 * √β * cos θ) * ∑ t ∈ range T, α t ^ 2 * β ^ (T - t)))
          ((√(∑ i ∈ range T, ∑ j ∈ range T, α i * α j * histKernel β T i j
              * √(∫ ω, ‖μ[u i | ℱ i] ω‖ ^ 2 ∂μ) * √(∫ ω, ‖μ[u j | ℱ j] ω‖ ^ 2 ∂μ))
            + √(∑ t ∈ range T, α t ^ 2 * histKernel β T t t
              * min (G ^ 2 - ∫ ω, ‖μ[u t | ℱ t] ω‖ ^ 2 ∂μ) (κ t ^ 2 * σ t ^ 2))) ^ 2)
      ≤ ∫ ω, (predRisk ν ℓp f (online (w₀ ω) α (fun t => u t ω) T)
          - predRisk ν ℓp f (ema β (online (w₀ ω) α fun t => u t ω) T)) ∂μ ∧
    ∫ ω, (predRisk ν ℓp f (online (w₀ ω) α (fun t => u t ω) T)
          - predRisk ν ℓp f (ema β (online (w₀ ω) α fun t => u t ω) T)) ∂μ
      ≤ (H * su ^ 2 + ∫ p, a p.1 p.2 * M p.1 ∂ν) / 2
          * min (min (β * D ^ 2 * (1 - β ^ (2 * T)) / (1 + β))
            ((1 - β) * G ^ 2 / (1 + β - 2 * √β * cos θ) * ∑ t ∈ range T, α t ^ 2 * β ^ (T - t)))
          ((√(∑ i ∈ range T, ∑ j ∈ range T, α i * α j * histKernel β T i j
              * √(∫ ω, ‖μ[u i | ℱ i] ω‖ ^ 2 ∂μ) * √(∫ ω, ‖μ[u j | ℱ j] ω‖ ^ 2 ∂μ))
            + √(∑ t ∈ range T, α t ^ 2 * histKernel β T t t
              * min (G ^ 2 - ∫ ω, ‖μ[u t | ℱ t] ω‖ ^ 2 ∂μ) (κ t ^ 2 * σ t ^ 2))) ^ 2)
        - pl

```

* **`EMA.comparison_firstOrder_of_strongConvex`** (bridge from StrongConvexOn + H-Lipschitz derivative) — [EMA/Generalization/HistoricalLearning.lean#L498](https://www.google.com/search?q=EMA/Generalization/HistoricalLearning.lean%23L498)

```
theorem comparison_firstOrder_of_strongConvex {ℓp : F → Y → ℝ} {gl : Y → F → F →L[ℝ] ℝ}
    {f : X → E → F} {w : ℕ → E} {T : ℕ} {μ H : ℝ}
    (hsc : ∀ x y, StrongConvexOn (predHull f w T x) μ (fun p => ℓp p y))
    (hd : ∀ x y, ∀ z ∈ predHull f w T x,
      HasFDerivWithinAt (fun p => ℓp p y) (gl y z) (predHull f w T x) z)
    (hL : ∀ x y, ∀ b ∈ predHull f w T x, ∀ c ∈ predHull f w T x,
      ‖gl y b - gl y c‖ ≤ H * ‖b - c‖) :
    (∀ x y, ∀ p ∈ predHull f w T x, ∀ q ∈ predHull f w T x,
      μ / 2 * ‖p - q‖ ^ 2 ≤ ℓp p y - ℓp q y - gl y q (p - q)) ∧
    (∀ x y, ∀ p ∈ predHull f w T x, ∀ q ∈ predHull f w T x,
      ℓp p y - ℓp q y - gl y q (p - q) ≤ H / 2 * ‖p - q‖ ^ 2)

```

**Correspondence Note:** `ComparisonConditions` uses the first-order strong-convexity/smoothness inequalities; `comparison_firstOrder_of_strongConvex` proves they follow from Mathlib's `StrongConvexOn` and $H$-Lipschitz derivative.

### 11. Theorem D.2 (Finite-time predictive benefit under correlated history)

**Paper Statement**

Under Theorem D.1 for $\nu = P$ with $\mu s_\ell^2 \ge m_P$, let $w_t = \bar{w}_t + a_t$ where $\Vert{}\bar{w}_{t+1}-\bar{w}_t\Vert{} \le \upsilon$, $a_t$ share a zero-mean marginal law with $\mathbb{E}\langle a_i, a_j\rangle = V r^{\vert{}i-j\vert{}}$, and $\mathcal{L}_P$ is $A$-Lipschitz on the translated marginal supports. Gives:

1. Eq. (D.23): Two-sided expected predictive benefit bound in terms of $1 - \chi_T^*(\beta, r)$ and drift $\upsilon$;

2. Eq. (D.24): Stationary linear AR(1) specialization $a_{t+1} = (1-\alpha\lambda)a_t - \alpha\eta_t$ with $\mathbb{E}\Vert{}\eta_t\Vert{}^2 = \sigma^2/b_0$ and $r = 1-\alpha\lambda$.

**Lean 4 Declarations (Verbatim)**

* **`EMA.correlated_predictive_benefit`** (Eq. D.23) — [EMA/Generalization/CorrelatedBenefit.lean#L59](https://www.google.com/search?q=EMA/Generalization/CorrelatedBenefit.lean%23L59)

```
theorem correlated_predictive_benefit [IsProbabilityMeasure μ] {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) {T : ℕ} (P : Measure (X × Y)) (ℓp : F → Y → ℝ) (gl : Y → F → F →L[ℝ] ℝ)
    (f : X → E → F) (J : X → E → E →L[ℝ] F) (M : X → ℝ) (hM : ∀ x, 0 ≤ M x)
    (aL : X → Y → ℝ) {μc H sl su : ℝ} (wbar : ℕ → E) (a : ℕ → Ω → E)
    (hC : ∀ ω, ComparisonConditions β P ℓp gl f J M aL μc H sl su
      (fun t => wbar t + a t ω) T)
    (hdom : ∫ p, aL p.1 p.2 * M p.1 ∂P ≤ μc * sl ^ 2)
    (hmeas : ∀ t, AEMeasurable (a t) μ) (hlaw : ∀ t, μ.map (a t) = μ.map (a 0))
    (hL2 : ∀ t ≤ T, MemLp (a t) 2 μ) (hcent : ∀ t ≤ T, ∫ ω, a t ω ∂μ = 0)
    {V r : ℝ} (_hV : 0 ≤ V) (_hr0 : 0 ≤ r) (_hr1 : r < 1)
    (hcov : ∀ i ≤ T, ∀ j ≤ T, ∫ ω, ⟪a i ω, a j ω⟫ ∂μ = V * r ^ (Int.natAbs ((i : ℤ) - j)))
    {υ : ℝ} (hυ : ∀ t, ‖wbar (t + 1) - wbar t‖ ≤ υ)
    {A : ℝ} (hA : 0 ≤ A)
    (hLip : ∀ x ∈ translatedSupports wbar T (μ.map (a 0)),
      ∀ y ∈ translatedSupports wbar T (μ.map (a 0)),
        |predRisk P ℓp f x - predRisk P ℓp f y| ≤ A * ‖x - y‖)
    (hLint : ∀ t ≤ T, Integrable (fun ω => predRisk P ℓp f (wbar t + a t ω)) μ)
    (hXint : Integrable (fun ω => predRisk P ℓp f (wbar T + a T ω)
      - predRisk P ℓp f (ema β (fun t => wbar t + a t ω) T)) μ) :
    (μc * sl ^ 2 - ∫ p, aL p.1 p.2 * M p.1 ∂P) * V / 2 * (1 - chiStar β r T)
        - A * υ * β * (1 - β ^ T) / (1 - β)
      ≤ ∫ ω, (predRisk P ℓp f (wbar T + a T ω)
          - predRisk P ℓp f (ema β (fun t => wbar t + a t ω) T)) ∂μ ∧
    ∫ ω, (predRisk P ℓp f (wbar T + a T ω)
          - predRisk P ℓp f (ema β (fun t => wbar t + a t ω) T)) ∂μ
      ≤ (H * su ^ 2 + ∫ p, aL p.1 p.2 * M p.1 ∂P) / 2
          * (V * (1 - chiStar β r T)
            + υ ^ 2 * β * ((1 - β ^ T) * (1 + β ^ (T + 1)) - 2 * T * (1 - β) * β ^ T)
              / (1 - β) ^ 2)
        + A * υ * β * (1 - β ^ T) / (1 - β)

```

* **`EMA.stationary_predictive_benefit`** (Eq. D.24 AR(1) specialization) — [EMA/Generalization/CorrelatedBenefit.lean#L224](https://www.google.com/search?q=EMA/Generalization/CorrelatedBenefit.lean%23L224)

```
theorem stationary_predictive_benefit [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m₀) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) {T : ℕ} (P : Measure (X × Y)) (ℓp : F → Y → ℝ)
    (gl : Y → F → F →L[ℝ] ℝ) (f : X → E → F) (J : X → E → E →L[ℝ] F) (M : X → ℝ)
    (hM : ∀ x, 0 ≤ M x) (aL : X → Y → ℝ) {μc H sl su : ℝ} (wbar : E) (a η : ℕ → Ω → E)
    (hC : ∀ ω, ComparisonConditions β P ℓp gl f J M aL μc H sl su (fun t => wbar + a t ω) T)
    {α lam σ b₀ : ℝ} (hα : 0 < α) (hb₀ : 0 < b₀) (hr0 : 0 ≤ 1 - α * lam) (hr1 : 1 - α * lam < 1)
    (hrec : ∀ t ω, a (t + 1) ω = (1 - α * lam) • a t ω - α • η t ω)
    (ha0m : StronglyMeasurable[ℱ 0] (a 0)) (ha0L : MemLp (a 0) 2 μ)
    (hηm : ∀ t, StronglyMeasurable[ℱ (t + 1)] (η t)) (hηL : ∀ t, MemLp (η t) 2 μ)
    (hmart : ∀ t, μ[η t | ℱ t] =ᵐ[μ] 0) (hηvar : ∀ t, ∫ ω, ‖η t ω‖ ^ 2 ∂μ = σ ^ 2 / b₀)
    (hlaw : ∀ t, μ.map (a t) = μ.map (a 0)) (hcent : ∀ t, ∫ ω, a t ω ∂μ = 0)
    (hLm : AEStronglyMeasurable (fun x => predRisk P ℓp f (wbar + x)) (μ.map (a 0)))
    (hLint : ∀ t ≤ T, Integrable (fun ω => predRisk P ℓp f (wbar + a t ω)) μ)
    (hXint : Integrable (fun ω => predRisk P ℓp f (wbar + a T ω)
      - predRisk P ℓp f (ema β (fun t => wbar + a t ω) T)) μ) :
    α * σ ^ 2 * (μc * sl ^ 2 - ∫ p, aL p.1 p.2 * M p.1 ∂P) / (2 * b₀ * lam * (2 - α * lam))
        * (1 - chiStar β (1 - α * lam) T)
      ≤ ∫ ω, (predRisk P ℓp f (wbar + a T ω)
          - predRisk P ℓp f (ema β (fun t => wbar + a t ω) T)) ∂μ ∧
    ∫ ω, (predRisk P ℓp f (wbar + a T ω)
          - predRisk P ℓp f (ema β (fun t => wbar + a t ω) T)) ∂μ
      ≤ α * σ ^ 2 * (H * su ^ 2 + ∫ p, aL p.1 p.2 * M p.1 ∂P) / (2 * b₀ * lam * (2 - α * lam))
        * (1 - chiStar β (1 - α * lam) T)

```

**Correspondence Note:** `translatedSupports wbar T (μ.map (a 0))` is the union $\bigcup_{t \le T}(\bar{w}_t + \operatorname{supp}\operatorname{law}(a_0))$, matching the cross-time Lipschitz comparisons in the proof.

### 12. Theorem D.3 (Perturbation memory and signed generalization)

**Paper Statement**

Under replace-one coupling $Q \otimes P^N \otimes P^N$ with $d_{t,i} = w_t(S) - w_t(S^{(i)})$:

1. Eq. (D.36) ($A$-Lipschitz loss): $\vert{}\mathbb{E}[\mathcal{L}_P(\tilde{w}_T) - \mathcal{L}_S(\tilde{w}_T)]\vert{} \le \frac{A}{N}\sum_{i=1}^N \sqrt{\sum_{t=0}^T q_{T,t}\mathbb{E}\Vert{}d_{t,i}\Vert{}^2 - 2(1-\beta)\sum_{t=0}^{T-1}\beta^{T-t}\mathbb{E}[\psi_{t,i}(\tilde{d}_{t,i})]}$;

2. Eq. (D.37) ($L$-smooth loss on `pairHull`): $\big\vert{}\mathbb{E}[\mathcal{L}_P(\tilde{w}_T)-\mathcal{L}_S(\tilde{w}_T)] - \sum_{t=0}^T q_{T,t}\mathbb{E}[\mathcal{L}_P(w_t)-\mathcal{L}_S(w_t)]\big\vert{} \le \frac{L}{\sqrt{2}N}\sum_{i=1}^N \mathbb{E}\big[(\sqrt{c_T}+\sqrt{c_{T,i}})\sqrt{\sum_{t=0}^T q_{T,t}\Vert{}d_{t,i}\Vert{}^2}\big]$.

**Lean 4 Declarations (Verbatim)**

* **`EMA.potential_stability`** (Eq. D.36) — [EMA/Generalization/PotentialStability.lean#L102](https://www.google.com/search?q=EMA/Generalization/PotentialStability.lean%23L102)

```
theorem potential_stability [NeZero N] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (P : Measure 𝒵) [IsProbabilityMeasure P] {β : ℝ} (_hβ0 : 0 < β) (_hβ1 : β < 1)
    (traj : Θ → (Fin N → 𝒵) → ℕ → W) (ℓ : W → 𝒵 → ℝ) (T : ℕ) (K : Set W)
    (hK : ∀ θ S, ema β (traj θ S) T ∈ K) {A : ℝ} (hA : 0 ≤ A)
    (hLip : ∀ z, ∀ x ∈ K, ∀ y ∈ K, |ℓ x z - ℓ y z| ≤ A * ‖x - y‖)
    (hF : Integrable (fun p : (Θ × (Fin N → 𝒵)) × 𝒵 => ℓ (ema β (traj p.1.1 p.1.2) T) p.2)
      ((Q.prod (Measure.pi fun _ : Fin N => P)).prod P))
    (hFi : ∀ i : Fin N, Integrable (fun p : Θ × (Fin N → 𝒵) =>
      ℓ (ema β (traj p.1 p.2) T) (p.2 i)) (Q.prod (Measure.pi fun _ : Fin N => P)))
    (hd : ∀ i : Fin N, ∀ t ≤ T, MemLp (fun ω => traj ω.1 ω.2.1 t - traj ω.1 (replaced i ω) t) 2
      (coupled Q P N)) :
    |∫ ω, (popRisk P ℓ (ema β (traj ω.1 ω.2.1) T)
        - empRisk ℓ ω.2.1 (ema β (traj ω.1 ω.2.1) T)) ∂(coupled Q P N)|
      ≤ A / N * ∑ i, √(∑ t ∈ range (T + 1), weight β T t
          * ∫ ω, ‖traj ω.1 ω.2.1 t - traj ω.1 (replaced i ω) t‖ ^ 2 ∂(coupled Q P N)
        - 2 * (1 - β) * ∑ t ∈ range T, β ^ (T - t)
          * ∫ ω, psiPot (fun s => traj ω.1 ω.2.1 s - traj ω.1 (replaced i ω) s) t
              (ema β (fun s => traj ω.1 ω.2.1 s - traj ω.1 (replaced i ω) s) t)
            ∂(coupled Q P N))

```

* **`EMA.generalization_memory`** (Eq. D.37) — [EMA/Generalization/PotentialStability.lean#L188](https://www.google.com/search?q=EMA/Generalization/PotentialStability.lean%23L188)

```
theorem generalization_memory [NeZero N] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (P : Measure 𝒵) [IsProbabilityMeasure P] {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (traj : Θ → (Fin N → 𝒵) → ℕ → W) (ℓ : W → 𝒵 → ℝ) (Jl : 𝒵 → W → W →L[ℝ] ℝ) (T : ℕ)
    {L : ℝ} (hL : 0 ≤ L)
    (hgrad : ∀ ω : Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)), ∀ i z,
      ∀ x ∈ pairHull (traj ω.1 ω.2.1) (traj ω.1 (replaced i ω)) T,
        HasFDerivWithinAt (fun w => ℓ w z) (Jl z x)
          (pairHull (traj ω.1 ω.2.1) (traj ω.1 (replaced i ω)) T) x)
    (hLip : ∀ ω : Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)), ∀ i z,
      ∀ x ∈ pairHull (traj ω.1 ω.2.1) (traj ω.1 (replaced i ω)) T,
      ∀ y ∈ pairHull (traj ω.1 ω.2.1) (traj ω.1 (replaced i ω)) T,
        ‖Jl z x - Jl z y‖ ≤ L * ‖x - y‖)
    (hF : Integrable (fun p : (Θ × (Fin N → 𝒵)) × 𝒵 => ℓ (ema β (traj p.1.1 p.1.2) T) p.2)
      ((Q.prod (Measure.pi fun _ : Fin N => P)).prod P))
    (hFi : ∀ i : Fin N, Integrable (fun p : Θ × (Fin N → 𝒵) =>
      ℓ (ema β (traj p.1 p.2) T) (p.2 i)) (Q.prod (Measure.pi fun _ : Fin N => P)))
    (hFt : ∀ t ≤ T, Integrable (fun p : (Θ × (Fin N → 𝒵)) × 𝒵 => ℓ (traj p.1.1 p.1.2 t) p.2)
      ((Q.prod (Measure.pi fun _ : Fin N => P)).prod P))
    (hFti : ∀ t ≤ T, ∀ i : Fin N, Integrable (fun p : Θ × (Fin N → 𝒵) =>
      ℓ (traj p.1 p.2 t) (p.2 i)) (Q.prod (Measure.pi fun _ : Fin N => P)))
    (hR : ∀ i : Fin N, Integrable (fun ω =>
      (√(histMin β (traj ω.1 ω.2.1) T) + √(histMin β (traj ω.1 (replaced i ω)) T))
        * √(∑ t ∈ range (T + 1), weight β T t
            * ‖traj ω.1 ω.2.1 t - traj ω.1 (replaced i ω) t‖ ^ 2)) (coupled Q P N)) :
    |∫ ω, (popRisk P ℓ (ema β (traj ω.1 ω.2.1) T)
        - empRisk ℓ ω.2.1 (ema β (traj ω.1 ω.2.1) T)) ∂(coupled Q P N)
      - ∑ t ∈ range (T + 1), weight β T t * ∫ ω, (popRisk P ℓ (traj ω.1 ω.2.1 t)
        - empRisk ℓ ω.2.1 (traj ω.1 ω.2.1 t)) ∂(coupled Q P N)|
      ≤ L / (√2 * N) * ∑ i, ∫ ω,
          (√(histMin β (traj ω.1 ω.2.1) T) + √(histMin β (traj ω.1 (replaced i ω)) T))
            * √(∑ t ∈ range (T + 1), weight β T t
                * ‖traj ω.1 ω.2.1 t - traj ω.1 (replaced i ω) t‖ ^ 2) ∂(coupled Q P N)

```

**Correspondence Note:** Formalized for the standard independent replace-one coupling `coupled Q P N = Q ⊗ P^N ⊗ P^N` with explicit `[NeZero N]` ($N \ge 1$) and integrability hypotheses.

### 13. Theorem D.4 (Propagation and cancellation of sample influence)

**Paper Statement**

1. Scalar recursion Eq. (D.47): If $\Delta_0 = 0$ and $\Delta_{t+1} \le r_t\Delta_t + \zeta_t/N$, then $|\mathbb{E}[\mathcal{L}_P(\tilde{w}_T) - \mathcal{L}_S(\tilde{w}_T)]| \le \frac{A}{N}\sum_{s=0}^{T-1}\zeta_s\sum_{t=s+1}^T q_{T,t}\prod_{j=s+1}^{t-1} r_j$;

2. Linear recursion with martingale noise Eq. (D.48): If $d_0=0$, $d_{t+1} = B_t d_t + \zeta_t + \eta_t$ with $\|B_t\| \le r < 1$, $\|\zeta_t\| \le \zeta/N$, $\mathbb{E}\|\eta_t\|^2 \le v/N$, then $\mathbb{E}\|\tilde{d}_T\|^2 \le \frac{\zeta^2}{N^2}(\sum_{k<T} h_k)^2 + \frac{v}{N}\sum_{k<T} h_k^2$ (sharp via Gaussian witness);

3. Generalization bound Eq. (D.49): $|\mathbb{E}[\mathcal{L}_P(\tilde{w}_T) - \mathcal{L}_S(\tilde{w}_T)]| \le A\sqrt{\frac{\zeta^2(1-\rho_T(\beta,r))^2}{N^2(1-r)^2} + \frac{v(1-\beta)(1+\beta r)}{N(1-r^2)(1+\beta)(1-\beta r)}}$.

**Lean 4 Declarations (Verbatim)**

* **`EMA.sample_propagation`** (Eq. D.47) — [EMA/Generalization/SamplePropagation.lean#L77](https://www.google.com/search?q=EMA/Generalization/SamplePropagation.lean%23L77)

```
theorem sample_propagation [NeZero N] (Q : Measure Θ) [IsProbabilityMeasure Q] (P : Measure 𝒵)
    [IsProbabilityMeasure P] {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (traj : Θ → (Fin N → 𝒵) → ℕ → W) (ℓ : W → 𝒵 → ℝ) (T : ℕ) (K : Set W)
    (hK : ∀ θ S, ema β (traj θ S) T ∈ K) {A : ℝ} (hA : 0 ≤ A)
    (hLip : ∀ z, ∀ x ∈ K, ∀ y ∈ K, |ℓ x z - ℓ y z| ≤ A * ‖x - y‖)
    (hF : Integrable (fun p : (Θ × (Fin N → 𝒵)) × 𝒵 => ℓ (ema β (traj p.1.1 p.1.2) T) p.2)
      ((Q.prod (Measure.pi fun _ : Fin N => P)).prod P))
    (hFi : ∀ i : Fin N, Integrable (fun p : Θ × (Fin N → 𝒵) =>
      ℓ (ema β (traj p.1 p.2) T) (p.2 i)) (Q.prod (Measure.pi fun _ : Fin N => P)))
    (hd : ∀ i : Fin N, ∀ t ≤ T, Integrable (fun ω => traj ω.1 ω.2.1 t - traj ω.1 (replaced i ω) t)
      (coupled Q P N))
    (Δ r ζ : ℕ → ℝ)
    (hΔ : ∀ t ≤ T, (N : ℝ)⁻¹ * ∑ i, ∫ ω, ‖traj ω.1 ω.2.1 t - traj ω.1 (replaced i ω) t‖
      ∂(coupled Q P N) ≤ Δ t)
    (hΔ0 : Δ 0 = 0) (hΔnn : ∀ t, 0 ≤ Δ t) (hr : ∀ t, 0 ≤ r t) (hζ : ∀ t, 0 ≤ ζ t)
    (hrec : ∀ t, Δ (t + 1) ≤ r t * Δ t + ζ t / N) :
    |∫ ω, (popRisk P ℓ (ema β (traj ω.1 ω.2.1) T)
        - empRisk ℓ ω.2.1 (ema β (traj ω.1 ω.2.1) T)) ∂(coupled Q P N)|
      ≤ A / N * ∑ s ∈ range T, ζ s * ∑ t ∈ Ioc s T, weight β T t * ∏ j ∈ Ioo s t, r j

```

* **`EMA.temporal_stability`** (Eq. D.48) — [EMA/Generalization/TemporalStability.lean#L135](https://www.google.com/search?q=EMA/Generalization/TemporalStability.lean%23L135)

```
theorem temporal_stability [IsProbabilityMeasure μ] (𝒢 : Filtration ℕ m₀) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (B : ℕ → W →L[ℝ] W) {r : ℝ} (hB : ∀ t, ‖B t‖ ≤ r)
    (_hr1 : r < 1) (d ζv η : ℕ → Ω → W) (hd0 : ∀ ω, d 0 ω = 0)
    (hrec : ∀ t ω, d (t + 1) ω = B t (d t ω) + ζv t ω + η t ω)
    (hζm : ∀ t, StronglyMeasurable[𝒢 0] (ζv t)) {ζ v : ℝ} {N : ℕ} (hζ : 0 ≤ ζ) (_hv : 0 ≤ v)
    (hζb : ∀ t, ∀ᵐ ω ∂μ, ‖ζv t ω‖ ≤ ζ / N)
    (hηm : ∀ t, StronglyMeasurable[𝒢 (t + 1)] (η t)) (hηL : ∀ t, MemLp (η t) 2 μ)
    (hmart : ∀ t, μ[η t | 𝒢 t] =ᵐ[μ] 0) (hηv : ∀ t, ∫ ω, ‖η t ω‖ ^ 2 ∂μ ≤ v / N) (T : ℕ) :
    ∫ ω, ‖ema β (fun t => d t ω) T‖ ^ 2 ∂μ
      ≤ ζ ^ 2 * (∑ k ∈ range T, responseKernel β r k) ^ 2 / N ^ 2
        + v / N * ∑ k ∈ range T, responseKernel β r k ^ 2

```

* **`EMA.temporal_stability_sharp`** (Gaussian equality witness for Eq. D.48) — [EMA/Generalization/TemporalSharpness.lean#L69](https://www.google.com/search?q=EMA/Generalization/TemporalSharpness.lean%23L69)

```
theorem temporal_stability_sharp {u : W} (hu : ‖u‖ = 1) {β r ζ v : ℝ} (_hβ0 : 0 ≤ β)
    (_hβ1 : β ≤ 1) (hr0 : 0 ≤ r) (_hr1 : r < 1) (_hζ : 0 ≤ ζ) (hv : 0 ≤ v) (N T : ℕ) :
    ∃ (𝒢 : Filtration ℕ (inferInstance : MeasurableSpace (Fin T → ℝ)))
      (B : ℕ → W →L[ℝ] W) (d ζv η : ℕ → (Fin T → ℝ) → W),
      (∀ t, ‖B t‖ ≤ r) ∧ (∀ ω, d 0 ω = 0) ∧
      (∀ t ω, d (t + 1) ω = B t (d t ω) + ζv t ω + η t ω) ∧
      (∀ t, StronglyMeasurable[𝒢 0] (ζv t)) ∧ (∀ t, ∀ᵐ ω ∂gaussProd T, ‖ζv t ω‖ ≤ ζ / N) ∧
      (∀ t, StronglyMeasurable[𝒢 (t + 1)] (η t)) ∧ (∀ t, MemLp (η t) 2 (gaussProd T)) ∧
      (∀ t, (gaussProd T)[η t | 𝒢 t] =ᵐ[gaussProd T] 0) ∧
      (∀ t, ∫ ω, ‖η t ω‖ ^ 2 ∂gaussProd T ≤ v / N) ∧
      ∫ ω, ‖ema β (fun t => d t ω) T‖ ^ 2 ∂gaussProd T
        = ζ ^ 2 * (∑ k ∈ range T, responseKernel β r k) ^ 2 / N ^ 2
          + v / N * ∑ k ∈ range T, responseKernel β r k ^ 2

```

* **`EMA.temporal_generalization`** (Eq. D.49) — [EMA/Generalization/TemporalStability.lean#L291](https://www.google.com/search?q=EMA/Generalization/TemporalStability.lean%23L291)

```
theorem temporal_generalization [NeZero N] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (P : Measure 𝒵) [IsProbabilityMeasure P] {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (traj : Θ → (Fin N → 𝒵) → ℕ → W) (ℓ : W → 𝒵 → ℝ) (T : ℕ) (K : Set W)
    (hK : ∀ θ S, ema β (traj θ S) T ∈ K) {A : ℝ} (hA : 0 ≤ A)
    (hLip : ∀ z, ∀ x ∈ K, ∀ y ∈ K, |ℓ x z - ℓ y z| ≤ A * ‖x - y‖)
    (hF : Integrable (fun p : (Θ × (Fin N → 𝒵)) × 𝒵 => ℓ (ema β (traj p.1.1 p.1.2) T) p.2)
      ((Q.prod (Measure.pi fun _ : Fin N => P)).prod P))
    (hFi : ∀ i : Fin N, Integrable (fun p : Θ × (Fin N → 𝒵) =>
      ℓ (ema β (traj p.1 p.2) T) (p.2 i)) (Q.prod (Measure.pi fun _ : Fin N => P)))
    (𝒢 : Fin N → Filtration ℕ (inferInstance : MeasurableSpace (Θ × ((Fin N → 𝒵) × (Fin N → 𝒵)))))
    (B : Fin N → ℕ → W →L[ℝ] W) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hB : ∀ i t, ‖B i t‖ ≤ r)
    (ζv η : Fin N → ℕ → (Θ × ((Fin N → 𝒵) × (Fin N → 𝒵))) → W)
    (hd0 : ∀ i ω, traj ω.1 ω.2.1 0 - traj ω.1 (replaced i ω) 0 = 0)
    (hrec : ∀ i t ω, traj ω.1 ω.2.1 (t + 1) - traj ω.1 (replaced i ω) (t + 1)
      = B i t (traj ω.1 ω.2.1 t - traj ω.1 (replaced i ω) t) + ζv i t ω + η i t ω)
    (hζm : ∀ i t, StronglyMeasurable[𝒢 i 0] (ζv i t)) {ζ v : ℝ} (hζ : 0 ≤ ζ) (hv : 0 ≤ v)
    (hζb : ∀ i t, ∀ᵐ ω ∂(coupled Q P N), ‖ζv i t ω‖ ≤ ζ / N)
    (hηm : ∀ i t, StronglyMeasurable[𝒢 i (t + 1)] (η i t))
    (hηL : ∀ i t, MemLp (η i t) 2 (coupled Q P N))
    (hmart : ∀ i t, (coupled Q P N)[η i t | 𝒢 i t] =ᵐ[coupled Q P N] 0)
    (hηv : ∀ i t, ∫ ω, ‖η i t ω‖ ^ 2 ∂(coupled Q P N) ≤ v / N) :
    |∫ ω, (popRisk P ℓ (ema β (traj ω.1 ω.2.1) T)
        - empRisk ℓ ω.2.1 (ema β (traj ω.1 ω.2.1) T)) ∂(coupled Q P N)|
      ≤ A * √(ζ ^ 2 * (1 - rhoT β r T) ^ 2 / (N ^ 2 * (1 - r) ^ 2)
          + v * (1 - β) * (1 + β * r) / (N * (1 - r ^ 2) * (1 + β) * (1 - β * r)))

```

**Correspondence Note:** `Ioc s T` is $(s, T]$ and `Ioo s t` is $(s, t)$ with empty product equal to $1$.

### 14. Theorem D.5 (Dataset variance and order-resolved perturbation memory)

**Paper Statement**

For independent $S \sim P^N$ with $V_T = 2(\mathbb{E}[c_T(S)] - c_T(\bar{w}))$, single/joint perturbation memories $\Psi_{T,i}, \Psi_{T,I}$, and Hoeffding interaction masses $D_J$:

1. Eq. (D.72): $\frac{1}{N}\sum_i \Psi_{T,i} \le V_T \le \sum_i \Psi_{T,i}$ (both bounds sharp);

2. Eq. (D.73): If $w_t(S)$ is a sum of functions each depending on at most $k \ge 1$ coordinates, then $\frac{1}{k}\sum_i \Psi_{T,i} \le V_T$ (sharp);

3. Eq. (D.74): $D_J \ge 0$, $\Psi_{T,I} = \sum_{J \supseteq I} D_J$, Möbius/binomial inversion $\sum_{|J|=j} D_J = \sum_{|I|\ge j}(-1)^{|I|-j}\binom{|I|}{j}\Psi_{T,I}$, inclusion–exclusion $V_T = \sum_{I \neq \emptyset}(-1)^{|I|+1}\Psi_{T,I}$, and alternating $p$-th order truncation bounds with exact remainder $\sum_{|J|>p}\binom{|J|-1}{p} D_J \ge 0$ and equality iff $D_J = 0$ for all $|J| > p$.

**Lean 4 Declarations (Verbatim)**

* **`EMA.dataset_memory`** (Eqs. D.72 & D.74) — [EMA/Generalization/DatasetMemory.lean#L531](https://www.google.com/search?q=EMA/Generalization/DatasetMemory.lean%23L531)

```
theorem dataset_memory (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hw : ∀ t ≤ T, MemLp (w t) 2 (dataLaw P N)) :
    ((N : ℝ)⁻¹ * ∑ i, psiSingle P β w T i ≤ varReduction P β w T ∧
      varReduction P β w T
        = 2 * (∫ S, histMin β (fun t => w t S) T ∂(dataLaw P N) - histMin β (meanHist P w) T) ∧
      varReduction P β w T ≤ ∑ i, psiSingle P β w T i) ∧
    (∀ J, 0 ≤ interMass P β w T J) ∧
    (∀ I : Finset (Fin N), jointPsi P β w T I
      = ∑ J ∈ univ.filter (fun J : Finset (Fin N) => I ⊆ J), interMass P β w T J) ∧
    (∀ j : ℕ, ∑ J ∈ univ.filter (fun J : Finset (Fin N) => J.card = j), interMass P β w T J
      = ∑ I ∈ univ.filter (fun I : Finset (Fin N) => j ≤ I.card),
          (-1 : ℝ) ^ (I.card - j) * (I.card.choose j : ℝ) * jointPsi P β w T I) ∧
    varReduction P β w T
      = ∑ I ∈ univ.filter (fun I : Finset (Fin N) => I ≠ ∅),
          (-1 : ℝ) ^ (I.card + 1) * jointPsi P β w T I ∧
    (∀ p : ℕ,
      truncatedPsi P β w T p = varReduction P β w T - (-1) ^ p * truncationRem P β w T p ∧
      0 ≤ truncationRem P β w T p ∧
      |truncatedPsi P β w T p - varReduction P β w T| = truncationRem P β w T p ∧
      (Odd p → varReduction P β w T ≤ truncatedPsi P β w T p) ∧
      (Even p → truncatedPsi P β w T p ≤ varReduction P β w T) ∧
      (truncatedPsi P β w T p = varReduction P β w T ↔
        ∀ J : Finset (Fin N), p < J.card → interMass P β w T J = 0))

```

* **`EMA.dataset_memory_order`** (Eq. D.73) — [EMA/Generalization/DatasetMemory.lean#L630](https://www.google.com/search?q=EMA/Generalization/DatasetMemory.lean%23L630)

```
theorem dataset_memory_order (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hw : ∀ t ≤ T, MemLp (w t) 2 (dataLaw P N)) {k : ℕ} (hk : 1 ≤ k)
    (hrep : ∀ t ≤ T, ∃ f : Finset (Fin N) → (Fin N → 𝒵) → E,
      (∀ A, MemLp (f A) 2 (dataLaw P N)) ∧
      (∀ A, ∀ s s' : Fin N → 𝒵, (∀ j ∈ A, s j = s' j) → f A s = f A s') ∧
      ∀ S, w t S = ∑ A ∈ univ.filter (fun A : Finset (Fin N) => A.card ≤ k), f A S) :
    (k : ℝ)⁻¹ * ∑ i, psiSingle P β w T i ≤ varReduction P β w T

```

* **`EMA.dataset_memory_upper_sharp`** (sharpness of upper bound) — [EMA/Generalization/DatasetSharpness.lean#L224](https://www.google.com/search?q=EMA/Generalization/DatasetSharpness.lean%23L224)

```
theorem dataset_memory_upper_sharp {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {T : ℕ} (hT : 1 ≤ T)
    {G : ℝ} (hG : 0 < G) (i : Fin N) :
    (∀ t S, |signHist G {i} (t + 1) S - signHist G {i} t S| ≤ G) ∧
    0 < varReduction signLaw β (signHist G {i}) T ∧
    varReduction signLaw β (signHist G {i}) T = ∑ j, psiSingle signLaw β (signHist G {i}) T j

```

* **`EMA.dataset_memory_lower_sharp`** (sharpness of 1/N lower bound) — [EMA/Generalization/DatasetSharpness.lean#L235](https://www.google.com/search?q=EMA/Generalization/DatasetSharpness.lean%23L235)

```
theorem dataset_memory_lower_sharp [NeZero N] {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {T : ℕ}
    (hT : 1 ≤ T) {G : ℝ} (hG : 0 < G) :
    (∀ t S, |signHist G (univ : Finset (Fin N)) (t + 1) S
      - signHist G (univ : Finset (Fin N)) t S| ≤ G) ∧
    0 < varReduction signLaw β (signHist G (univ : Finset (Fin N))) T ∧
    (N : ℝ)⁻¹ * ∑ i, psiSingle signLaw β (signHist G (univ : Finset (Fin N))) T i
      = varReduction signLaw β (signHist G (univ : Finset (Fin N))) T

```

* **`EMA.dataset_memory_order_sharp`** (sharpness of 1/k lower bound) — [EMA/Generalization/DatasetSharpness.lean#L250](https://www.google.com/search?q=EMA/Generalization/DatasetSharpness.lean%23L250)

```
theorem dataset_memory_order_sharp {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {T : ℕ} (hT : 1 ≤ T)
    {G : ℝ} (hG : 0 < G) {k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    ∃ J : Finset (Fin N), J.card = k ∧
      (∀ t ≤ T, ∃ f : Finset (Fin N) → (Fin N → Bool) → ℝ,
        (∀ A, MemLp (f A) 2 (dataLaw signLaw N)) ∧
        (∀ A, ∀ s s' : Fin N → Bool, (∀ j ∈ A, s j = s' j) → f A s = f A s') ∧
        ∀ S, signHist G J t S = ∑ A ∈ univ.filter (fun A : Finset (Fin N) => A.card ≤ k), f A S) ∧
      (∀ t S, |signHist G J (t + 1) S - signHist G J t S| ≤ G) ∧
      0 < varReduction signLaw β (signHist G J) T ∧
      (k : ℝ)⁻¹ * ∑ i, psiSingle signLaw β (signHist G J) T i
        = varReduction signLaw β (signHist G J) T

```

**Correspondence Note:** All three sharpness witnesses are realized by explicit binary-sign trajectories with bounded increments.

### 15. Theorem D.6 (Finite-sample generalization from retained exposure)

**Paper Statement**

For $S \sim P^N$, $0 \le \ell \le B$, $A$-Lipschitz loss, and data-independent uniform schedule $J(\theta) \sim \operatorname{Unif}([N])^n$:

1. Eq. (D.91): With joint probability $\ge 1-\delta-\eta$, $|\mathcal{L}_P - \mathcal{L}_S| \le 84 A p_\delta \sqrt{(\sum a_s)^2/N^2 + c_\eta^2\sum a_s^2 / N} + B\sqrt{p_\delta/N} + 2 B p_\delta / N$;

2. Eqs. (D.103) & (D.92): For projected minibatch SGD ($\lambda$-strongly monotone, $L$-smooth, $G$-bounded, $\alpha \le \lambda/L^2$), gives both the finite-horizon bound (constant `168`) and the explicit rate (constant `336`) with probability $\ge 1-\delta-\eta$;

3. Expected gap: $|\mathbb{E}[\mathcal{L}_P(\tilde{w}_T) - \mathcal{L}_S(\tilde{w}_T)]| \le \frac{2 A \alpha G}{N}\sum_{k<T} h_k$.

**Lean 4 Declarations (Verbatim)**

* **`EMA.exposure_joint_bound_of_concentration`** (EMA library: Eq. D.91 parametric on StabilityConcentration) — [EMA/Generalization/ExposureHighProbability.lean#L172](https://www.google.com/search?q=EMA/Generalization/ExposureHighProbability.lean%23L172)

```
theorem exposure_joint_bound_of_concentration [NeZero N] {Θ 𝒵 E : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝒵] [NormedAddCommGroup E] [MeasurableSpace E]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (P : Measure 𝒵) [IsProbabilityMeasure P]
    (hcor : StabilityConcentration P N)
    (out : Θ → (Fin N → 𝒵) → E) (hout : Measurable (Function.uncurry out))
    (ℓ : E → 𝒵 → ℝ) (hℓm : Measurable (Function.uncurry ℓ)) {K : Set E}
    (hK : ∀ θ S, out θ S ∈ K) {A B : ℝ} (hA : 0 ≤ A)
    (hℓB : ∀ z, ∀ w ∈ K, 0 ≤ ℓ w z ∧ ℓ w z ≤ B)
    (hLip : ∀ z, ∀ w ∈ K, ∀ v ∈ K, |ℓ w z - ℓ v z| ≤ A * ‖w - v‖)
    (a : Fin n → ℝ) (ha : ∀ s, 0 ≤ a s) (J : Θ → Fin n → Fin N) (hJm : Measurable J)
    (hJ : Q.map J = unifPi n N)
    (hstab : ∀ θ (i : Fin N) (S S' : Fin N → 𝒵), (∀ j, j ≠ i → S j = S' j) →
      ‖out θ S - out θ S'‖ ≤ exposureVec a (J θ) i)
    {δ η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η) (hη1 : η < 1) :
    1 - δ - η ≤ (Q.prod (Measure.pi fun _ : Fin N => P)).real
      {p | |popRisk P ℓ (out p.1 p.2) - empRisk ℓ p.2 (out p.1 p.2)|
        ≤ 84 * A * pDelta δ * √((∑ s, a s) ^ 2 / N ^ 2 + cEta N η ^ 2 / N * ∑ s, a s ^ 2)
          + B * √(pDelta δ / N) + 2 * B * pDelta δ / N}

```

* **`EMA.explicit_minibatch_rate_of_concentration`** (EMA library: Eqs. D.103 & D.92 parametric on StabilityConcentration) — [EMA/Generalization/ExposureHighProbability.lean#L436](https://www.google.com/search?q=EMA/Generalization/ExposureHighProbability.lean%23L436)

```
theorem explicit_minibatch_rate_of_concentration [NeZero N] {Θ 𝒵 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝒵] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (P : Measure 𝒵) [IsProbabilityMeasure P]
    (hcor : StabilityConcentration P N)
    {W : Set E} (hne : W.Nonempty) (hcl : IsClosed W) (hcv : Convex ℝ W)
    (grad : E → 𝒵 → E) (hgradm : Measurable fun q : E × 𝒵 => grad q.1 q.2)
    {G L lam α β : ℝ} {b : ℕ} (hb : 0 < b) (hlam : 0 < lam) (hlamL : lam ≤ L) (hα : 0 < α)
    (hαL : α ≤ lam / L ^ 2) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hG : ∀ z, ∀ w ∈ W, ‖grad w z‖ ≤ G)
    (hLipg : ∀ z, ∀ w ∈ W, ∀ v ∈ W, ‖grad w z - grad v z‖ ≤ L * ‖w - v‖)
    (hmono : ∀ z, ∀ w ∈ W, ∀ v ∈ W, lam * ‖w - v‖ ^ 2 ≤ ⟪grad w z - grad v z, w - v⟫)
    (w₀ : Θ → E) (hw₀m : Measurable w₀) (hw₀ : ∀ θ, w₀ θ ∈ W)
    (sched : Θ → ℕ → Fin b → Fin N) (hsched : ∀ t l, Measurable fun θ => sched θ t l)
    (ℓ : E → 𝒵 → ℝ) (hℓm : Measurable fun q : E × 𝒵 => ℓ q.1 q.2) {A B : ℝ}
    (hℓB : ∀ z, ∀ w ∈ W, 0 ≤ ℓ w z ∧ ℓ w z ≤ B) (hA : 0 ≤ A)
    (hLip : ∀ z, ∀ x ∈ W, ∀ y ∈ W, |ℓ x z - ℓ y z| ≤ A * ‖x - y‖) (T : ℕ)
    (hunif : Q.map (fun θ => batchOrder (T := T) (sched θ)) = unifPi (T * b) N)
    {δ η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η) (hη1 : η < 1) :
    1 - δ - η ≤ (Q.prod (Measure.pi fun _ : Fin N => P)).real
      {p | |popRisk P ℓ (ema β (psgd W grad α (w₀ p.1) (sched p.1) p.2) T)
            - empRisk ℓ p.2 (ema β (psgd W grad α (w₀ p.1) (sched p.1) p.2) T)|
        ≤ 168 * A * α * G * pDelta δ
            * √((∑ k ∈ range T,
                  responseKernel β (√(1 - 2 * α * lam + α ^ 2 * L ^ 2)) k) ^ 2 / N ^ 2
              + cEta N η ^ 2 * (∑ k ∈ range T,
                  responseKernel β (√(1 - 2 * α * lam + α ^ 2 * L ^ 2)) k ^ 2) / (N * b))
          + B * √(pDelta δ / N) + 2 * B * pDelta δ / N} ∧
    1 - δ - η ≤ (Q.prod (Measure.pi fun _ : Fin N => P)).real
      {p | |popRisk P ℓ (ema β (psgd W grad α (w₀ p.1) (sched p.1) p.2) T)
            - empRisk ℓ p.2 (ema β (psgd W grad α (w₀ p.1) (sched p.1) p.2) T)|
        ≤ 336 * A * G * pDelta δ / lam
            * √(1 / N ^ 2 + min (α * lam) (1 - β) / (N * b) * (1 + √(Real.log (1 / η))) ^ 2)
          + B * √(pDelta δ / N) + 2 * B * pDelta δ / N}

```

* **`EMA.exposure_expected_gap`** (EMA library: expected gap bound) — [EMA/Generalization/ExposureExpectation.lean#L59](https://www.google.com/search?q=EMA/Generalization/ExposureExpectation.lean%23L59)

```
theorem exposure_expected_gap [NeZero N] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (P : Measure 𝒵) [IsProbabilityMeasure P]
    {W : Set E} (hne : W.Nonempty) (hcl : IsClosed W) (hcv : Convex ℝ W)
    (grad : E → 𝒵 → E) (hgradm : Measurable fun q : E × 𝒵 => grad q.1 q.2)
    {G L lam α β : ℝ} (hb : 0 < b) (hα : 0 ≤ α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hG : ∀ z, ∀ w ∈ W, ‖grad w z‖ ≤ G)
    (hLipg : ∀ z, ∀ w ∈ W, ∀ v ∈ W, ‖grad w z - grad v z‖ ≤ L * ‖w - v‖)
    (hmono : ∀ z, ∀ w ∈ W, ∀ v ∈ W, lam * ‖w - v‖ ^ 2 ≤ ⟪grad w z - grad v z, w - v⟫)
    (w₀ : Θ → E) (hw₀m : Measurable w₀) (hw₀ : ∀ θ, w₀ θ ∈ W)
    (sched : Θ → ℕ → Fin b → Fin N) (hsched : ∀ t l, Measurable fun θ => sched θ t l)
    (ℓ : E → 𝒵 → ℝ) (hℓm : Measurable fun q : E × 𝒵 => ℓ q.1 q.2) {A B : ℝ}
    (hℓB : ∀ z, ∀ w ∈ W, 0 ≤ ℓ w z ∧ ℓ w z ≤ B) (hA : 0 ≤ A)
    (hLip : ∀ z, ∀ x ∈ W, ∀ y ∈ W, |ℓ x z - ℓ y z| ≤ A * ‖x - y‖) (T : ℕ) :
    |∫ ω, (popRisk P ℓ (ema β (psgd W grad α (w₀ ω.1) (sched ω.1) ω.2.1) T)
        - empRisk ℓ ω.2.1 (ema β (psgd W grad α (w₀ ω.1) (sched ω.1) ω.2.1) T))
        ∂(coupled Q P N)|
      ≤ 2 * A * α * G * (∑ k ∈ range T,
          responseKernel β (√(1 - 2 * α * lam + α ^ 2 * L ^ 2)) k) / N

```

* **`EMA.stabilityConcentration_holds`** (External/NguyenCung2026: unconditional proof of cited Corollary 6) — [External/NguyenCung2026/Corollary6.lean#L472](https://www.google.com/search?q=External/NguyenCung2026/Corollary6.lean%23L472)

```
theorem stabilityConcentration_holds (P : Measure 𝒵) [IsProbabilityMeasure P] [NeZero N] :
    StabilityConcentration P N

```

* **`EMA.exposure_joint_bound`** (External/NguyenCung2026: unconditional instantiation of Eq. D.91) — [External/NguyenCung2026/Corollary6.lean#L644](https://www.google.com/search?q=External/NguyenCung2026/Corollary6.lean%23L644)

```
theorem exposure_joint_bound [NeZero N] {n : ℕ} {Θ E : Type*} [MeasurableSpace Θ]
    [NormedAddCommGroup E] [MeasurableSpace E]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (P : Measure 𝒵) [IsProbabilityMeasure P]
    (out : Θ → (Fin N → 𝒵) → E) (hout : Measurable (Function.uncurry out))
    (ℓ : E → 𝒵 → ℝ) (hℓm : Measurable (Function.uncurry ℓ)) {K : Set E}
    (hK : ∀ θ S, out θ S ∈ K) {A B : ℝ} (hA : 0 ≤ A)
    (hℓB : ∀ z, ∀ w ∈ K, 0 ≤ ℓ w z ∧ ℓ w z ≤ B)
    (hLip : ∀ z, ∀ w ∈ K, ∀ v ∈ K, |ℓ w z - ℓ v z| ≤ A * ‖w - v‖)
    (a : Fin n → ℝ) (ha : ∀ s, 0 ≤ a s) (J : Θ → Fin n → Fin N) (hJm : Measurable J)
    (hJ : Q.map J = unifPi n N)
    (hstab : ∀ θ (i : Fin N) (S S' : Fin N → 𝒵), (∀ j, j ≠ i → S j = S' j) →
      ‖out θ S - out θ S'‖ ≤ exposureVec a (J θ) i)
    {δ η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η) (hη1 : η < 1) :
    1 - δ - η ≤ (Q.prod (Measure.pi fun _ : Fin N => P)).real
      {p | |popRisk P ℓ (out p.1 p.2) - empRisk ℓ p.2 (out p.1 p.2)|
        ≤ 84 * A * pDelta δ * √((∑ s, a s) ^ 2 / N ^ 2 + cEta N η ^ 2 / N * ∑ s, a s ^ 2)
          + B * √(pDelta δ / N) + 2 * B * pDelta δ / N}

```

* **`EMA.explicit_minibatch_rate`** (External/NguyenCung2026: unconditional instantiation of Eqs. D.103 & D.92) — [External/NguyenCung2026/Corollary6.lean#L669](https://www.google.com/search?q=External/NguyenCung2026/Corollary6.lean%23L669)

```
theorem explicit_minibatch_rate [NeZero N] {Θ : Type*} [MeasurableSpace Θ]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (P : Measure 𝒵) [IsProbabilityMeasure P]
    {W : Set E} (hne : W.Nonempty) (hcl : IsClosed W) (hcv : Convex ℝ W)
    (grad : E → 𝒵 → E) (hgradm : Measurable fun q : E × 𝒵 => grad q.1 q.2)
    {G L lam α β : ℝ} {b : ℕ} (hb : 0 < b) (hlam : 0 < lam) (hlamL : lam ≤ L) (hα : 0 < α)
    (hαL : α ≤ lam / L ^ 2) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hG : ∀ z, ∀ w ∈ W, ‖grad w z‖ ≤ G)
    (hLipg : ∀ z, ∀ w ∈ W, ∀ v ∈ W, ‖grad w z - grad v z‖ ≤ L * ‖w - v‖)
    (hmono : ∀ z, ∀ w ∈ W, ∀ v ∈ W, lam * ‖w - v‖ ^ 2 ≤ ⟪grad w z - grad v z, w - v⟫)
    (w₀ : Θ → E) (hw₀m : Measurable w₀) (hw₀ : ∀ θ, w₀ θ ∈ W)
    (sched : Θ → ℕ → Fin b → Fin N) (hsched : ∀ t l, Measurable fun θ => sched θ t l)
    (ℓ : E → 𝒵 → ℝ) (hℓm : Measurable fun q : E × 𝒵 => ℓ q.1 q.2) {A B : ℝ}
    (hℓB : ∀ z, ∀ w ∈ W, 0 ≤ ℓ w z ∧ ℓ w z ≤ B) (hA : 0 ≤ A)
    (hLip : ∀ z, ∀ x ∈ W, ∀ y ∈ W, |ℓ x z - ℓ y z| ≤ A * ‖x - y‖) (T : ℕ)
    (hunif : Q.map (fun θ => batchOrder (T := T) (sched θ)) = unifPi (T * b) N)
    {δ η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η) (hη1 : η < 1) :
    1 - δ - η ≤ (Q.prod (Measure.pi fun _ : Fin N => P)).real
      {p | |popRisk P ℓ (ema β (psgd W grad α (w₀ p.1) (sched p.1) p.2) T)
            - empRisk ℓ p.2 (ema β (psgd W grad α (w₀ p.1) (sched p.1) p.2) T)|
        ≤ 168 * A * α * G * pDelta δ
            * √((∑ k ∈ range T,
                  responseKernel β (√(1 - 2 * α * lam + α ^ 2 * L ^ 2)) k) ^ 2 / N ^ 2
              + cEta N η ^ 2 * (∑ k ∈ range T,
                  responseKernel β (√(1 - 2 * α * lam + α ^ 2 * L ^ 2)) k ^ 2) / (N * b))
          + B * √(pDelta δ / N) + 2 * B * pDelta δ / N} ∧
    1 - δ - η ≤ (Q.prod (Measure.pi fun _ : Fin N => P)).real
      {p | |popRisk P ℓ (ema β (psgd W grad α (w₀ p.1) (sched p.1) p.2) T)
            - empRisk ℓ p.2 (ema β (psgd W grad α (w₀ p.1) (sched p.1) p.2) T)|
        ≤ 336 * A * G * pDelta δ / lam
            * √(1 / N ^ 2 + min (α * lam) (1 - β) / (N * b) * (1 + √(Real.log (1 / η))) ^ 2)
          + B * √(pDelta δ / N) + 2 * B * pDelta δ / N}

```

**Correspondence Note:** Our paper's `EMA/` library proves the high-probability bounds parametrically given `StabilityConcentration P N`; the separate `External/NguyenCung2026/` library discharges `StabilityConcentration P N` unconditionally from scratch.

### 16. Theorem D.7 (Finite-sample transfer of the signed generalization gap)

**Paper Statement**

Under projected minibatch SGD on a closed convex set $W$ of diameter $D$ with individual-sample gradient conditional variance $\le \sigma^2$ and conditional-mean update $L^2$ norm $\le U$ ($U = G$ is always admissible):

1. Eq. (D.105): Historical potential bound on $\max\{\mathbb{E}[c_T], \mathbb{E}[c_{T,i}]\}$;

2. Eq. (D.106): Second-order signed generalization gap transfer bound;

3. Eq. (D.107): First-order signed generalization gap transfer bound (requiring no uniform-schedule variance assumption).

**Lean 4 Declarations (Verbatim)**

* **`EMA.signed_gap_history`** (Eq. D.105) — [EMA/Generalization/SignedGapHistory.lean#L723](https://www.google.com/search?q=EMA/Generalization/SignedGapHistory.lean%23L723)

```
theorem signed_gap_history [NeZero N] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (P : Measure 𝒵) [IsProbabilityMeasure P]
    {W : Set E} (hne : W.Nonempty) (hcl : IsClosed W) (hcv : Convex ℝ W)
    (grad : E → 𝒵 → E) (hgradm : Measurable fun q : E × 𝒵 => grad q.1 q.2)
    {G α β D σ U : ℝ} (hb : 0 < b) (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hG : ∀ z, ∀ w ∈ W, ‖grad w z‖ ≤ G) (hD : ∀ x ∈ W, ∀ y ∈ W, ‖x - y‖ ≤ D)
    (w₀ : Θ → E) (hw₀m : Measurable w₀) (hw₀ : ∀ θ, w₀ θ ∈ W)
    (sched : Θ → ℕ → Fin b → Fin N) (hsched : ∀ t l, Measurable fun θ => sched θ t l)
    (hlaw : SchedUniform Q w₀ sched)
    (hσ : ∀ t, ∀ᵐ ω ∂(coupled Q P N), (N : ℝ)⁻¹ * ∑ k,
      ‖grad (psgd W grad α (w₀ ω.1) (sched ω.1) ω.2.1 t) (ω.2.1 k)
        - empGrad grad ω.2.1 (psgd W grad α (w₀ ω.1) (sched ω.1) ω.2.1 t)‖ ^ 2 ≤ σ ^ 2)
    (hσi : ∀ (i : Fin N) t, ∀ᵐ ω ∂(coupled Q P N), (N : ℝ)⁻¹ * ∑ k,
      ‖grad (psgd W grad α (w₀ ω.1) (sched ω.1) (replaced i ω) t) (replaced i ω k)
        - empGrad grad (replaced i ω) (psgd W grad α (w₀ ω.1) (sched ω.1) (replaced i ω) t)‖ ^ 2
          ≤ σ ^ 2)
    (hU : ∀ t, √(∫ ω, ‖(coupled Q P N)[psgdUpd W grad α w₀ sched (fun d => d.1) t |
        schedFiltration (D := (Fin N → 𝒵) × (Fin N → 𝒵)) w₀ sched hw₀m hsched t] ω‖ ^ 2
          ∂(coupled Q P N)) ≤ U)
    (hUi : ∀ (i : Fin N) t, √(∫ ω, ‖(coupled Q P N)[psgdUpd W grad α w₀ sched
        (fun d => Function.update d.1 i (d.2 i)) t |
        schedFiltration (D := (Fin N → 𝒵) × (Fin N → 𝒵)) w₀ sched hw₀m hsched t] ω‖ ^ 2
          ∂(coupled Q P N)) ≤ U)
    (T : ℕ) (i : Fin N) :
    max (∫ ω, histMin β (psgd W grad α (w₀ ω.1) (sched ω.1) ω.2.1) T ∂(coupled Q P N))
        (∫ ω, histMin β (psgd W grad α (w₀ ω.1) (sched ω.1) (replaced i ω)) T ∂(coupled Q P N))
      ≤ min (β * D ^ 2 * (1 - β ^ (2 * T)) / (2 * (1 + β)))
          (α ^ 2 * β / 2 * (U * √((1 - β ^ T) * (1 + β ^ (T + 1)) - 2 * T * (1 - β) * β ^ T)
              / (1 - β)
            + √((1 - β ^ T) * (1 - β ^ (T + 1)) / (1 - β ^ 2) * min (G ^ 2) (σ ^ 2 / b))) ^ 2)

```

* **`EMA.signed_gap_final`** (Eq. D.106) — [EMA/Generalization/SignedGapFinal.lean#L360](https://www.google.com/search?q=EMA/Generalization/SignedGapFinal.lean%23L360)

```
theorem signed_gap_final [NeZero N] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (P : Measure 𝒵) [IsProbabilityMeasure P]
    {W : Set E} (hne : W.Nonempty) (hcl : IsClosed W) (hcv : Convex ℝ W)
    (grad : E → 𝒵 → E) (hgradm : Measurable fun q : E × 𝒵 => grad q.1 q.2)
    {G L lam α β D σ U : ℝ} (hb : 0 < b) (hlam : 0 < lam) (hlamL : lam ≤ L) (hα : 0 < α)
    (hαL : α ≤ lam / L ^ 2) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hG : ∀ z, ∀ w ∈ W, ‖grad w z‖ ≤ G)
    (hLipg : ∀ z, ∀ w ∈ W, ∀ v ∈ W, ‖grad w z - grad v z‖ ≤ L * ‖w - v‖)
    (hmono : ∀ z, ∀ w ∈ W, ∀ v ∈ W, lam * ‖w - v‖ ^ 2 ≤ ⟪grad w z - grad v z, w - v⟫)
    (hD : ∀ x ∈ W, ∀ y ∈ W, ‖x - y‖ ≤ D)
    (w₀ : Θ → E) (hw₀m : Measurable w₀) (hw₀ : ∀ θ, w₀ θ ∈ W)
    (sched : Θ → ℕ → Fin b → Fin N) (hsched : ∀ t l, Measurable fun θ => sched θ t l)
    (hlaw : SchedUniform Q w₀ sched)
    (hσ : ∀ t, ∀ᵐ ω ∂(coupled Q P N), (N : ℝ)⁻¹ * ∑ k,
      ‖grad (psgd W grad α (w₀ ω.1) (sched ω.1) ω.2.1 t) (ω.2.1 k)
        - empGrad grad ω.2.1 (psgd W grad α (w₀ ω.1) (sched ω.1) ω.2.1 t)‖ ^ 2 ≤ σ ^ 2)
    (hσi : ∀ (i : Fin N) t, ∀ᵐ ω ∂(coupled Q P N), (N : ℝ)⁻¹ * ∑ k,
      ‖grad (psgd W grad α (w₀ ω.1) (sched ω.1) (replaced i ω) t) (replaced i ω k)
        - empGrad grad (replaced i ω) (psgd W grad α (w₀ ω.1) (sched ω.1) (replaced i ω) t)‖ ^ 2
          ≤ σ ^ 2)
    (ℓ : E → 𝒵 → ℝ) (hℓm : Measurable fun q : E × 𝒵 => ℓ q.1 q.2) {B : ℝ}
    (hℓB : ∀ z, ∀ w ∈ W, 0 ≤ ℓ w z ∧ ℓ w z ≤ B)
    (hderiv : ∀ z, ∀ x ∈ W, HasFDerivWithinAt (fun w => ℓ w z) (innerSL ℝ (grad x z)) W x)
    (hU : ∀ t, √(∫ ω, ‖(coupled Q P N)[psgdUpd W grad α w₀ sched (fun d => d.1) t |
        schedFiltration (D := (Fin N → 𝒵) × (Fin N → 𝒵)) w₀ sched hw₀m hsched t] ω‖ ^ 2
          ∂(coupled Q P N)) ≤ U)
    (hUi : ∀ (i : Fin N) t, √(∫ ω, ‖(coupled Q P N)[psgdUpd W grad α w₀ sched
        (fun d => Function.update d.1 i (d.2 i)) t |
        schedFiltration (D := (Fin N → 𝒵) × (Fin N → 𝒵)) w₀ sched hw₀m hsched t] ω‖ ^ 2
          ∂(coupled Q P N)) ≤ U)
    (T : ℕ) :
    |∫ ω, (popRisk P ℓ (ema β (psgd W grad α (w₀ ω.1) (sched ω.1) ω.2.1) T)
        - empRisk ℓ ω.2.1 (ema β (psgd W grad α (w₀ ω.1) (sched ω.1) ω.2.1) T)) ∂(coupled Q P N)
      - ∑ t ∈ range (T + 1), weight β T t * ∫ ω, (popRisk P ℓ (psgd W grad α (w₀ ω.1) (sched ω.1) ω.2.1 t)
        - empRisk ℓ ω.2.1 (psgd W grad α (w₀ ω.1) (sched ω.1) ω.2.1 t)) ∂(coupled Q P N)|
      ≤ 2 * L * α * G * √β
          * min (D * √((1 - β ^ (2 * T)) / (1 + β)))
              (α * (U * √((1 - β ^ T) * (1 + β ^ (T + 1)) - 2 * T * (1 - β) * β ^ T) / (1 - β)
                + √((1 - β ^ T) * (1 - β ^ (T + 1)) / (1 - β ^ 2) * min (G ^ 2) (σ ^ 2 / b))))
          * √((1 - 2 * rhoT β (√(1 - 2 * α * lam + α ^ 2 * L ^ 2)) T
                + rhoT β ((√(1 - 2 * α * lam + α ^ 2 * L ^ 2)) ^ 2) T)
              / (N ^ 2 * (1 - √(1 - 2 * α * lam + α ^ 2 * L ^ 2)) ^ 2)
            + (1 - 1 / (N : ℝ)) * (1 - rhoT β ((√(1 - 2 * α * lam + α ^ 2 * L ^ 2)) ^ 2) T)
              / (b * N * (1 - (√(1 - 2 * α * lam + α ^ 2 * L ^ 2)) ^ 2)))

```

* **`EMA.explicit_signed_gap_first`** (Eq. D.107) — [EMA/Generalization/SignedGapFirst.lean#L411](https://www.google.com/search?q=EMA/Generalization/SignedGapFirst.lean%23L411)

```
theorem explicit_signed_gap_first [NeZero N] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (P : Measure 𝒵) [IsProbabilityMeasure P]
    {W : Set E} (hne : W.Nonempty) (hcl : IsClosed W) (hcv : Convex ℝ W)
    (grad : E → 𝒵 → E) (hgradm : Measurable fun q : E × 𝒵 => grad q.1 q.2)
    {G L lam α β D : ℝ} (hb : 0 < b) (hlam : 0 < lam) (hlamL : lam ≤ L) (hα : 0 < α)
    (hαL : α ≤ lam / L ^ 2) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hG : ∀ z, ∀ w ∈ W, ‖grad w z‖ ≤ G)
    (hLipg : ∀ z, ∀ w ∈ W, ∀ v ∈ W, ‖grad w z - grad v z‖ ≤ L * ‖w - v‖)
    (hmono : ∀ z, ∀ w ∈ W, ∀ v ∈ W, lam * ‖w - v‖ ^ 2 ≤ ⟪grad w z - grad v z, w - v⟫)
    (hD : ∀ x ∈ W, ∀ y ∈ W, ‖x - y‖ ≤ D)
    (w₀ : Θ → E) (hw₀m : Measurable w₀) (hw₀ : ∀ θ, w₀ θ ∈ W)
    (sched : Θ → ℕ → Fin b → Fin N) (hsched : ∀ t l, Measurable fun θ => sched θ t l)
    (ℓ : E → 𝒵 → ℝ) (hℓm : Measurable fun q : E × 𝒵 => ℓ q.1 q.2) {B : ℝ}
    (hℓB : ∀ z, ∀ w ∈ W, 0 ≤ ℓ w z ∧ ℓ w z ≤ B)
    (hderiv : ∀ z, ∀ x ∈ W, HasFDerivWithinAt (fun w => ℓ w z) (innerSL ℝ (grad x z)) W x)
    (T : ℕ) :
    |∫ ω, (popRisk P ℓ (ema β (psgd W grad α (w₀ ω.1) (sched ω.1) ω.2.1) T)
        - empRisk ℓ ω.2.1 (ema β (psgd W grad α (w₀ ω.1) (sched ω.1) ω.2.1) T)) ∂(coupled Q P N)
      - ∑ t ∈ range (T + 1), weight β T t * ∫ ω, (popRisk P ℓ (psgd W grad α (w₀ ω.1) (sched ω.1) ω.2.1 t)
        - empRisk ℓ ω.2.1 (psgd W grad α (w₀ ω.1) (sched ω.1) ω.2.1 t)) ∂(coupled Q P N)|
      ≤ 2 * L * α * G / (N * (1 - √(1 - 2 * α * lam + α ^ 2 * L ^ 2)))
          * min D (2 * α * G * β * (1 - β ^ T) * (1 - β ^ (T + 1)) / (1 - β ^ 2))

```

**Correspondence Note:** Lean explicitly includes the variance/mean hypotheses on both the original trajectory `S` (`hσ`, `hU`) and the replaced trajectory `S^{(i)}` (`hσi`, `hUi`), as required to bound $\mathbb{E}[c_{T,i}]$. Admissibility of $U = G$ is proved in `EMA.psgd_condMean_le`.

## Appendix E

### 17. Lemma E.1 (Weighted covariance identities)

**Paper Statement**

For $\sum_{i \in s} p_i = 1$ and $\bar{x} = \sum_{i \in s} p_i x_i$:

$$
\sum_{i \in s} p_i(x_i-z)(x_i-z)^\top - (\bar{x}-z)(\bar{x}-z)^\top = \sum_{i \in s} p_i(x_i-\bar{x})(x_i-\bar{x})^\top = \frac{1}{2}\sum_{i,j \in s} p_i p_j (x_i-x_j)(x_i-x_j)^\top.
$$

**Lean 4 Declarations (Verbatim)**

* **`EMA.weighted_covariance`** (operator form) — [EMA/Auxiliary/WeightedMoments.lean#L100](https://www.google.com/search?q=EMA/Auxiliary/WeightedMoments.lean%23L100)

```
theorem weighted_covariance (hp : ∑ i ∈ s, p i = 1) (z : E) :
    (∑ i ∈ s, p i • outer (x i - z) - outer ((∑ i ∈ s, p i • x i) - z)
      = ∑ i ∈ s, p i • outer (x i - ∑ j ∈ s, p j • x j)) ∧
    (∑ i ∈ s, p i • outer (x i - ∑ j ∈ s, p j • x j)
      = (1 / 2 : ℝ) • ∑ i ∈ s, ∑ j ∈ s, (p i * p j) • outer (x i - x j))

```

* **`EMA.weighted_covariance_matrix`** (literal ℝ^{d×d} matrix form) — [EMA/Auxiliary/WeightedMomentsMatrix.lean#L22](https://www.google.com/search?q=EMA/Auxiliary/WeightedMomentsMatrix.lean%23L22)

```
theorem weighted_covariance_matrix (s : Finset ι) (p : ι → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (hp : ∑ i ∈ s, p i = 1) (z : EuclideanSpace ℝ (Fin d)) :
    (∑ i ∈ s, p i • Matrix.vecMulVec (⇑(x i - z)) (⇑(x i - z))
        - Matrix.vecMulVec (⇑((∑ i ∈ s, p i • x i) - z)) (⇑((∑ i ∈ s, p i • x i) - z))
      = ∑ i ∈ s, p i • Matrix.vecMulVec (⇑(x i - ∑ j ∈ s, p j • x j))
          (⇑(x i - ∑ j ∈ s, p j • x j))) ∧
    (∑ i ∈ s, p i • Matrix.vecMulVec (⇑(x i - ∑ j ∈ s, p j • x j))
          (⇑(x i - ∑ j ∈ s, p j • x j))
      = (1 / 2 : ℝ) • ∑ i ∈ s, ∑ j ∈ s,
          (p i * p j) • Matrix.vecMulVec (⇑(x i - x j)) (⇑(x i - x j)))

```

**Correspondence Note:** Holds algebraically for any real weights summing to $1$ (no nonnegativity needed).

### 18. Lemma E.2 (Conditional second moments)

**Paper Statement**

For a sub-$\sigma$-algebra $\mathcal{G} \subseteq \mathcal{F}$ and $\mathcal{G}$-measurable $y$:

1. $\mathbb{E}[\|x - y\|^2 \mid \mathcal{G}] = \|\mathbb{E}[x\mid\mathcal{G}] - y\|^2 + \mathbb{E}[\|x - \mathbb{E}[x\mid\mathcal{G}]\|^2 \mid \mathcal{G}]$ a.s.;

2. $\mathbb{E}\big\|\sum_{t=0}^T q_t X_t - y\big\|^2 = \mathbb{E}\big\|\sum_{t=0}^T q_t\mathbb{E}[X_t\mid\mathcal{G}] - y\big\|^2 + \sum_{s,t=0}^T q_s q_t \mathbb{E}\langle X_s - \mathbb{E}[X_s\mid\mathcal{G}], X_t - \mathbb{E}[X_t\mid\mathcal{G}]\rangle$.

**Lean 4 Declarations (Verbatim)**

* **`EMA.conditional_second_moments`** — [EMA/Auxiliary/ConditionalMoments.lean#L283](https://www.google.com/search?q=EMA/Auxiliary/ConditionalMoments.lean%23L283)

```
theorem conditional_second_moments [IsFiniteMeasure μ] (hm : m ≤ m₀) :
    (∀ x y : Ω → E, MemLp x 2 μ → MemLp y 2 μ → StronglyMeasurable[m] y →
      μ[fun ω => ‖x ω - y ω‖ ^ 2 | m] =ᵐ[μ]
        fun ω => ‖μ[x | m] ω - y ω‖ ^ 2 + μ[fun ω => ‖x ω - μ[x | m] ω‖ ^ 2 | m] ω) ∧
    (∀ (X : ℕ → Ω → E) (q : ℕ → ℝ) (T : ℕ) (y : Ω → E), (∀ t ≤ T, MemLp (X t) 2 μ) →
      MemLp y 2 μ → StronglyMeasurable[m] y →
      ∫ ω, ‖∑ t ∈ range (T + 1), q t • X t ω - y ω‖ ^ 2 ∂μ
        = ∫ ω, ‖∑ t ∈ range (T + 1), q t • μ[X t | m] ω - y ω‖ ^ 2 ∂μ
          + ∑ s ∈ range (T + 1), ∑ t ∈ range (T + 1),
              q s * q t * ∫ ω, ⟪X s ω - μ[X s | m] ω, X t ω - μ[X t | m] ω⟫ ∂μ)

```

**Correspondence Note:** Holds on any finite measure space for square-integrable Hilbert-space-valued random variables.

### 19. Lemma E.3 (Martingale moments and maximal concentration)

**Paper Statement**

For a square-integrable Hilbert-space martingale $(n_j)_{j=0}^T$ with $n_0 = 0$ a.s.:

1. $\mathbb{E}\|n_T\|^2 = \sum_{j=0}^{T-1}\mathbb{E}\|n_{j+1} - n_j\|^2$;

2. If $\sum_{j=1}^T \|n_j - n_{j-1}\|_\infty^2 \le b^2$ ($b > 0$), then for all $r \ge 0$, $\mathbb{P}(\max_{0 \le j \le T}\|n_j\| \ge r) \le 2\exp(-r^2/(2b^2))$.

**Lean 4 Declarations (Verbatim)**

* **`EMA.martingale_moments`** — [EMA/Auxiliary/MartingaleConcentration.lean#L324](https://www.google.com/search?q=EMA/Auxiliary/MartingaleConcentration.lean%23L324)

```
theorem martingale_moments [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀) {n : ℕ → Ω → E} {T : ℕ}
    (hadapt : ∀ j ≤ T, StronglyMeasurable[ℱ j] (n j))
    (hmart : ∀ i j, i ≤ j → j ≤ T → μ[n j | ℱ i] =ᵐ[μ] n i) (h0 : n 0 =ᵐ[μ] 0)
    (hT : MemLp (n T) 2 μ) :
    ∫ ω, ‖n T ω‖ ^ 2 ∂μ = ∑ j ∈ range T, ∫ ω, ‖n (j + 1) ω - n j ω‖ ^ 2 ∂μ ∧
    ∀ b : ℝ, 0 < b →
      ∑ j ∈ Icc 1 T, eLpNorm (fun ω => n j ω - n (j - 1) ω) ∞ μ ^ 2 ≤ ENNReal.ofReal (b ^ 2) →
      ∀ r : ℝ, 0 ≤ r →
        μ {ω | r ≤ (range (T + 1)).sup' nonempty_range_add_one (fun j => ‖n j ω‖)}
          ≤ ENNReal.ofReal (2 * exp (-(r ^ 2 / (2 * b ^ 2))))

```

**Correspondence Note:** Essential supremum norm is expressed via `eLpNorm ... ∞ μ`.

### 20. Lemma E.4 (Minibatch conditional moments)

**Paper Statement**

For $b \ge 1$ conditionally independent gradients $g^{(1)},\dots,g^{(b)}$ given $\mathcal{G}$ with common conditional mean $\text{grad}$ and conditional variance $\le \sigma^2$ a.s., the minibatch average $\bar{g} = \frac{1}{b}\sum_i g^{(i)}$ satisfies $\mathbb{E}[\bar{g} - \text{grad}\mid\mathcal{G}] = 0$ and $\mathbb{E}[\|\bar{g} - \text{grad}\|^2\mid\mathcal{G}] \le \sigma^2/b$ a.s.

**Lean 4 Declarations (Verbatim)**

* **`EMA.minibatch_moments`** (standard Borel space via iCondIndepFun) — [EMA/Auxiliary/Minibatch.lean#L185](https://www.google.com/search?q=EMA/Auxiliary/Minibatch.lean%23L185)

```
theorem minibatch_moments [StandardBorelSpace Ω] [IsFiniteMeasure μ]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hm : m ≤ m₀) {b : ℕ} (hb : 1 ≤ b) {gs : Fin b → Ω → E} (hmeas : ∀ i, Measurable (gs i))
    (hL2 : ∀ i, MemLp (gs i) 2 μ) (hind : ProbabilityTheory.iCondIndepFun m hm gs μ)
    {grad : Ω → E} (hgrad : StronglyMeasurable[m] grad) (hmean : ∀ i, μ[gs i | m] =ᵐ[μ] grad) :
    μ[fun ω => minibatch gs ω - grad ω | m] =ᵐ[μ] 0 ∧
    ∀ σ : ℝ, (∀ i, μ[fun ω => ‖gs i ω - grad ω‖ ^ 2 | m] ≤ᵐ[μ] fun _ => σ ^ 2) →
      μ[fun ω => ‖minibatch gs ω - grad ω‖ ^ 2 | m] ≤ᵐ[μ] fun _ => σ ^ 2 / b

```

* **`EMA.minibatch_moments_condLaw`** (general space via pairwise condLaw product) — [EMA/Auxiliary/Minibatch.lean#L268](https://www.google.com/search?q=EMA/Auxiliary/Minibatch.lean%23L268)

```
theorem minibatch_moments_condLaw [IsFiniteMeasure μ] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (hm : m ≤ m₀) {b : ℕ} (hb : 1 ≤ b) {gs : Fin b → Ω → E}
    (hmeas : ∀ i, Measurable (gs i)) (hL2 : ∀ i, MemLp (gs i) 2 μ)
    (hind : ∀ i j, i ≠ j → ∀ᵐ ω ∂μ, condLaw m (fun ω => (gs i ω, gs j ω)) μ ω
      = (condLaw m (gs i) μ ω).prod (condLaw m (gs j) μ ω))
    {grad : Ω → E} (hgrad : StronglyMeasurable[m] grad) (hmean : ∀ i, μ[gs i | m] =ᵐ[μ] grad) :
    μ[fun ω => minibatch gs ω - grad ω | m] =ᵐ[μ] 0 ∧
    ∀ σ : ℝ, (∀ i, μ[fun ω => ‖gs i ω - grad ω‖ ^ 2 | m] ≤ᵐ[μ] fun _ => σ ^ 2) →
      μ[fun ω => ‖minibatch gs ω - grad ω‖ ^ 2 | m] ≤ᵐ[μ] fun _ => σ ^ 2 / b

```

**Correspondence Note:** Both standard-Borel and general-space versions are provided.

### 21. Lemma E.5 (Historical covariance and quadratic potential decomposition)

**Paper Statement**

For $\beta \in (0,1)$:

1. $\Sigma_T = \frac{1-\beta}{\beta}\sum_{t=1}^T \beta^{T-t} e_t e_t^\top$;

2. For symmetric $H$, $Q_T(z;H) = \frac{1}{2}\operatorname{tr}(H\Sigma_T) + \frac{1}{2}\langle z-\tilde{w}_T, H(z-\tilde{w}_T)\rangle$;

3. If $H \succeq 0$, $\arg\min_z Q_T(z;H) = \tilde{w}_T + \ker H$ with minimum $\frac{1}{2}\operatorname{tr}(H\Sigma_T)$; if $H \not\succeq 0$, $Q_T(\cdot;H)$ is unbounded below.

**Lean 4 Declarations (Verbatim)**

* **`EMA.historical_covariance`** (operator form) — [EMA/Geometry/HistoricalCovariance.lean#L216](https://www.google.com/search?q=EMA/Geometry/HistoricalCovariance.lean%23L216)

```
theorem historical_covariance [FiniteDimensional ℝ E] {β : ℝ} (hβ0 : 0 < β) (_hβ1 : β < 1)
    (w : ℕ → E) (T : ℕ) :
    histCov β w T = ((1 - β) / β) • ∑ t ∈ Icc 1 T, β ^ (T - t) • outer (lag β w t) ∧
    (∀ H : E →L[ℝ] E, (H : E →ₗ[ℝ] E).IsSymmetric → ∀ z,
      histPot β H w T z
        = (1 / 2) * LinearMap.trace ℝ E ((H ∘L histCov β w T : E →L[ℝ] E) : E →ₗ[ℝ] E)
          + (1 / 2) * inner ℝ (z - ema β w T) (H (z - ema β w T))) ∧
    (∀ H : E →L[ℝ] E, (H : E →ₗ[ℝ] E).IsSymmetric → (∀ x, 0 ≤ inner ℝ x (H x)) →
      {z | ∀ y, histPot β H w T z ≤ histPot β H w T y}
          = {z | ∃ k, H k = 0 ∧ z = ema β w T + k} ∧
        IsLeast (Set.range (histPot β H w T))
          ((1 / 2) * LinearMap.trace ℝ E ((H ∘L histCov β w T : E →L[ℝ] E) : E →ₗ[ℝ] E))) ∧
    (∀ H : E →L[ℝ] E, (H : E →ₗ[ℝ] E).IsSymmetric → ¬ (∀ x, 0 ≤ inner ℝ x (H x)) →
      ¬ BddBelow (Set.range (histPot β H w T)))

```

* **`EMA.historical_covariance_matrix`** (literal ℝ^{d×d} matrix form) — [EMA/Geometry/MatrixPotential.lean#L82](https://www.google.com/search?q=EMA/Geometry/MatrixPotential.lean%23L82)

```
theorem historical_covariance_matrix {β : ℝ} (hβ0 : 0 < β) (_hβ1 : β < 1)
    (w : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    histCovMat β w T = ((1 - β) / β) • ∑ t ∈ Icc 1 T,
      β ^ (T - t) • Matrix.vecMulVec (⇑(lag β w t)) (⇑(lag β w t)) ∧
    (∀ H : Matrix (Fin d) (Fin d) ℝ, H.IsSymm → ∀ z,
      histPotMat β H w T z
        = (1 / 2) * (H * histCovMat β w T).trace
          + (1 / 2) * (⇑(z - ema β w T) ⬝ᵥ (H *ᵥ ⇑(z - ema β w T)))) ∧
    (∀ H : Matrix (Fin d) (Fin d) ℝ, H.IsSymm → H.PosSemidef →
      {z | ∀ y, histPotMat β H w T z ≤ histPotMat β H w T y}
          = {z | ∃ k : EuclideanSpace ℝ (Fin d), H *ᵥ ⇑k = 0 ∧ z = ema β w T + k} ∧
        IsLeast (Set.range (histPotMat β H w T)) ((1 / 2) * (H * histCovMat β w T).trace)) ∧
    (∀ H : Matrix (Fin d) (Fin d) ℝ, H.IsSymm → ¬ H.PosSemidef →
      ¬ BddBelow (Set.range (histPotMat β H w T)))

```

**Correspondence Note:** Both coordinate-free operator and $\mathbb{R}^{d\times d}$ matrix versions are proved.

### 22. Lemma E.6 (Replace-one generalization identity)

**Paper Statement**

For $S, S' \sim P^N$ and independent $\theta \sim Q$:

$$
\mathbb{E}[\mathcal{L}_P(a(\theta,S)) - \mathcal{L}_S(a(\theta,S))] = \frac{1}{N}\sum_{i=1}^N \mathbb{E}\big[\ell(a(\theta, S^{(i)}), S_i) - \ell(a(\theta, S), S_i)\big].
$$

**Lean 4 Declarations (Verbatim)**

* **`EMA.replace_one`** — [EMA/Generalization/ReplaceOne.lean#L63](https://www.google.com/search?q=EMA/Generalization/ReplaceOne.lean%23L63)

```
theorem replace_one [NeZero N] (Q : Measure Θ) [IsProbabilityMeasure Q] (P : Measure 𝒵)
    [IsProbabilityMeasure P] (a : Θ → (Fin N → 𝒵) → W) (ℓ : W → 𝒵 → ℝ)
    (hF : Integrable (fun p : (Θ × (Fin N → 𝒵)) × 𝒵 => ℓ (a p.1.1 p.1.2) p.2)
      ((Q.prod (Measure.pi fun _ : Fin N => P)).prod P))
    (hFi : ∀ i : Fin N, Integrable (fun p : Θ × (Fin N → 𝒵) => ℓ (a p.1 p.2) (p.2 i))
      (Q.prod (Measure.pi fun _ : Fin N => P))) :
    ∫ ω, (popRisk P ℓ (a ω.1 ω.2.1) - empRisk ℓ ω.2.1 (a ω.1 ω.2.1))
        ∂(Q.prod ((Measure.pi fun _ : Fin N => P).prod (Measure.pi fun _ : Fin N => P)))
      = (N : ℝ)⁻¹ * ∑ i, ∫ ω, (ℓ (a ω.1 (Function.update ω.2.1 i (ω.2.2 i))) (ω.2.1 i)
          - ℓ (a ω.1 ω.2.1) (ω.2.1 i))
        ∂(Q.prod ((Measure.pi fun _ : Fin N => P).prod (Measure.pi fun _ : Fin N => P)))

```

**Correspondence Note:** Explicitly requires `[NeZero N]` ($N \ge 1$) and integrability of both the population loss and each sample loss.

### 23. Lemma E.7 (Retained scalar response)

**Paper Statement**

If $z_0 = 0$ and $z_{t+1} \le r_t z_t + k_t$ ($r_t \ge 0$), then $\sum_{t=0}^T q_{T,t} z_t \le \sum_{s=0}^{T-1} k_s \sum_{t=s+1}^T q_{T,t}\prod_{j=s+1}^{t-1} r_j$.

**Lean 4 Declarations (Verbatim)**

* **`EMA.retained_scalar_response`** — [EMA/Generalization/RetainedResponse.lean#L45](https://www.google.com/search?q=EMA/Generalization/RetainedResponse.lean%23L45)

```
theorem retained_scalar_response {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (z k r : ℕ → ℝ) (_hz : ∀ t, 0 ≤ z t) (_hk : ∀ t, 0 ≤ k t) (hr : ∀ t, 0 ≤ r t)
    (hz0 : z 0 = 0) (hrec : ∀ t, z (t + 1) ≤ r t * z t + k t) (T : ℕ) :
    ∑ t ∈ range (T + 1), weight β T t * z t
      ≤ ∑ s ∈ range T, k s * ∑ t ∈ Ioc s T, weight β T t * ∏ j ∈ Ioo s t, r j

```

**Correspondence Note:** Exact index correspondence: `range (T + 1)`, `range T`, `Ioc s T`, `Ioo s t`.

### 24. Lemma E.8 (Temporal correlation kernel)

**Paper Statement**

For $\beta \in (0,1)$ and $r \in [0,1]$:

$$
\chi_T(\beta, r) = (1-\beta)^2\sum_{s,t=0}^{T-1}\beta^{s+t} r^{|s-t|} = \frac{1-\beta}{1+\beta}\Big(1 - \beta^{2T} + 2\sum_{j=1}^{T-1}(\beta r)^j(1-\beta^{2(T-j)})\Big) \xrightarrow{T\to\infty} \frac{(1-\beta)(1+\beta r)}{(1+\beta)(1-\beta r)}.
$$

**Lean 4 Declarations (Verbatim)**

* **`EMA.temporal_correlation_kernel`** — [EMA/Generalization/TemporalKernel.lean#L166](https://www.google.com/search?q=EMA/Generalization/TemporalKernel.lean%23L166)

```
theorem temporal_correlation_kernel {β r : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) :
    (∀ T : ℕ, chiT β r T = (1 - β) ^ 2 * ∑ s ∈ range T, ∑ t ∈ range T,
        β ^ (s + t) * r ^ (Int.natAbs ((s : ℤ) - t))) ∧
    (∀ T : ℕ, chiT β r T = (1 - β) / (1 + β)
      * (1 - β ^ (2 * T) + 2 * ∑ j ∈ Ico 1 T, (β * r) ^ j * (1 - β ^ (2 * (T - j))))) ∧
    Tendsto (chiT β r) atTop (𝓝 ((1 - β) * (1 + β * r) / ((1 + β) * (1 - β * r))))

```

**Correspondence Note:** All three statements (double sum, finite-horizon closed form, and $T \to \infty$ limit) are bundled in one theorem.

### 25. Lemma E.9 (Conditional temporal moments and correlation stability)

**Paper Statement**

1. If $X_0 = \mathbb{E}[X_0\mid\mathcal{G}]$ a.s. and $|\mathbb{E}\langle X_s - \mathbb{E}[X_s\mid\mathcal{G}], X_t - \mathbb{E}[X_t\mid\mathcal{G}]\rangle| \le v r^{|s-t|}$, then $\mathbb{E}\|\sum_{t=0}^T q_{T,t} X_t - y\|^2 \le \mathbb{E}\|\sum_{t=0}^T q_{T,t}\mathbb{E}[X_t\mid\mathcal{G}] - y\|^2 + v\chi_T(\beta,r)$;

2. If $X_0 = 0$ a.s., $\|\mathbb{E}[X_t\mid\mathcal{G}]\|_{L^2} \le \zeta/N$, and covariance bound $v r^{|s-t|}/N$, then $\mathbb{E}\|\sum_{t=0}^T q_{T,t} X_t\|^2 \le \frac{\zeta^2}{N^2}(1-\beta^T)^2 + \frac{v}{N}\chi_T(\beta,r)$, sharp via an AR(1) Gaussian process.

**Lean 4 Declarations (Verbatim)**

* **`EMA.retained_conditional_moment`** (general conditional temporal moment) — [EMA/Generalization/CorrelationStability.lean#L42](https://www.google.com/search?q=EMA/Generalization/CorrelationStability.lean%23L42)

```
theorem retained_conditional_moment [IsFiniteMeasure μ] (hm : m ≤ m₀) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) {v r : ℝ} (_hv : 0 ≤ v) (_hr0 : 0 ≤ r) (_hr1 : r < 1) (T : ℕ)
    {X : ℕ → Ω → E} (hX : ∀ t ≤ T, MemLp (X t) 2 μ) (hX0 : X 0 =ᵐ[μ] μ[X 0 | m])
    (hcov : ∀ s t, 1 ≤ s → s ≤ T → 1 ≤ t → t ≤ T →
      |∫ ω, ⟪X s ω - μ[X s | m] ω, X t ω - μ[X t | m] ω⟫ ∂μ|
        ≤ v * r ^ (Int.natAbs ((s : ℤ) - t)))
    {y : Ω → E} (hy : MemLp y 2 μ) (hym : StronglyMeasurable[m] y) :
    ∫ ω, ‖∑ t ∈ range (T + 1), weight β T t • X t ω - y ω‖ ^ 2 ∂μ
      ≤ ∫ ω, ‖∑ t ∈ range (T + 1), weight β T t • μ[X t | m] ω - y ω‖ ^ 2 ∂μ
        + v * chiT β r T

```

* **`EMA.correlation_stability_bound`** (correlation stability bound) — [EMA/Generalization/CorrelationStability.lean#L150](https://www.google.com/search?q=EMA/Generalization/CorrelationStability.lean%23L150)

```
theorem correlation_stability_bound [IsFiniteMeasure μ] (hm : m ≤ m₀) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) {v r ζ N : ℝ} (hv : 0 ≤ v) (hr0 : 0 ≤ r) (hr1 : r < 1) (hN : 0 < N) (T : ℕ)
    {X : ℕ → Ω → E} (hX : ∀ t ≤ T, MemLp (X t) 2 μ) (hX0 : X 0 =ᵐ[μ] 0)
    (hmean : ∀ t, 1 ≤ t → t ≤ T → √(∫ ω, ‖μ[X t | m] ω‖ ^ 2 ∂μ) ≤ ζ / N)
    (hcov : ∀ s t, 1 ≤ s → s ≤ T → 1 ≤ t → t ≤ T →
      |∫ ω, ⟪X s ω - μ[X s | m] ω, X t ω - μ[X t | m] ω⟫ ∂μ|
        ≤ v * r ^ (Int.natAbs ((s : ℤ) - t)) / N) :
    ∫ ω, ‖∑ t ∈ range (T + 1), weight β T t • X t ω‖ ^ 2 ∂μ
      ≤ ζ ^ 2 / N ^ 2 * (1 - β ^ T) ^ 2 + v / N * chiT β r T

```

* **`EMA.correlation_stability_sharp`** (AR(1) Gaussian equality witness) — [EMA/Generalization/CorrelationSharpness.lean#L217](https://www.google.com/search?q=EMA/Generalization/CorrelationSharpness.lean%23L217)

```
theorem correlation_stability_sharp {e : E} (he : ‖e‖ = 1) {β : ℝ} {v r ζ N : ℝ} (hv : 0 ≤ v)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hζ : 0 ≤ ζ) (hN : 0 < N) (T : ℕ) :
    (∀ t ≤ T, MemLp (arX e (ζ / N) (v / N) r T t) 2 (gaussProd T)) ∧
    arX e (ζ / N) (v / N) r T 0 =ᵐ[gaussProd T] 0 ∧
    (∀ t, 1 ≤ t → t ≤ T →
      √(∫ ω, ‖(gaussProd T)[arX e (ζ / N) (v / N) r T t | ⊥] ω‖ ^ 2 ∂gaussProd T) ≤ ζ / N) ∧
    (∀ s t, 1 ≤ s → s ≤ T → 1 ≤ t → t ≤ T →
      |∫ ω, ⟪arX e (ζ / N) (v / N) r T s ω - (gaussProd T)[arX e (ζ / N) (v / N) r T s | ⊥] ω,
          arX e (ζ / N) (v / N) r T t ω
            - (gaussProd T)[arX e (ζ / N) (v / N) r T t | ⊥] ω⟫ ∂gaussProd T|
        = v * r ^ (Int.natAbs ((s : ℤ) - t)) / N) ∧
    ∫ ω, ‖∑ t ∈ range (T + 1), weight β T t • arX e (ζ / N) (v / N) r T t ω‖ ^ 2 ∂gaussProd T
      = ζ ^ 2 / N ^ 2 * (1 - β ^ T) ^ 2 + v / N * chiT β r T

```

**Correspondence Note:** Covers both bounds and the exact Gaussian sharpness construction.

### 26. Lemma E.10 (Response mass)

**Paper Statement**

For $\beta \in (0,1)$ and $r \in [0,1)$, $\sum_{k=0}^\infty h_k^2 = \frac{(1-\beta)(1+\beta r)}{(1+\beta)(1-\beta r)(1-r^2)}$.

**Lean 4 Declarations (Verbatim)**

* **`EMA.response_mass`** (HasSum form) — [EMA/Generalization/ResponseMass.lean#L163](https://www.google.com/search?q=EMA/Generalization/ResponseMass.lean%23L163)

```
theorem response_mass {β r : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k => responseKernel β r k ^ 2)
      ((1 - β) * (1 + β * r) / ((1 + β) * (1 - β * r) * (1 - r ^ 2)))

```

* **`EMA.response_mass_tsum`** (Summable + tsum form) — [EMA/Generalization/ResponseMass.lean#L367](https://www.google.com/search?q=EMA/Generalization/ResponseMass.lean%23L367)

```
theorem response_mass_tsum {β r : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k => responseKernel β r k ^ 2) ∧
      ∑' k, responseKernel β r k ^ 2 = responseMass β r

```

**Correspondence Note:** Proves both summability and the exact closed-form sum.

### 27. Lemma E.11 (Bounded differences / McDiarmid)

**Paper Statement**

For independent $Z_1,\dots,Z_N$ and $g$ with coordinatewise bounded differences $c_i$, for every $x > 0$:

$$
\mathbb{P}(|g(Z) - \mathbb{E}[g(Z)]| \ge x) \le 2\exp\Big(-\frac{2x^2}{\sum_{i=1}^N c_i^2}\Big),
$$


and $g(Z) = \mathbb{E}[g(Z)]$ a.s. when all $c_i = 0$.

**Lean 4 Declarations (Verbatim)**

* **`EMA.bounded_differences`** (homogeneous coordinate type) — [EMA/Auxiliary/BoundedDifferences.lean#L323](https://www.google.com/search?q=EMA/Auxiliary/BoundedDifferences.lean%23L323)

```
theorem bounded_differences {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {Z : Fin N → Ω → 𝒵} (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun Z P) {g : (Fin N → 𝒵) → ℝ} (hg : Measurable g) {c : Fin N → ℝ}
    (hc : BoundedDiff g c) :
    (∀ x : ℝ, 0 < x →
      P.real {ω | x ≤ |g (fun i => Z i ω) - ∫ ω', g (fun i => Z i ω') ∂P|}
        ≤ 2 * exp (-2 * x ^ 2 / ∑ i, c i ^ 2)) ∧
    ((∀ i, c i = 0) → ∀ᵐ ω ∂P, g (fun i => Z i ω) - ∫ ω', g (fun i => Z i ω') ∂P = 0)

```

* **`EMA.bounded_differences_dep`** (heterogeneous coordinate types) — [EMA/Auxiliary/BoundedDifferences.lean#L355](https://www.google.com/search?q=EMA/Auxiliary/BoundedDifferences.lean%23L355)

```
theorem bounded_differences_dep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {𝒵 : Fin N → Type*} [∀ i, MeasurableSpace (𝒵 i)]
    {Z : ∀ i, Ω → 𝒵 i} (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z P)
    {g : (∀ i, 𝒵 i) → ℝ} (hg : Measurable g) {c : Fin N → ℝ}
    (hc : ∀ x i z, |g x - g (Function.update x i z)| ≤ c i) :
    (∀ x : ℝ, 0 < x →
      P.real {ω | x ≤ |g (fun i => Z i ω) - ∫ ω', g (fun i => Z i ω') ∂P|}
        ≤ 2 * exp (-2 * x ^ 2 / ∑ i, c i ^ 2)) ∧
    ((∀ i, c i = 0) → ∀ᵐ ω ∂P, g (fun i => Z i ω) - ∫ ω', g (fun i => Z i ω') ∂P = 0)

```

**Correspondence Note:** Includes both the standard homogeneous form and the dependent-type heterogeneous form.

### 28. Lemma E.12 (High-probability generalization from coordinatewise stability)

**Paper Statement**

For $S \sim P^N$, $0 \le \ell \le B$, $A$-Lipschitz loss on $K$, and coordinatewise stability $d(\text{alg}(S), \text{alg}(S^{(i)})) \le x_i$, with probability $\ge 1-\delta$:

$$
|\mathcal{L}_P(\text{alg}(S)) - \mathcal{L}_S(\text{alg}(S))| \le \frac{A}{N}\sum_{i=1}^N |x_i| + \sqrt{\frac{1}{2}\log\frac{2}{\delta}}\,\big\|(2Ax_i + B/N)_{i=1}^N\big\|_2.
$$

**Lean 4 Declarations (Verbatim)**

* **`EMA.high_probability_memory`** — [EMA/Generalization/HighProbabilityMemory.lean#L167](https://www.google.com/search?q=EMA/Generalization/HighProbabilityMemory.lean%23L167)

```
theorem high_probability_memory [NeZero N] (P : Measure 𝒵) [IsProbabilityMeasure P]
    (ℓ : W → 𝒵 → ℝ) (alg : (Fin N → 𝒵) → W) (K : Set W) (hK : ∀ S, alg S ∈ K) {A B : ℝ}
    (hA : 0 ≤ A) (hℓ0 : ∀ w z, 0 ≤ ℓ w z) (hℓB : ∀ w z, ℓ w z ≤ B)
    (hLip : ∀ z, ∀ w ∈ K, ∀ w' ∈ K, |ℓ w z - ℓ w' z| ≤ A * dist w w')
    (x : Fin N → ℝ) (_hx : ∀ i, 0 ≤ x i)
    (hstab : ∀ S i z, dist (alg S) (alg (Function.update S i z)) ≤ x i)
    (hmeas : Measurable fun p : (Fin N → 𝒵) × 𝒵 => ℓ (alg p.1) p.2) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin N => P).real {S | |popRisk P ℓ (alg S) - empRisk ℓ S (alg S)|
      ≤ A / N * ∑ i, |x i| + √(1 / 2 * Real.log (2 / δ))
          * ‖(WithLp.toLp 2 (fun i => 2 * A * x i + B / N) : EuclideanSpace ℝ (Fin N))‖}

```

**Correspondence Note:** `WithLp.toLp 2` gives the Euclidean $\ell_2$ norm on $\mathbb{R}^N$.

### 29. Lemma E.13 (Exposure concentration)

**Paper Statement**

For independent uniform $J_1,\dots,J_n \in [N]$ and $a_s \ge 0$, with probability $\ge 1-\eta$:

$$
\Big\|X - \frac{\sum_{s=1}^n a_s}{N}\mathbf{1}\Big\|_2 \le \Big(\sqrt{1 - \frac{1}{N}} + \sqrt{\log\frac{1}{\eta}}\Big)\sqrt{\sum_{s=1}^n a_s^2}.
$$

**Lean 4 Declarations (Verbatim)**

* **`EMA.exposure_concentration`** — [EMA/Generalization/ExposureConcentration.lean#L265](https://www.google.com/search?q=EMA/Generalization/ExposureConcentration.lean%23L265)

```
theorem exposure_concentration [NeZero N] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Fin n → Ω → Fin N} (hJ : ∀ s, Measurable (J s))
    (hind : iIndepFun J P) (hunif : ∀ s, P.map (J s) = unifFin N)
    (a : Fin n → ℝ) (ha : ∀ s, 0 ≤ a s) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    1 - η ≤ P.real {ω | ‖exposureVec a (fun s => J s ω) - ((∑ s, a s) / N) • onesVec N‖
        ≤ (√(1 - 1 / (N : ℝ)) + √(Real.log (1 / η))) * √(∑ s, a s ^ 2)}

```

**Correspondence Note:** Exact match on both the mean shift and the constant $c_\eta = \sqrt{1-1/N} + \sqrt{\log(1/\eta)}$.

### 30. Lemma E.14 (Directional energy identity)

**Paper Statement**

For $T \ge 1$, $\beta \in (0,1)$, and $c \in \mathbb{R}$:

1. If $c > \cos(\pi/T)$, then $S_t(c) > 0$ for $1 \le t \le T$ and $S_T(\beta,c) \preceq E_T$;

2. If $c < -\cos(\pi/T)$, then $E_T \preceq S_T(\beta,c)$;

3. When $c > \cos(\pi/T)$ or $c < -\cos(\pi/T)$, $\langle v, S_T(\beta,c) v\rangle = \langle v, E_T v\rangle$ iff $\exists\kappa \in \mathbb{R}$ such that $\langle v, e_t\rangle = \kappa\beta^{(t-T)/2} S_t(c)$ for all $1 \le t \le T$.

**Lean 4 Declarations (Verbatim)**

* **`EMA.directional_energy`** — [EMA/Geometry/DirectionalEnergy.lean#L198](https://www.google.com/search?q=EMA/Geometry/DirectionalEnergy.lean%23L198)

```
theorem directional_energy {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (w₀ : E) (α : ℕ → ℝ)
    (u : ℕ → E) {T : ℕ} (hT : 1 ≤ T) (c : ℝ) :
    (cos (π / T) < c →
      (∀ t, 1 ≤ t → t ≤ T → 0 < chebS c t) ∧
        spectralFamily β c (online w₀ α u) T ≤ updateEnergy β α u T) ∧
    (c < -cos (π / T) → updateEnergy β α u T ≤ spectralFamily β c (online w₀ α u) T) ∧
    ((cos (π / T) < c ∨ c < -cos (π / T)) → ∀ v : E,
      (inner ℝ v (spectralFamily β c (online w₀ α u) T v)
          = inner ℝ v (updateEnergy β α u T v) ↔
        ∃ κ : ℝ, ∀ t, 1 ≤ t → t ≤ T →
          inner ℝ v (lag β (online w₀ α u) t) = κ * β ^ (((t : ℝ) - T) / 2) * chebS c t))

```

**Correspondence Note:** Matches thresholds $\pm\cos(\pi/T)$, Loewner directions, and the exact equality characterization.

### 31. Lemma E.15 (Reshuffle exposure concentration)

**Paper Statement**

For independent uniform permutations $\sigma_1,\dots,\sigma_n \in S_N$ and $a_{j,l} \ge 0$, with probability $\ge 1-\eta$:

$$
\Big\|X - \frac{\sum_{j,l} a_{j,l}}{N}\mathbf{1}\Big\|_2 \le \big(1 + \sqrt{2\log(1/\eta)}\big)\sqrt{\sum_{j=1}^n\Big(\sum_{l=1}^N a_{j,l}^2 - \frac{(\sum_l a_{j,l})^2}{N}\Big)} \le \big(1 + \sqrt{2\log(1/\eta)}\big)\sqrt{\Big(1-\frac{1}{N}\Big)\sum_{j,l} a_{j,l}^2}.
$$

**Lean 4 Declarations (Verbatim)**

* **`EMA.reshuffle_memory`** — [EMA/Generalization/ReshuffleMemory.lean#L327](https://www.google.com/search?q=EMA/Generalization/ReshuffleMemory.lean%23L327)

```
theorem reshuffle_memory [NeZero N] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {σ : Fin n → Ω → Equiv.Perm (Fin N)} (hσ : ∀ j, Measurable (σ j))
    (hind : iIndepFun σ P) (hunif : ∀ j, P.map (σ j) = unifPerm N)
    (a : Fin n → Fin N → ℝ) (ha : ∀ j l, 0 ≤ a j l) {η : ℝ} (hη0 : 0 < η) :
    1 - η ≤ P.real {ω | ‖reshuffleVec a (fun j => σ j ω) - ((∑ j, ∑ l, a j l) / N) • onesVec N‖
        ≤ (1 + √(2 * Real.log (1 / η))) * √(∑ j, (∑ l, a j l ^ 2 - (∑ l, a j l) ^ 2 / N))} ∧
    (1 + √(2 * Real.log (1 / η))) * √(∑ j, (∑ l, a j l ^ 2 - (∑ l, a j l) ^ 2 / N))
      ≤ (1 + √(2 * Real.log (1 / η))) * √((1 - 1 / (N : ℝ)) * ∑ j, ∑ l, a j l ^ 2)

```

**Correspondence Note:** Includes both the tight per-epoch variance bound and the relaxed $(1-1/N)$ upper bound.