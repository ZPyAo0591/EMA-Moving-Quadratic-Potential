/-
Online optimization trajectory and EMA recursion for a general schedule `β : ℕ → ℝ`
(appendix A, `def:optimization_dynamics`).

* `online w₀ α u t` is `w_t` defined by `w_{t+1} = w_t - α_t u_t`, `w_0 = w₀`.
* `ema β w t` is `w̃_t` defined by `w̃_{t+1} = β_t w̃_t + (1 - β_t) w_{t+1}`, `w̃_0 = w_0`.
* `lag β w t` is `w̃_t - w_t`.
-/
import EMA.Foundations.Weights

namespace EMA

open Finset

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Online trajectory `w_{t+1} = w_t - α_t • u_t`, `w_0 = w₀`. -/
def online (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) : ℕ → E
  | 0 => w₀
  | t + 1 => online w₀ α u t - α t • u t

@[simp] lemma online_zero (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) : online w₀ α u 0 = w₀ := rfl

lemma online_succ (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (t : ℕ) :
    online w₀ α u (t + 1) = online w₀ α u t - α t • u t := rfl

/-- Closed form `w_t = w_0 - ∑_{s<t} α_s u_s`. -/
lemma online_eq (w₀ : E) (α : ℕ → ℝ) (u : ℕ → E) (t : ℕ) :
    online w₀ α u t = w₀ - ∑ s ∈ range t, α s • u s := by
  induction t with
  | zero => simp
  | succ t ih => rw [online_succ, ih, sum_range_succ]; abel

/-- EMA of an arbitrary sequence under schedule `β : ℕ → ℝ`:
`w̃_{t+1} = β_t w̃_t + (1 - β_t) w_{t+1}`, `w̃_0 = w_0`. -/
def ema (β : ℕ → ℝ) (w : ℕ → E) : ℕ → E
  | 0 => w 0
  | t + 1 => β t • ema β w t + (1 - β t) • w (t + 1)

@[simp] lemma ema_zero (β : ℕ → ℝ) (w : ℕ → E) : ema β w 0 = w 0 := rfl

lemma ema_succ (β : ℕ → ℝ) (w : ℕ → E) (t : ℕ) :
    ema β w (t + 1) = β t • ema β w t + (1 - β t) • w (t + 1) := rfl

/-- EMA is linear in the trajectory. -/
lemma ema_sub (β : ℕ → ℝ) (w v : ℕ → E) (t : ℕ) :
    ema β (fun s => w s - v s) t = ema β w t - ema β v t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [ema_succ, ih, smul_sub]; abel

lemma ema_add (β : ℕ → ℝ) (w v : ℕ → E) (t : ℕ) :
    ema β (fun s => w s + v s) t = ema β w t + ema β v t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [ema_succ, ih, smul_add]; abel

/-- Tracking (lag) error `w̃_t - w_t`. -/
def lag (β : ℕ → ℝ) (w : ℕ → E) (t : ℕ) : E := ema β w t - w t

@[simp] lemma lag_zero (β : ℕ → ℝ) (w : ℕ → E) : lag β w 0 = 0 := by
  simp [lag]

end

end EMA
