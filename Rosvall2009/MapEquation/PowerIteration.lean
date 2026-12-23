module

public import MarkovChains.Convergence.Basic
public import Rosvall2009.MapEquation.Directed

/-! # The power iteration

Section 3.2: an iteration of the paper's procedure is a step of the random surfer (`powerStep_eq`),
and the iteration from the uniform distribution converges to the steady state, meets its stopping
rule for every threshold, and stops close to the steady state (`powerStep_converges`). -/

@[expose] public section

namespace Rosvall2009

open Finset Filter Topology

variable {V : Type*} [Fintype V] {w : V → V → ℝ} {τ : ℝ}

/-- Distributing the fraction `1 - τ` of the probability at each node along its links, and the rest
uniformly, is a step of the random surfer. -/
theorem powerStep_eq (w : V → V → ℝ) (τ : ℝ) {x : V → ℝ} (hx : ∑ α, x α = 1) (β : V) :
    powerStep τ w x β = ∑ α, x α * surfer τ (uniform V) w α β := by
  have moved (α : V) : x α * surfer τ (uniform V) w α β =
      (1 - τ) * x α * (w α β / ∑ γ, w α γ) +
        (x α - ∑ γ, (1 - τ) * x α * (w α γ / ∑ δ, w α δ)) / Fintype.card V := by
    rw [surfer, uniform]
    split_ifs with h
    · simp [h, div_eq_mul_inv]
    · rw [← mul_sum, ← sum_div, div_self h]
      ring
  simp only [moved, powerStep]
  rw [sum_add_distrib, ← sum_div, sum_sub_distrib, hx]

theorem sum_powerStep [Nonempty V] (w : V → V → ℝ) (τ : ℝ) {x : V → ℝ} (hx : ∑ α, x α = 1) :
    ∑ α, powerStep τ w x α = 1 := by
  simp only [powerStep_eq w τ hx]
  rw [sum_comm]
  simp only [← mul_sum, sum_surfer w τ sum_uniform, mul_one, hx]

theorem sum_iterate_powerStep [Nonempty V] (w : V → V → ℝ) (τ : ℝ) (k : ℕ) :
    ∑ α, (powerStep τ w)^[k] (uniform V) α = 1 := by
  induction k with
  | zero => exact sum_uniform
  | succ k ih => rw [Function.iterate_succ_apply']; exact sum_powerStep w τ ih

theorem iterate_powerStep_eq [DecidableEq V] [Nonempty V] (w : V → V → ℝ) (τ : ℝ) (k : ℕ) :
    (powerStep τ w)^[k] (uniform V) =
      Matrix.vecMul (uniform V) (surfer τ (uniform V) w ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    funext β
    rw [Function.iterate_succ_apply', powerStep_eq w τ (sum_iterate_powerStep w τ k), pow_succ,
      ← Matrix.vecMul_vecMul, ← ih]
    rfl

/-- **Section 3.2** (`sec3.2:power`): the power iteration from the uniform distribution converges to
the steady state `p`, its stopping rule is met for every threshold `ε`, and the distribution at
which it stops is within `ε (1 - τ) / τ` of `p`. -/
theorem powerStep_converges (nonneg : ∀ α β, 0 ≤ w α β) (hτ : 0 < τ) (hτ' : τ ≤ 1) {p : V → ℝ}
    (hp : IsSteadyState (surfer τ (uniform V) w) p) :
    (∀ α, Tendsto (fun k => (powerStep τ w)^[k] (uniform V) α) atTop (𝓝 (p α))) ∧
    (∀ ε > 0, ∃ k, ∑ α, |(powerStep τ w)^[k + 1] (uniform V) α -
      (powerStep τ w)^[k] (uniform V) α| < ε) ∧
    ∀ ε k, ∑ α, |(powerStep τ w)^[k + 1] (uniform V) α - (powerStep τ w)^[k] (uniform V) α| < ε →
      ∑ α, |(powerStep τ w)^[k + 1] (uniform V) α - p α| ≤ ε * (1 - τ) / τ := by
  classical
  have : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa using hp.2.1
  have lim (α : V) : Tendsto (fun k => (powerStep τ w)^[k] (uniform V) α) atTop (𝓝 (p α)) := by
    simp only [iterate_powerStep_eq]
    exact MarkovChain.tendsto_vecMul_pow
      (surfer_mem_rowStochastic nonneg hτ.le hτ' uniform_nonneg sum_uniform)
      (surfer_isPrimitive nonneg hτ hτ').2.1 (isSteadyState_iff_isStationary.1 hp)
      ⟨uniform_nonneg, sum_uniform⟩ α
  refine ⟨lim, fun ε hε => ?_, fun ε k h => ?_⟩
  · have h : Tendsto (fun k => ∑ α, |(powerStep τ w)^[k + 1] (uniform V) α -
        (powerStep τ w)^[k] (uniform V) α|) atTop (𝓝 (∑ α, |p α - p α|)) :=
      tendsto_finsetSum _ fun α _ => (((lim α).comp (tendsto_add_atTop_nat 1)).sub (lim α)).abs
    simp only [sub_self, abs_zero, sum_const_zero] at h
    exact (h.eventually_lt_const hε).exists
  · set x := (powerStep τ w)^[k] (uniform V) with hx
    set y := (powerStep τ w)^[k + 1] (uniform V) with hy
    have hx1 : ∑ α, x α = 1 := sum_iterate_powerStep w τ k
    have hyx (β : V) : y β = ∑ α, x α * surfer τ (uniform V) w α β := by
      rw [hy, Function.iterate_succ_apply', ← hx, powerStep_eq w τ hx1]
    have h1 := sum_abs_vecMul_surfer_le (τ := τ) nonneg hτ' uniform_nonneg sum_uniform
      (z := fun α => x α - p α) (by rw [sum_sub_distrib, hx1, hp.2.1, sub_self])
    simp only [sub_mul, sum_sub_distrib, hp.2.2, ← hyx] at h1
    have h2 : ∑ α, |x α - p α| ≤ ∑ α, |y α - x α| + ∑ α, |y α - p α| := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun α _ => ?_
      rw [abs_sub_comm (y α) (x α)]
      exact abs_sub_le _ _ _
    rw [le_div_iff₀ hτ]
    nlinarith

end Rosvall2009
