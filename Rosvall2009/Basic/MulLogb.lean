module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # The function `x log₂ x` and Gibbs' inequality

The tangents of `x ↦ x * Real.logb 2 x`, its convexity and superadditivity, and Gibbs' inequality for
finite sums of nonnegative weights. -/

public section

open Finset

namespace Real

/-- `x log₂ x` lies above its tangent at `y`. -/
theorem mul_logb_add_le_mul_logb_self {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * logb 2 y + (x - y) / log 2 ≤ x * logb 2 x := by
  have h2 : 0 < log 2 := log_pos one_lt_two
  rcases hx.eq_or_lt with rfl | hx
  · have : 0 < y / log 2 := by positivity
    simp only [zero_mul, zero_sub, zero_add, neg_div]
    linarith
  · have h := log_le_sub_one_of_pos (div_pos hy hx)
    rw [log_div hy.ne' hx.ne'] at h
    have h' : x * (log y - log x) ≤ y - x := by
      calc x * (log y - log x) ≤ x * (y / x - 1) := by gcongr
        _ = y - x := by field_simp
    have : x * logb 2 x - (x * logb 2 y + (x - y) / log 2)
        = (y - x - x * (log y - log x)) / log 2 := by
      simp only [logb]; ring
    have h3 : 0 ≤ (y - x - x * (log y - log x)) / log 2 := div_nonneg (by linarith) h2.le
    linarith

theorem mul_logb_eq_neg_negMulLog (x : ℝ) : x * logb 2 x = -(negMulLog x / log 2) := by
  rw [logb, negMulLog]; ring

theorem convexOn_mul_logb : ConvexOn ℝ (Set.Ici 0) fun x : ℝ => x * logb 2 x := by
  have h := concaveOn_negMulLog.neg.smul (inv_nonneg.2 (log_pos one_lt_two).le)
  refine h.congr fun x _ => ?_
  simp only [Pi.neg_apply, smul_eq_mul, mul_logb_eq_neg_negMulLog]
  ring

/-- Division of the argument by a constant. -/
theorem div_mul_logb_div {x c : ℝ} (hc : c ≠ 0) :
    x / c * logb 2 (x / c) = (x * logb 2 x - x * logb 2 c) / c := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [logb_div hx hc]; ring

/-- `x log₂ x` is superadditive. -/
theorem mul_logb_add_mul_logb_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * logb 2 x + y * logb 2 y ≤ (x + y) * logb 2 (x + y) := by
  have key {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : a * logb 2 a ≤ a * logb 2 (a + b) := by
    rcases ha.eq_or_lt with rfl | ha
    · simp
    · gcongr
      · exact one_lt_two
      · linarith
  have h1 := key hx hy
  have h2 := key hy hx
  rw [add_comm y x] at h2
  linarith

/-- **Gibbs' inequality**, for nonnegative weights `p` and `r` with `∑ r ≤ ∑ p`. -/
theorem sum_mul_logb_le_sum_mul_logb_self {ι : Type*} {s : Finset ι} {p r : ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hr : ∀ i ∈ s, 0 ≤ r i) (h0 : ∀ i ∈ s, r i = 0 → p i = 0)
    (hrp : ∑ i ∈ s, r i ≤ ∑ i ∈ s, p i) :
    ∑ i ∈ s, p i * logb 2 (r i) ≤ ∑ i ∈ s, p i * logb 2 (p i) := by
  have h2 : 0 < log 2 := log_pos one_lt_two
  have term : ∀ i ∈ s, p i * logb 2 (r i) ≤ p i * logb 2 (p i) + (r i - p i) / log 2 := by
    intro i hi
    rcases (hr i hi).eq_or_lt with h | h
    · simp [← h, h0 i hi h.symm]
    · have := mul_logb_add_le_mul_logb_self (hp i hi) h
      have e : (r i - p i) / log 2 = -((p i - r i) / log 2) := by ring
      linarith
  refine (sum_le_sum term).trans ?_
  rw [sum_add_distrib, ← sum_div, sum_sub_distrib]
  have : (∑ i ∈ s, r i - ∑ i ∈ s, p i) / log 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) h2.le
  linarith

/-- `(∑ x_i) log₂ (∑ x_i) - ∑ x_i log₂ x_i`, the total weight times the entropy of the normalized
weights, is monotone in the weights. -/
theorem sum_mul_logb_sub_le {ι : Type*} {s : Finset ι} {x y : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i)
    (hxy : ∀ i ∈ s, x i ≤ y i) :
    (∑ i ∈ s, x i) * logb 2 (∑ i ∈ s, x i) - ∑ i ∈ s, x i * logb 2 (x i) ≤
      (∑ i ∈ s, y i) * logb 2 (∑ i ∈ s, y i) - ∑ i ∈ s, y i * logb 2 (y i) := by
  have hy : ∀ i ∈ s, 0 ≤ y i := fun i hi => (hx i hi).trans (hxy i hi)
  have hX : 0 ≤ ∑ i ∈ s, x i := sum_nonneg hx
  have h0 : ∀ i ∈ s, y i = 0 → x i = 0 := fun i hi h => le_antisymm (h ▸ hxy i hi) (hx i hi)
  set X := ∑ i ∈ s, x i with hXdef
  set Y := ∑ i ∈ s, y i with hYdef
  have hXY : X ≤ Y := sum_le_sum hxy
  -- the term of `i` in the total of `y`
  have nonneg : ∀ i ∈ s, 0 ≤ (y i - x i) * (logb 2 Y - logb 2 (y i)) := by
    intro i hi
    rcases (hy i hi).eq_or_lt with h | h
    · simp [← h, h0 i hi h.symm]
    · exact mul_nonneg (sub_nonneg.2 (hxy i hi)) (sub_nonneg.2 (logb_le_logb_of_le one_lt_two h
        (single_le_sum (f := y) hy hi)))
  have eY : Y * logb 2 Y - ∑ i ∈ s, y i * logb 2 (y i) =
      ∑ i ∈ s, x i * (logb 2 Y - logb 2 (y i)) +
        ∑ i ∈ s, (y i - x i) * (logb 2 Y - logb 2 (y i)) := by
    rw [← sum_add_distrib, hYdef, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [eY]
  refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg nonneg))
  rcases hX.eq_or_lt with h | hXpos
  · have hx0 : ∀ i ∈ s, x i = 0 := (sum_eq_zero_iff_of_nonneg hx).1 h.symm
    rw [← h, sum_eq_zero fun i hi => by rw [hx0 i hi, zero_mul],
      sum_eq_zero fun i hi => by rw [hx0 i hi, zero_mul]]
    simp
  · have hYpos : 0 < Y := hXpos.trans_le hXY
    have g := sum_mul_logb_le_sum_mul_logb_self (s := s) (p := x) (r := fun i => X / Y * y i) hx
      (fun i hi => mul_nonneg (by positivity) (hy i hi))
      (fun i hi h => h0 i hi ((mul_eq_zero.1 h).resolve_left (by positivity)))
      (by rw [← mul_sum, ← hYdef, ← hXdef, div_mul_cancel₀ _ hYpos.ne'])
    have e : ∑ i ∈ s, x i * logb 2 (X / Y * y i) =
        X * logb 2 X - ∑ i ∈ s, x i * (logb 2 Y - logb 2 (y i)) := by
      rw [hXdef, sum_mul, ← sum_sub_distrib, ← hXdef]
      refine sum_congr rfl fun i hi => ?_
      rcases eq_or_ne (x i) 0 with h | h
      · simp [h]
      · rw [logb_mul (by positivity) (fun h' => h (h0 i hi h')), logb_div hXpos.ne' hYpos.ne']
        ring
    linarith

end Real
