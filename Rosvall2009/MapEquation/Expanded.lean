module

public import Rosvall2009.Basic.MulLogb
public import Rosvall2009.Defs

/-! # The two terms of the map equation and its expanded form

Eqs. (1)-(4) of the paper, for visit rates `p` and exit probabilities `q` that are nonnegative: the
index term `q_↷ H(𝒬)`, the module terms `p_↻^i H(𝒫^i)`, and their sum (`equation4`). -/

public section

namespace Rosvall2009

open Finset Real

variable {V ι κ σ : Type*} [Fintype V] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] in
theorem moduleVisit_nonneg {p : V → ℝ} (hp : ∀ α, 0 ≤ p α) (c : V → ι) (i : ι) :
    0 ≤ moduleVisit p c i := sum_nonneg fun _ _ => hp _

omit [Fintype ι] in
theorem exitRate_nonneg {f : V → V → ℝ} (hf : ∀ α β, 0 ≤ f α β) (c : V → ι) (i : ι) :
    0 ≤ exitRate f c i := sum_nonneg fun _ _ => sum_nonneg fun _ _ => hf _ _

/-- The sum over the modules of the sums over their nodes. -/
theorem sum_module (c : V → ι) (g : V → ℝ) : ∑ i, ∑ α with c α = i, g α = ∑ α, g α :=
  sum_fiberwise univ c g

theorem sum_moduleVisit (p : V → ℝ) (c : V → ι) : ∑ i, moduleVisit p c i = ∑ α, p α :=
  sum_module c p

/-- Total weight times entropy: `S H(x / S) = S log S - ∑ x log x` for weights `x` of sum `S`. -/
theorem sum_mul_entropy {s : Finset σ} {x : σ → ℝ} (hx : ∀ a ∈ s, 0 ≤ x a) :
    (∑ a ∈ s, x a) * -∑ a ∈ s, x a / (∑ b ∈ s, x b) * logb 2 (x a / ∑ b ∈ s, x b) =
      (∑ a ∈ s, x a) * logb 2 (∑ a ∈ s, x a) - ∑ a ∈ s, x a * logb 2 (x a) := by
  rcases eq_or_ne (∑ a ∈ s, x a) 0 with h | h
  · have h0 := (sum_eq_zero_iff_of_nonneg hx).1 h
    rw [h, zero_mul, zero_mul, sum_eq_zero fun a ha => by rw [h0 a ha, zero_mul], sub_zero]
  · simp_rw [div_mul_logb_div h, ← sum_div, sum_sub_distrib, ← sum_mul]
    field_simp
    ring

omit [DecidableEq ι] in
/-- The index term of the map equation. -/
theorem sum_mul_indexEntropy {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) :
    (∑ i, q i) * indexEntropy q = (∑ i, q i) * logb 2 (∑ i, q i) - ∑ i, q i * logb 2 (q i) :=
  sum_mul_entropy fun i _ => hq i

omit [Fintype ι] in
/-- The term of the module `i` of the map equation. -/
theorem mul_moduleEntropy {p : V → ℝ} (hp : ∀ α, 0 ≤ p α) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i)
    (c : V → ι) (i : ι) :
    (moduleVisit p c i + q i) * moduleEntropy p q c i =
      (q i + moduleVisit p c i) * logb 2 (q i + moduleVisit p c i) - q i * logb 2 (q i)
        - ∑ α with c α = i, p α * logb 2 (p α) := by
  have hS : 0 ≤ q i + ∑ β with c β = i, p β := add_nonneg (hq i) (sum_nonneg fun _ _ => hp _)
  rw [moduleEntropy, moduleVisit, add_comm (∑ α with c α = i, p α)]
  rcases hS.eq_or_lt with h | h
  · have h1 : q i = 0 := by linarith [hq i, moduleVisit_nonneg hp c i, h, moduleVisit.eq_1 p c i]
    have h2 : ∑ β with c β = i, p β = 0 := by linarith
    have h3 := (sum_eq_zero_iff_of_nonneg fun α _ => hp α).1 h2
    have e (g : ℝ → ℝ) : ∑ α with c α = i, p α * g (p α) = 0 :=
      sum_eq_zero fun a ha => by rw [h3 a ha, zero_mul]
    rw [← h, h1, e]
    simp
  · have h' := h.ne'
    simp_rw [div_mul_logb_div h', ← sum_div, sum_sub_distrib, ← sum_mul]
    field_simp
    ring

/-- **Equation (4)** (`eq:expanded`), the expanded form of the map equation: the terms of the exits
in Eqs. (2) and (3) are equal, and those of the nodes do not depend on the partition. -/
theorem equation4 {p : V → ℝ} (hp : ∀ α, 0 ≤ p α) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) (c : V → ι) :
    mapEquation p q c =
      (∑ i, q i) * logb 2 (∑ i, q i) - 2 * ∑ i, q i * logb 2 (q i) - ∑ α, p α * logb 2 (p α)
        + ∑ i, (q i + ∑ α with c α = i, p α) * logb 2 (q i + ∑ α with c α = i, p α) := by
  rw [mapEquation, sum_mul_indexEntropy hq, sum_congr rfl fun i _ => mul_moduleEntropy hp hq c i]
  simp only [sum_sub_distrib, sum_module, moduleVisit]
  ring

/-- `∑ p_α log p_α` does not depend on the partition (`sec3:independent`): the difference of the map
equation between two partitions depends only on the exit probabilities of the modules and on the
fractions of time that the walker spends in them. -/
theorem mapEquation_sub {p : V → ℝ} (hp : ∀ α, 0 ≤ p α) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i)
    {q' : κ → ℝ} (hq' : ∀ i, 0 ≤ q' i) (c : V → ι) (c' : V → κ) :
    mapEquation p q' c' - mapEquation p q c =
      ((∑ i, q' i) * logb 2 (∑ i, q' i) - 2 * ∑ i, q' i * logb 2 (q' i)
        + ∑ i, (q' i + moduleVisit p c' i) * logb 2 (q' i + moduleVisit p c' i)) -
      ((∑ i, q i) * logb 2 (∑ i, q i) - 2 * ∑ i, q i * logb 2 (q i)
        + ∑ i, (q i + moduleVisit p c i) * logb 2 (q i + moduleVisit p c i)) := by
  rw [equation4 hp hq, equation4 hp hq']
  simp only [moduleVisit]
  ring

omit [DecidableEq ι] in
/-- With a single module the map equation is the entropy of the visit rates. -/
theorem mapEquation_const {p : V → ℝ} (hp : ∀ α, 0 ≤ p α) (hsum : ∑ α, p α = 1) {q : Unit → ℝ}
    (hq : q () = 0) : mapEquation p q (fun _ => ()) = entropy p := by
  rw [equation4 hp fun i => by rw [show i = () from rfl, hq]]
  simp [hq, hsum, entropy]

end Rosvall2009
