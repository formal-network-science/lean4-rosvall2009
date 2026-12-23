module

public import Rosvall2009.MapEquation.Flow
public import Rosvall2009.MapEquation.LowerBound

/-! # Networks without a pattern of flow

No partition brings the map equation below the entropy rate of the walk (`entropyRate_le_codelength`).
When the next position does not depend on the current one, the entropy rate is the value for one
single module, which is therefore optimal (`codelength_one_module_le`). -/

public section

namespace Rosvall2009

open Finset Real

variable {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]

/-- The rates of the steps between different modules, summed by the module that they leave. -/
theorem sum_across_left (f : V → V → ℝ) (c : V → ι) (g : ι → ℝ) :
    ∑ α, ∑ β with c β ≠ c α, f α β * g (c α) = ∑ i, exitRate f c i * g i := by
  simp only [exitRate, sum_mul]
  rw [← sum_module c]
  refine sum_congr rfl fun i _ => sum_congr rfl fun α hα => ?_
  rw [(mem_filter.1 hα).2]

/-- The same rates, summed by the module that they enter. -/
theorem sum_across_right (f : V → V → ℝ) (c : V → ι) (g : ι → ℝ) :
    ∑ α, ∑ β with c β ≠ c α, f α β * g (c β) =
      ∑ i, (∑ α with c α ≠ i, ∑ β with c β = i, f α β) * g i := by
  have h (α : V) : ∑ β with c β ≠ c α, f α β * g (c β) =
      ∑ β, if c α ≠ c β then f α β * g (c β) else 0 := by
    rw [sum_filter]
    exact sum_congr rfl fun β _ => by simp only [ne_comm]
  simp only [h]
  rw [sum_comm, ← sum_module c]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := {α | c α ≠ i}), sum_mul]
  refine sum_congr rfl fun β hβ => ?_
  rw [(mem_filter.1 hβ).2, sum_mul, sum_filter]

variable {P : Matrix V V ℝ} {p : V → ℝ}

/-- **Section 4** (`sec4:entropy-rate`): no partition brings the map equation below the entropy rate
of the walk, the mean entropy of the next position given the current one. The two-level code uses, for
a step from `α` to `β`, the probabilities `p_β / p_↻^i` inside a module, and
`(q_{i↷} / p_↻^i) (q_{j↷} / q_↷) (p_β / p_↻^j)` from the module `i` to the module `j`: they sum to at most
one, and Gibbs' inequality compares them with those of the walk. -/
theorem entropyRate_le_codelength (hP : ∀ α β, 0 ≤ P α β) (hP' : ∀ α, ∑ β, P α β = 1)
    (hp : IsSteadyState P p) (c : V → ι) : ∑ α, p α * entropy (P α) ≤ codelength P p c := by
  obtain ⟨p_nonneg, p_sum, steady⟩ := hp
  set f := stepRate P p with hf
  set q := exitRate f c with hq
  set T : ι → ℝ := fun i => q i + moduleVisit p c i with hT
  have f_nonneg (α β : V) : 0 ≤ f α β := mul_nonneg (p_nonneg α) (hP α β)
  have f_left (α : V) : ∑ β, f α β = p α := by
    simp only [hf, stepRate, ← mul_sum, hP', mul_one]
  have f_right (β : V) : ∑ α, f α β = p β := steady β
  have q_nonneg (i : ι) : 0 ≤ q i := exitRate_nonneg f_nonneg c i
  have visit_nonneg (i : ι) : 0 ≤ moduleVisit p c i := moduleVisit_nonneg p_nonneg c i
  have T_nonneg (i : ι) : 0 ≤ T i := add_nonneg (q_nonneg i) (visit_nonneg i)
  have enter (i : ι) : ∑ α with c α ≠ i, ∑ β with c β = i, f α β = q i :=
    sum_enter_eq_exitRate hP' ⟨p_nonneg, p_sum, steady⟩ c i
  -- the probabilities of the two-level code
  set K : V → V → ℝ := fun α β => if c β = c α then p β / T (c α) else
    q (c α) / T (c α) * (q (c β) / ∑ i, q i) * (p β / T (c β)) with hK
  have K_nonneg (α β : V) : 0 ≤ K α β := by
    have := sum_nonneg fun i (_ : i ∈ univ) => q_nonneg i
    simp only [hK]
    split_ifs
    · exact div_nonneg (p_nonneg β) (T_nonneg _)
    · exact mul_nonneg (mul_nonneg (div_nonneg (q_nonneg _) (T_nonneg _))
        (div_nonneg (q_nonneg _) this)) (div_nonneg (p_nonneg β) (T_nonneg _))
  have K_sum (α : V) : ∑ β, K α β ≤ 1 := by
    have inside : ∑ β with c β = c α, K α β = moduleVisit p c (c α) / T (c α) := by
      rw [moduleVisit, sum_div]
      exact sum_congr rfl fun β hβ => by simp only [hK, (mem_filter.1 hβ).2, ite_true]
    have across : ∑ β with ¬ c β = c α, K α β ≤ q (c α) / T (c α) := by
      have h1 : ∑ β with ¬ c β = c α, K α β ≤
          ∑ β, q (c α) / T (c α) * (q (c β) / ∑ i, q i) * (p β / T (c β)) := by
        rw [sum_filter]
        refine sum_le_sum fun β _ => ?_
        have := sum_nonneg fun i (_ : i ∈ univ) => q_nonneg i
        have h0 : 0 ≤ q (c α) / T (c α) * (q (c β) / ∑ i, q i) * (p β / T (c β)) :=
          mul_nonneg (mul_nonneg (div_nonneg (q_nonneg _) (T_nonneg _))
            (div_nonneg (q_nonneg _) this)) (div_nonneg (p_nonneg β) (T_nonneg _))
        by_cases h : c β = c α
        · simpa only [h, not_true_eq_false, ite_false] using h ▸ h0
        · simp only [hK, h, not_false_eq_true, ite_true, ite_false, le_refl]
      refine h1.trans ?_
      have h2 : ∑ β, q (c α) / T (c α) * (q (c β) / ∑ i, q i) * (p β / T (c β)) =
          q (c α) / T (c α) * ∑ j, q j / (∑ i, q i) * (moduleVisit p c j / T j) := by
        rw [mul_sum, ← sum_module c]
        refine sum_congr rfl fun j _ => ?_
        rw [moduleVisit, sum_div, mul_sum, mul_sum]
        exact sum_congr rfl fun β hβ => by rw [(mem_filter.1 hβ).2]; ring
      rw [h2]
      refine mul_le_of_le_one_right (div_nonneg (q_nonneg _) (T_nonneg _)) ?_
      calc ∑ j, q j / (∑ i, q i) * (moduleVisit p c j / T j)
          ≤ ∑ j, q j / (∑ i, q i) := sum_le_sum fun j _ =>
            mul_le_of_le_one_right (div_nonneg (q_nonneg j) (sum_nonneg fun i _ => q_nonneg i))
              (div_le_one_of_le₀ (le_add_of_nonneg_left (q_nonneg j)) (T_nonneg j))
        _ ≤ 1 := by rw [← sum_div]; exact div_self_le_one _
    rw [← sum_filter_add_sum_filter_not univ (fun β => c β = c α), inside]
    calc _ ≤ moduleVisit p c (c α) / T (c α) + q (c α) / T (c α) := by gcongr
      _ = T (c α) / T (c α) := by rw [← add_div, add_comm]
      _ ≤ 1 := div_self_le_one _
  -- the logarithms of the code's probabilities, where the walk steps
  have pos {α β : V} (h : f α β ≠ 0) : 0 < p α ∧ 0 < p β ∧ 0 < T (c α) ∧ 0 < T (c β) ∧
      (c β ≠ c α → 0 < q (c α) ∧ 0 < q (c β) ∧ 0 < ∑ i, q i) := by
    have hpos := lt_of_le_of_ne (f_nonneg α β) h.symm
    have h1 : f α β ≤ p α := f_left α ▸ single_le_sum (fun β _ => f_nonneg α β) (mem_univ β)
    have h2 : f α β ≤ p β := f_right β ▸ single_le_sum (fun α _ => f_nonneg α β) (mem_univ α)
    have visit (γ : V) : p γ ≤ T (c γ) :=
      (single_le_sum (f := p) (fun β _ => p_nonneg β) (by simp :
        γ ∈ univ.filter fun β => c β = c γ)).trans (le_add_of_nonneg_left (q_nonneg _))
    refine ⟨hpos.trans_le h1, hpos.trans_le h2, (hpos.trans_le h1).trans_le (visit α),
      (hpos.trans_le h2).trans_le (visit β), fun hne => ?_⟩
    have h3 : f α β ≤ q (c α) :=
      (single_le_sum (f := f α) (fun β _ => f_nonneg α β) (by simpa using hne :
        β ∈ univ.filter fun β => c β ≠ c α)).trans
      (single_le_sum (f := fun α' => ∑ β with c β ≠ c α, f α' β)
        (fun α' _ => sum_nonneg fun β _ => f_nonneg α' β)
        (by simp : α ∈ univ.filter fun α' => c α' = c α))
    have h4 : f α β ≤ q (c β) := by
      rw [← enter]
      exact (single_le_sum (f := f α) (fun β _ => f_nonneg α β) (by simp :
        β ∈ univ.filter fun β' => c β' = c β)).trans
        (single_le_sum (f := fun α' => ∑ β' with c β' = c β, f α' β')
          (fun α' _ => sum_nonneg fun β' _ => f_nonneg α' β')
          (by simpa using hne.symm : α ∈ univ.filter fun α' => c α' ≠ c β))
    exact ⟨hpos.trans_le h3, hpos.trans_le h4, (hpos.trans_le h3).trans_le
      (single_le_sum (fun i _ => q_nonneg i) (mem_univ _))⟩
  have log_eq (α β : V) : f α β * logb 2 (p α * K α β) =
      f α β * logb 2 (p α) + f α β * logb 2 (p β) - f α β * logb 2 (T (c α)) +
        if c β ≠ c α then f α β * logb 2 (q (c α)) + f α β * logb 2 (q (c β)) -
          f α β * logb 2 (∑ i, q i) - f α β * logb 2 (T (c β)) else 0 := by
    rcases eq_or_ne (f α β) 0 with h | h
    · simp [h]
    obtain ⟨h1, h2, h3, h4, h5⟩ := pos h
    by_cases hc : c β = c α
    · simp only [hK, hc, ite_true, ne_eq, not_true_eq_false, ite_false]
      rw [logb_mul h1.ne' (div_pos h2 h3).ne', logb_div h2.ne' h3.ne']
      ring
    · obtain ⟨h6, h7, h8⟩ := h5 hc
      simp only [hK, hc, ite_false, ne_eq, not_false_eq_true, ite_true]
      rw [logb_mul h1.ne' (by positivity), logb_mul (by positivity) (by positivity),
        logb_mul (by positivity) (by positivity), logb_div h6.ne' h3.ne', logb_div h7.ne' h8.ne',
        logb_div h2.ne' h4.ne']
      ring
  -- Gibbs' inequality for the pairs of successive positions
  have gibbs : ∑ α, ∑ β, f α β * logb 2 (p α * K α β) ≤ ∑ α, ∑ β, f α β * logb 2 (f α β) := by
    have := sum_mul_logb_le_sum_mul_logb_self (s := (univ : Finset (V × V)))
      (p := fun x => f x.1 x.2) (r := fun x => p x.1 * K x.1 x.2) (fun x _ => f_nonneg _ _)
      (fun x _ => mul_nonneg (p_nonneg _) (K_nonneg _ _)) (fun x _ h => by
        by_contra h'
        obtain ⟨h1, h2, h3, h4, h5⟩ := pos h'
        refine (mul_pos h1 ?_).ne' h
        by_cases hc : c x.2 = c x.1
        · simp only [hK, hc, ite_true]; positivity
        · obtain ⟨h6, h7, h8⟩ := h5 hc
          simp only [hK, hc, ite_false]; positivity)
      (by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine sum_le_sum fun α _ => ?_
        simp only [← mul_sum, f_left]
        exact mul_le_of_le_one_right (p_nonneg α) (K_sum α))
    rwa [Fintype.sum_prod_type, Fintype.sum_prod_type] at this
  -- both sides in terms of the rates
  have rate : ∑ α, p α * entropy (P α) =
      ∑ α, p α * logb 2 (p α) - ∑ α, ∑ β, f α β * logb 2 (f α β) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun α _ => ?_
    rcases (p_nonneg α).eq_or_lt with h | h
    · simp [hf, stepRate, ← h]
    · have (β : V) : f α β * logb 2 (f α β) =
          P α β * (p α * logb 2 (p α)) + p α * (P α β * logb 2 (P α β)) := by
        rcases (hP α β).eq_or_lt with h' | h'
        · simp [hf, stepRate, ← h']
        · rw [hf, stepRate, logb_mul h.ne' h'.ne']; ring
      simp only [this, sum_add_distrib, ← sum_mul, hP', ← mul_sum, entropy]
      ring
  have code : ∑ α, ∑ β, f α β * logb 2 (p α * K α β) =
      ∑ α, p α * logb 2 (p α) - codelength P p c := by
    have left (g : V → ℝ) : ∑ α, ∑ β, f α β * g α = ∑ α, p α * g α := by
      simp only [← sum_mul, f_left]
    have right (g : V → ℝ) : ∑ α, ∑ β, f α β * g β = ∑ β, p β * g β := by
      rw [sum_comm]; simp only [← sum_mul, f_right]
    have byModule (g : ι → ℝ) : ∑ α, p α * g (c α) = ∑ i, moduleVisit p c i * g i := by
      rw [← sum_module c]
      refine sum_congr rfl fun i _ => ?_
      rw [moduleVisit, sum_mul]
      exact sum_congr rfl fun α hα => by rw [(mem_filter.1 hα).2]
    have a1 := sum_across_left f c fun i => logb 2 (q i)
    have a2 := sum_across_right f c fun i => logb 2 (q i)
    have a3 := sum_across_left f c fun _ => logb 2 (∑ i, q i)
    have a4 := sum_across_right f c fun i => logb 2 (T i)
    simp only [enter] at a2 a4
    simp only [log_eq, sum_add_distrib, sum_sub_distrib, ← sum_filter]
    rw [left fun α => logb 2 (p α), right fun β => logb 2 (p β), left fun α => logb 2 (T (c α)),
      byModule fun i => logb 2 (T i), a1, a2, a3, a4, codelength,
      equation4 p_nonneg q_nonneg, ← sum_mul]
    have e : ∑ i, (q i + ∑ α with c α = i, p α) * logb 2 (q i + ∑ α with c α = i, p α) =
        ∑ i, q i * logb 2 (T i) + ∑ i, moduleVisit p c i * logb 2 (T i) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [← add_mul]; rfl
    rw [e]
    ring
  linarith

/-- **Section 4** (`sec4:one-module`): a network without a pattern of flow has its minimum at one
single module. When the next position of the walker does not depend on the current one, no partition has
a shorter description. -/
theorem codelength_one_module_le (hp : IsSteadyState P p) (independent : ∀ α β, P α β = p β)
    (c : V → ι) : codelength P p (fun _ => ()) ≤ codelength P p c := by
  have h := entropyRate_le_codelength (fun α β => independent α β ▸ hp.1 β)
    (fun α => by simp only [independent, hp.2.1]) hp c
  have e : P = fun _ => p := by ext α β; exact independent α β
  have one : codelength P p (fun _ => ()) = entropy p := by
    rw [codelength]
    exact mapEquation_const hp.1 hp.2.1 (by simp [exitRate])
  rw [one]
  refine le_trans (le_of_eq ?_) h
  rw [e, ← sum_mul, hp.2.1, one_mul]

end Rosvall2009
