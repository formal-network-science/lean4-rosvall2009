module

public import MarkovChains.Stationary.Basic
public import Rosvall2009.MapEquation.Expanded

/-! # The flow of the walker between the modules

In a steady state the walker enters a module at the rate at which it exits it
(`sum_enter_eq_exitRate`), and a module codebook is used at a rate of at most one
(`moduleVisit_add_exitRate_le_one`). -/

@[expose] public section

namespace Rosvall2009

open Finset

variable {V ι κ : Type*} [Fintype V] [DecidableEq ι] [DecidableEq κ] {P : Matrix V V ℝ} {p : V → ℝ}

omit [DecidableEq ι] in
/-- The steady states of the paper are the stationary laws of the package `MarkovChains`. -/
theorem isSteadyState_iff_isStationary : IsSteadyState P p ↔ MarkovChain.IsStationary P p := by
  simp only [IsSteadyState, MarkovChain.IsStationary, funext_iff, Matrix.vecMul, dotProduct]

omit [Fintype V] in
theorem stepRate_nonneg (hP : ∀ α β, 0 ≤ P α β) (hp : ∀ α, 0 ≤ p α) (α β : V) :
    0 ≤ stepRate P p α β := mul_nonneg (hp α) (hP α β)

theorem sum_stepRate (hP : ∀ α, ∑ β, P α β = 1) (p : V → ℝ) (α : V) :
    ∑ β, stepRate P p α β = p α := by
  simp only [stepRate, ← mul_sum, hP, mul_one]

/-- The rate of the steps that stay in the module `i`, and the exit probability. -/
theorem sum_stay_add_exitRate (f : V → V → ℝ) (c : V → ι) (i : ι) :
    ∑ α with c α = i, ∑ β with c β = i, f α β + exitRate f c i = ∑ α with c α = i, ∑ β, f α β := by
  rw [exitRate, ← sum_add_distrib]
  exact sum_congr rfl fun α _ => sum_filter_add_sum_filter_not _ _ _

/-- **Section 2** (`sec2:enter-exit`): the rate at which the walker enters a module is the rate at
which it exits it. -/
theorem sum_enter_eq_exitRate (hP : ∀ α, ∑ β, P α β = 1) (hp : IsSteadyState P p) (c : V → ι)
    (i : ι) :
    ∑ α with c α ≠ i, ∑ β with c β = i, stepRate P p α β = exitRate (stepRate P p) c i := by
  have h1 := sum_stay_add_exitRate (stepRate P p) c i
  simp only [sum_stepRate hP] at h1
  have h2 : ∑ α with c α = i, ∑ β with c β = i, stepRate P p α β +
      ∑ α with c α ≠ i, ∑ β with c β = i, stepRate P p α β = ∑ β with c β = i, p β := by
    rw [sum_filter_add_sum_filter_not, sum_comm]
    exact sum_congr rfl fun β _ => hp.2.2 β
  linarith

/-- **Section 2** (`sec2:shorter`): the module codebook is used at a rate of at most `1`, so that
the length `-log (p_α / p_↻^i)` of the codeword of a node of the module `i` is at most the length
`-log p_α` in a single codebook. For Huffman codes, whose lengths are whole numbers, the codeword in
the module can be longer (`exists_codeword_longer`). -/
theorem moduleVisit_add_exitRate_le_one (hP : ∀ α β, 0 ≤ P α β) (hP' : ∀ α, ∑ β, P α β = 1)
    (hp : IsSteadyState P p) (c : V → ι) (i : ι) :
    moduleVisit p c i + exitRate (stepRate P p) c i ≤ 1 := by
  rw [← sum_enter_eq_exitRate hP' hp, ← hp.2.1, ← sum_filter_add_sum_filter_not univ (c · = i),
    moduleVisit]
  gcongr with α _
  calc ∑ β with c β = i, stepRate P p α β ≤ ∑ β, stepRate P p α β :=
        sum_le_univ_sum_of_nonneg fun β => stepRate_nonneg hP hp.1 α β
    _ = p α := sum_stepRate hP' p α

/-- The total of the exit probabilities, `q_↷`, is the rate of the steps that change the module
(`sec3:switch`). -/
theorem sum_exitRate [Fintype ι] (f : V → V → ℝ) (c : V → ι) :
    ∑ i, exitRate f c i = ∑ α, ∑ β with c β ≠ c α, f α β := by
  rw [← sum_module c]
  refine sum_congr rfl fun i _ => sum_congr rfl fun α hα => ?_
  rw [(mem_filter.1 hα).2]

/-- When two modules or more are joined, their exit probabilities add up to at least that of the
union. -/
theorem exitRate_comp_le [Fintype κ] {f : V → V → ℝ} (hf : ∀ α β, 0 ≤ f α β) (parts : V → κ)
    (g : κ → ι) (i : ι) : exitRate f (g ∘ parts) i ≤ ∑ k with g k = i, exitRate f parts k := by
  have e : exitRate f (g ∘ parts) i =
      ∑ k with g k = i, ∑ α with parts α = k, ∑ β with g (parts β) ≠ i, f α β := by
    rw [exitRate, ← sum_fiberwise_of_maps_to (s := {α | (g ∘ parts) α = i}) (t := {k | g k = i})
      (g := parts) fun α hα => by simpa using hα]
    refine sum_congr rfl fun k hk => sum_congr (Finset.ext fun α => ?_) fun _ _ => rfl
    simp only [Function.comp_apply, mem_filter, mem_univ, true_and] at hk ⊢
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hk, h⟩⟩
  rw [e]
  refine sum_le_sum fun k hk => sum_le_sum fun α _ => ?_
  refine sum_le_sum_of_subset_of_nonneg (fun β hβ => ?_) fun β _ _ => hf α β
  simp only [mem_filter, mem_univ, true_and] at hβ hk ⊢
  rintro rfl
  exact hβ hk

/-- **Figure 2** (`fig2:index-mono`): the description length for module transitions does not
decrease when the modules are divided. The paper states this for the partitions into `m` modules
that it plots, which need not divide one another. -/
theorem index_term_mono [Fintype ι] [Fintype κ] {f : V → V → ℝ} (hf : ∀ α β, 0 ≤ f α β)
    (parts : V → κ) (g : κ → ι) :
    (∑ i, exitRate f (g ∘ parts) i) * indexEntropy (exitRate f (g ∘ parts)) ≤
      (∑ k, exitRate f parts k) * indexEntropy (exitRate f parts) := by
  rw [sum_mul_indexEntropy (exitRate_nonneg hf _), sum_mul_indexEntropy (exitRate_nonneg hf _)]
  refine (Real.sum_mul_logb_sub_le (fun i _ => exitRate_nonneg hf _ i)
    fun i _ => exitRate_comp_le hf parts g i).trans ?_
  rw [sum_fiberwise]
  refine sub_le_sub_left ?_ _
  rw [← sum_fiberwise univ g fun k => exitRate f parts k * Real.logb 2 (exitRate f parts k)]
  exact sum_le_sum fun i _ => Real.sum_mul_logb_le_mul_logb_sum fun k _ => exitRate_nonneg hf _ k

end Rosvall2009
