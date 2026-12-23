module

public import Rosvall2009.Comparison.Flow

/-! # A source-sink network on which one module is not optimal

`48` disjoint links on `96` nodes: every node is a source or a sink, and no movement along the links is
longer than one step. With `τ = 0.15`, the partition into the pairs that the links join has a shorter
description than one single module (`exists_sourceSink_codelength_lt`): the index codebook is long, but
the walker follows a link often enough from each source. -/

@[expose] public section

namespace Rosvall2009

open Finset Real Certificate

/-- The `48` links `0 → 1`, `2 → 3`, …, `94 → 95`. -/
def disjointLinks : List (Fin 96 × Fin 96) :=
  (List.finRange 48).map fun k =>
    (⟨2 * k.val, by have := k.isLt; omega⟩, ⟨2 * k.val + 1, by have := k.isLt; omega⟩)

namespace Certificate.DisjointLinks

/-- The weight of the link from `α` to `β`. -/
def link (α β : Fin 96) : ℕ := if α.val % 2 = 0 ∧ β.val = α.val + 1 then 1 else 0

theorem mem_disjointLinks (α β : Fin 96) :
    (α, β) ∈ disjointLinks ↔ α.val % 2 = 0 ∧ β.val = α.val + 1 := by
  simp only [disjointLinks, List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨k, rfl, rfl⟩
    exact ⟨by simp, rfl⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨α.val / 2, by omega⟩, Fin.ext (by simp only; omega), Fin.ext (by simp only; omega)⟩

theorem ofLinks_eq_link (α β : Fin 96) : ofLinks disjointLinks α β = link α β := by
  rw [ofLinks, link]
  simp only [mem_disjointLinks]
  split_ifs <;> simp

theorem isSourceSink : IsSourceSink (ofLinks disjointLinks) := by
  intro α β γ h
  rw [ofLinks_eq_link] at h ⊢
  have h' : α.val % 2 = 0 ∧ β.val = α.val + 1 := by
    by_contra h''
    exact h (by rw [link, ite_eq_right h'', Nat.cast_zero])
  rw [link, ite_eq_right (by omega), Nat.cast_zero]

theorem sum_link : ∀ α : Fin 96, ∑ β, link α β = if α.val % 2 = 0 then 1 else 0 := by
  decide +kernel

/-- The visit rates, in units of `1 / 262656`. -/
def visit (α : Fin 96) : ℕ := if α.val % 2 = 0 then 1920 else 3552

/-- The rates of the steps, in units of `1 / 262656`. -/
def step (α β : Fin 96) : ℕ := if α.val % 2 = 0 then 1632 * link α β + 3 else 37

theorem sum_visit : ∑ α, visit α = 262656 := by decide +kernel

theorem sum_step : ∀ β, ∑ α, step α β = visit β := by decide +kernel

theorem visit_mul_surfer (α β : Fin 96) :
    (visit α : ℝ) * surfer 0.15 (uniform (Fin 96)) (ofLinks disjointLinks) α β = step α β := by
  have h : ∑ γ, ofLinks disjointLinks α γ = if α.val % 2 = 0 then 1 else 0 := by
    simp only [ofLinks_eq_link]
    exact_mod_cast sum_link α
  rw [surfer, h, visit, step, uniform, Fintype.card_fin, ofLinks_eq_link]
  split_ifs with h1
  · norm_num at *
  · push_cast; ring
  · norm_num
  · norm_num at *

theorem isSteadyState : IsSteadyState (surfer 0.15 (uniform (Fin 96)) (ofLinks disjointLinks))
    (fun α => (visit α : ℝ) / 262656) := by
  refine ⟨fun α => by positivity, ?_, fun β => ?_⟩
  · rw [← sum_div, ← Nat.cast_sum, sum_visit]
    norm_num
  · simp only [div_mul_eq_mul_div, visit_mul_surfer, ← sum_div]
    rw [← Nat.cast_sum, sum_step]

/-- The module of a node: the pair of nodes that a link joins. -/
def pairs (α : Fin 96) : Fin 48 := ⟨α.val / 2, by omega⟩

theorem cut_pairs : ∀ i, cut step (module pairs i) = 3760 := by decide +kernel

theorem visit_pairs : ∀ i, ∑ α ∈ module pairs i, visit α = 5472 := by decide +kernel

end Certificate.DisjointLinks

open Certificate.DisjointLinks

/-- That every node is a source or a sink does not suffice for the minimum to be at one single module
(`sec4:one-module`): some network of `96` nodes whose links allow no movement longer than one step has
a partition into `48` modules with a shorter description than one single module. -/
theorem exists_sourceSink_codelength_lt :
    ∃ links : List (Fin 96 × Fin 96), IsSourceSink (ofLinks links) ∧
      ∃ c : Fin 96 → Fin 48, ∀ p, IsSteadyState (surfer 0.15 (uniform (Fin 96)) (ofLinks links)) p →
        codelength (surfer 0.15 (uniform (Fin 96)) (ofLinks links)) p c <
          codelength (surfer 0.15 (uniform (Fin 96)) (ofLinks links)) p (fun _ => ()) := by
  refine ⟨disjointLinks, isSourceSink, pairs, fun p hp => ?_⟩
  have hp' := (existsUnique_isSteadyState_surfer (w := ofLinks disjointLinks) (τ := 0.15)
    (fun α β => by rw [ofLinks_eq_link]; positivity) (by norm_num) (by norm_num)
    (t := uniform (Fin 96)) (fun α => uniform_nonneg α) sum_uniform).unique hp isSteadyState
  have hd (α : Fin 96) : ((262656 : ℕ) : ℝ) * p α = visit α := by
    rw [hp']; push_cast; field_simp
  have hf (α β : Fin 96) : ((262656 : ℕ) : ℝ) *
      stepRate (surfer 0.15 (uniform (Fin 96)) (ofLinks disjointLinks)) p α β = step α β := by
    rw [stepRate, ← mul_assoc, hd, visit_mul_surfer]
  have many := mul_codelength (by norm_num) hd hf pairs
  have one := mul_codelength (by norm_num) hd hf fun _ => ()
  rw [mapEquation_cast] at many
  simp only [cut_pairs, visit_pairs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    smul_eq_mul] at many
  rw [mapEquation_of_module_eq_univ _ _ (i := ()) (by ext; simp [module]), sum_visit] at one
  have b₁ := logb_bounds (n := 262656) (g := 147479) (by norm_num) (by decide +kernel)
    (by decide +kernel)
  have b₂ := logb_bounds (n := 180480) (g := 143044) (by norm_num) (by decide +kernel)
    (by decide +kernel)
  have b₃ := logb_bounds (n := 3760) (g := 97292) (by norm_num) (by decide +kernel)
    (by decide +kernel)
  have b₄ := logb_bounds (n := 9232) (g := 107908) (by norm_num) (by decide +kernel)
    (by decide +kernel)
  norm_num only at many one b₁ b₂ b₃ b₄
  linarith

end Rosvall2009
