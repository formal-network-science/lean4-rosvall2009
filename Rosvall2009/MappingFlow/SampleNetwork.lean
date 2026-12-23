module

public import Rosvall2009.MapEquation.Undirected

/-! # The rates of the walk on the network of Figs. 1 and 2

The link weights are natural numbers, of sum `286` over both ends of each link, so that all the
rates of the walk are multiples of `1 / 286`. -/

@[expose] public section

namespace Rosvall2009

open Finset

/-- The weights of the network of Figs. 1 and 2, as natural numbers. -/
def sampleWeight (α β : Fin 25) : ℕ :=
  (sampleLinks.map fun e =>
    if (e.1, e.2.1) = (α, β) ∨ (e.1, e.2.1) = (β, α) then e.2.2 else 0).sum

/-- The total weight of the links of each node. -/
def sampleDegree : Fin 25 → ℕ :=
  ![8, 16, 15, 10, 20, 2, 19, 11, 8, 16, 11, 6, 17, 9, 10, 7, 23, 4, 10, 8, 13, 14, 10, 12, 7]

theorem sampleNetwork_eq (α β : Fin 25) : sampleNetwork α β = sampleWeight α β := rfl

theorem sampleWeight_comm : ∀ α β, sampleWeight α β = sampleWeight β α := by decide +kernel

theorem sum_sampleWeight : ∀ α, ∑ β, sampleWeight α β = sampleDegree α := by decide +kernel

theorem sum_sampleDegree : ∑ α, sampleDegree α = 286 := by decide +kernel

theorem sampleDegree_pos : ∀ α, 0 < sampleDegree α := by decide +kernel

theorem sum_sampleNetwork (α : Fin 25) : ∑ β, sampleNetwork α β = sampleDegree α := by
  simp only [sampleNetwork_eq, ← sum_sampleWeight, Nat.cast_sum]

/-- A neighbour of each node on the way to the node `12`. -/
def sampleParent : Fin 25 → Fin 25 :=
  ![1, 2, 9, 6, 1, 4, 9, 1, 7, 12, 6, 14, 9, 12, 9, 12, 12, 16, 14, 16, 16, 20, 16, 21, 21]

theorem sampleParent_linked : ∀ α, 0 < sampleWeight α (sampleParent α) := by decide +kernel

theorem sampleParent_iterate : ∀ α, sampleParent^[4] α = 12 ∨ sampleParent^[5] α = 12 := by
  decide +kernel

/-- The network of Figs. 1 and 2 is connected. -/
theorem sampleNetwork_connected (α β : Fin 25) :
    Relation.TransGen (fun x y => 0 < sampleNetwork x y) α β := by
  have step (α : Fin 25) : 0 < sampleNetwork α (sampleParent α) := by
    rw [sampleNetwork_eq]; exact_mod_cast sampleParent_linked α
  have symm : ∀ {α β : Fin 25}, 0 < sampleNetwork α β → 0 < sampleNetwork β α := by
    intro α β h; rwa [sampleNetwork_eq, sampleWeight_comm, ← sampleNetwork_eq]
  have up (α : Fin 25) (n : ℕ) :
      Relation.TransGen (fun x y => 0 < sampleNetwork x y) α (sampleParent^[n + 1] α) := by
    induction n with
    | zero => exact .single (step α)
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.tail (step _)
  have root (α : Fin 25) : Relation.TransGen (fun x y => 0 < sampleNetwork x y) α 12 := by
    rcases sampleParent_iterate α with h | h
    · exact h ▸ up α 3
    · exact h ▸ up α 4
  have : Std.Symm (fun x y => 0 < sampleNetwork x y) := ⟨fun _ _ => symm⟩
  exact (root α).trans (symm_of _ (root β))

variable {p : Fin 25 → ℝ} (hp : IsSteadyState (linkWalk sampleNetwork) p)
include hp

/-- The visit rates: the relative weights of the nodes. -/
theorem sample_visit (α : Fin 25) : 286 * p α = sampleDegree α := by
  have h := (isSteadyState_linkWalk_iff (fun α β => by rw [sampleNetwork_eq]; positivity)
    (fun α β => by rw [sampleNetwork_eq, sampleWeight_comm, ← sampleNetwork_eq])
    sampleNetwork_connected ⟨0⟩ p).1 hp α
  have total : ∑ α, (sampleDegree α : ℝ) = 286 := by exact_mod_cast sum_sampleDegree
  simp only [relativeWeight, ← sum_div, sum_sampleNetwork, total] at h
  rw [h]
  field_simp

theorem sample_visit_eq (α : Fin 25) : p α = sampleDegree α / 286 := by
  rw [← sample_visit hp]; field_simp

/-- The rates of the steps: the relative weights of the links. -/
theorem sample_step (α β : Fin 25) :
    286 * stepRate (linkWalk sampleNetwork) p α β = sampleWeight α β := by
  have h : (sampleDegree α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (sampleDegree_pos α).ne'
  rw [stepRate, ← mul_assoc, sample_visit hp, linkWalk, sum_sampleNetwork, mul_div_cancel₀ _ h,
    sampleNetwork_eq]

end Rosvall2009
