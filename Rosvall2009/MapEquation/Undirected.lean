module

public import MarkovChains.Stationary.Basic
public import Rosvall2009.MapEquation.Flow

/-! # Undirected weighted networks

Section 3.1: on a nonempty connected undirected network with positive weighted degree at each node,
the visit rates are the relative weights of the nodes (`isSteadyState_linkWalk_iff`). With the
relative weights as visit rates, the map equation takes the form of Eq. (5) (`equation5`). -/

@[expose] public section

namespace Rosvall2009

open Finset Real

variable {V ι : Type*} [Fintype V] {w : V → V → ℝ}

/-- A nonnegative matrix in which every node leads to every node by steps with positive entries is
irreducible. -/
theorem _root_.Matrix.IsIrreducible.of_transGen {n : Type*} {A : Matrix n n ℝ}
    (nonneg : ∀ i j, 0 ≤ A i j) (h : ∀ i j, Relation.TransGen (fun x y => 0 < A x y) i j) :
    A.IsIrreducible := by
  refine ⟨nonneg, fun i j => ?_⟩
  let := Matrix.toQuiver A
  have : ∃ q : Quiver.Path i j, 0 < q.length := by
    induction h i j with
    | single h => exact ⟨Quiver.Hom.toPath ⟨h⟩, by simp⟩
    | tail _ h ih =>
      obtain ⟨q, _⟩ := ih
      exact ⟨q.cons ⟨h⟩, by simp⟩
  exact this

theorem sum_relativeWeight (w : V → V → ℝ) (α : V) :
    ∑ β, relativeWeight w α β = (∑ β, w α β) / ∑ γ, ∑ δ, w γ δ := by
  simp only [relativeWeight, sum_div]

/-- The rate of the steps along a link is its relative weight. -/
theorem stepRate_linkWalk (nonneg : ∀ α β, 0 ≤ w α β) {p : V → ℝ}
    (hp : ∀ α, p α = ∑ β, relativeWeight w α β) (α β : V) :
    stepRate (linkWalk w) p α β = relativeWeight w α β := by
  rw [stepRate, hp, sum_relativeWeight, linkWalk, relativeWeight]
  rcases eq_or_ne (∑ γ, w α γ) 0 with h | h
  · rw [(sum_eq_zero_iff_of_nonneg fun γ _ => nonneg α γ).1 h β (mem_univ β)]
    simp
  · field_simp

theorem linkWalk_nonneg (nonneg : ∀ α β, 0 ≤ w α β) (α β : V) : 0 ≤ linkWalk w α β :=
  div_nonneg (nonneg α β) (sum_nonneg fun γ _ => nonneg α γ)

/-- Every node of a connected network has a link. -/
theorem sum_weight_pos (nonneg : ∀ α β, 0 ≤ w α β)
    (connected : ∀ α β, Relation.TransGen (fun x y => 0 < w x y) α β) (α : V) :
    0 < ∑ β, w α β := by
  obtain ⟨β, h, -⟩ := Relation.TransGen.head'_iff.1 (connected α α)
  exact h.trans_le (single_le_sum (f := w α) (fun γ _ => nonneg α γ) (mem_univ β))

theorem sum_linkWalk (nonneg : ∀ α β, 0 ≤ w α β)
    (connected : ∀ α β, Relation.TransGen (fun x y => 0 < w x y) α β) (α : V) :
    ∑ β, linkWalk w α β = 1 := by
  simp only [linkWalk, ← sum_div]
  exact div_self (sum_weight_pos nonneg connected α).ne'

theorem linkWalk_isIrreducible (nonneg : ∀ α β, 0 ≤ w α β)
    (connected : ∀ α β, Relation.TransGen (fun x y => 0 < w x y) α β) :
    (linkWalk w).IsIrreducible :=
  .of_transGen (linkWalk_nonneg nonneg) fun α β => Relation.TransGen.mono
    (fun x _ h => div_pos h (sum_weight_pos nonneg connected x)) α β (connected α β)

/-- **Section 3.1** (`sec3.1:visit`): on a nonempty connected undirected network with positive
weighted degree at each node, the node visit frequencies are the relative weights
`w_α = ∑_β w_αβ / ∑ w` of the nodes. The hypothesis `connected` asks for a path of positive length
from each node to each node, itself included, and so excludes a single node without a link to
itself, from which the link walk has no step. -/
theorem isSteadyState_linkWalk_iff (nonneg : ∀ α β, 0 ≤ w α β)
    (undirected : ∀ α β, w α β = w β α)
    (connected : ∀ α β, Relation.TransGen (fun x y => 0 < w x y) α β) (nonempty : Nonempty V)
    (p : V → ℝ) : IsSteadyState (linkWalk w) p ↔ ∀ α, p α = ∑ β, relativeWeight w α β := by
  classical
  have hW : 0 < ∑ γ, ∑ δ, w γ δ :=
    sum_pos (fun α _ => sum_weight_pos nonneg connected α) univ_nonempty
  have steady {p : V → ℝ} (hp : ∀ α, p α = ∑ β, relativeWeight w α β) :
      IsSteadyState (linkWalk w) p := by
    refine ⟨fun α => ?_, ?_, fun β => ?_⟩
    · rw [hp, sum_relativeWeight]
      exact div_nonneg (sum_weight_pos nonneg connected α).le hW.le
    · simp only [hp, sum_relativeWeight, ← sum_div]
      exact div_self hW.ne'
    · have := fun α => stepRate_linkWalk nonneg hp α β
      simp only [stepRate] at this
      rw [sum_congr rfl fun α _ => this α, hp]
      simp only [relativeWeight]
      exact sum_congr rfl fun α _ => by rw [undirected]
  refine ⟨fun h => ?_, steady⟩
  have h' := steady (p := fun α => ∑ β, relativeWeight w α β) fun _ => rfl
  exact congrFun ((isSteadyState_iff_isStationary.1 h).eq_of_isIrreducible
    (linkWalk_isIrreducible nonneg connected) (isSteadyState_iff_isStationary.1 h'))

/-- **Equation (5)** (`eq:undirected`): the map equation of an undirected network, with the relative
weights `w_α` of the nodes, `w_i` of the modules and `w_{i↷}` of the links that exit the modules. -/
theorem equation5 [Fintype ι] [DecidableEq ι] (nonneg : ∀ α β, 0 ≤ w α β) {rel : V → ℝ}
    (hrel : ∀ α, rel α = ∑ β, relativeWeight w α β) {exit : ι → ℝ} {c : V → ι}
    (hexit : ∀ i, exit i = ∑ α with c α = i, ∑ β with c β ≠ i, relativeWeight w α β) :
    codelength (linkWalk w) rel c =
      (∑ i, exit i) * logb 2 (∑ i, exit i) - 2 * ∑ i, exit i * logb 2 (exit i)
        - ∑ α, rel α * logb 2 (rel α)
        + ∑ i, (exit i + ∑ α with c α = i, rel α) *
          logb 2 (exit i + ∑ α with c α = i, rel α) := by
  have rel_nonneg (α β : V) : 0 ≤ relativeWeight w α β :=
    div_nonneg (nonneg α β) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => nonneg _ _)
  have e : exitRate (stepRate (linkWalk w) rel) c = exit := by
    funext i
    simp only [exitRate, hexit, stepRate_linkWalk nonneg hrel]
  rw [codelength, e]
  refine equation4 (fun α => ?_) (fun i => ?_) c
  · rw [hrel]; exact sum_nonneg fun β _ => rel_nonneg α β
  · rw [hexit]; exact sum_nonneg fun α _ => sum_nonneg fun β _ => rel_nonneg α β

end Rosvall2009
