module

public import Rosvall2009.Search.NatFlow

/-! # The extensions can improve on the core algorithm: single nodes

On a tree with eight nodes, the core algorithm stops at two modules, and the single-node movements
then move one node and decrease the map equation (`exists_movements_lt`). -/

@[expose] public section

namespace Rosvall2009

open Finset

/-- The links of the tree. -/
def treeLinks : List (Fin 8 × Fin 8) := [(0, 1), (0, 2), (0, 4), (1, 3), (4, 5), (5, 6), (5, 7)]

/-- The weights of the tree. -/
def treeWeight (α β : Fin 8) : ℕ := if (α, β) ∈ treeLinks ∨ (β, α) ∈ treeLinks then 1 else 0

/-- The degrees of the nodes. -/
def treeDegree : Fin 8 → ℕ := ![3, 2, 1, 1, 2, 3, 1, 1]

theorem sum_treeWeight : ∀ α, ∑ β, treeWeight α β = treeDegree α := by decide +kernel

theorem treeWeight_comm : ∀ α β, treeWeight α β = treeWeight β α := by decide +kernel

/-- The first level: the modules `{0, 2, 4}`, `{1, 3}` and `{5, 6, 7}`. -/
def treeFirstTurns : List (Fin 8 × (Fin 8 → Fin 8)) :=
  [(2, ![0, 1, 0, 3, 4, 5, 6, 7]), (4, ![0, 1, 0, 3, 0, 5, 6, 7]), (0, ![0, 1, 0, 3, 0, 5, 6, 7]),
    (7, ![0, 1, 0, 3, 0, 5, 6, 5]), (5, ![0, 1, 0, 3, 0, 5, 6, 5]), (1, ![0, 3, 0, 3, 0, 5, 6, 5]),
    (6, ![0, 3, 0, 3, 0, 5, 5, 5]), (3, ![0, 3, 0, 3, 0, 5, 5, 5])]

/-- The second level, on the three modules of the first: the modules `{0, 1, 2, 3, 4}` and
`{5, 6, 7}`. -/
def treeSecondTurns : List (Fin 3 × (Fin 3 → Fin 3)) :=
  [(1, ![0, 0, 2]), (0, ![0, 0, 2]), (2, ![0, 0, 2])]

/-- The single-node movements: the node `4` moves to the module `{5, 6, 7}`. -/
def treeNodeTurns : List (Fin 8 × (Fin 8 → Fin 8)) :=
  [(4, ![0, 0, 0, 0, 5, 5, 5, 5]), (0, ![0, 0, 0, 0, 5, 5, 5, 5]), (1, ![0, 0, 0, 0, 5, 5, 5, 5]),
    (2, ![0, 0, 0, 0, 5, 5, 5, 5]), (3, ![0, 0, 0, 0, 5, 5, 5, 5]), (5, ![0, 0, 0, 0, 5, 5, 5, 5]),
    (6, ![0, 0, 0, 0, 5, 5, 5, 5]), (7, ![0, 0, 0, 0, 5, 5, 5, 5])]

/-- The names of the modules of the first level, of the core algorithm, and of its extension. -/
def treeFirst : Fin 8 → Fin 3 := ![0, 1, 0, 1, 0, 2, 2, 2]

@[inherit_doc treeFirst]
def treeCore : Fin 8 → Fin 2 := ![0, 0, 0, 0, 0, 1, 1, 1]

@[inherit_doc treeFirst]
def treeMoved : Fin 8 → Fin 2 := ![0, 0, 0, 0, 1, 1, 1, 1]

theorem tree_coreAlgorithm :
    CoreAlgorithm (natFlow 14 treeDegree treeWeight) (Setoid.ker treeCore) := by
  have first : Level (natFlow 14 treeDegree treeWeight) (Setoid.ker id) (Setoid.ker treeFirst) :=
    level_natFlow (by norm_num) Function.surjective_id (d' := treeDegree) (f' := treeWeight)
      (by decide +kernel) (by decide +kernel) treeFirstTurns (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have second : Level (natFlow 14 treeDegree treeWeight) (Setoid.ker treeFirst)
      (Setoid.ker treeCore) :=
    level_natFlow (by norm_num) (by decide +kernel) (d' := ![6, 3, 5])
      (f' := ![![4, 1, 1], ![1, 2, 0], ![1, 0, 4]]) (by decide +kernel) (by decide +kernel)
      treeSecondTurns (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨(Relation.ReflTransGen.single first).tail second,
    level_self_natFlow (by norm_num) (by decide +kernel) (d' := ![9, 5]) (f' := ![![8, 1], ![1, 4]])
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem tree_movements : Movements (natFlow 14 treeDegree treeWeight) ⊥ (Setoid.ker treeCore)
    (Setoid.ker treeMoved) :=
  movements_natFlow (g := id) (by norm_num) Function.surjective_id (d' := treeDegree)
    (f' := treeWeight) (by decide +kernel) (by decide +kernel) (c := ![0, 0, 0, 0, 0, 5, 5, 5])
    treeNodeTurns (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    (level_self_natFlow (by norm_num) (by decide +kernel) (d' := ![7, 7])
      (f' := ![![6, 1], ![1, 6]]) (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- **Section 5** (`sec5:improve`): the single-node movements can improve on the core algorithm. On
some undirected network, applied to a result of the core algorithm, they decrease the map
equation. -/
theorem exists_movements_lt : ∃ (w : Fin 8 → Fin 8 → ℝ) (p : Fin 8 → ℝ), (∀ α β, 0 ≤ w α β) ∧
    (∀ α β, w α β = w β α) ∧ IsSteadyState (linkWalk w) p ∧
    ∃ M M', CoreAlgorithm (Flow.ofWalk (linkWalk w) p w) M ∧
      Movements (Flow.ofWalk (linkWalk w) p w) ⊥ M M' ∧
      (Flow.ofWalk (linkWalk w) p w).lengthOf M' < (Flow.ofWalk (linkWalk w) p w).lengthOf M := by
  refine ⟨fun α β => treeWeight α β, fun α => treeDegree α / (14 : ℕ), fun α β => Nat.cast_nonneg _,
    fun α β => congrArg _ (treeWeight_comm α β), isSteadyState_natWeights sum_treeWeight
      treeWeight_comm (by decide +kernel) (by norm_num), Setoid.ker treeCore, Setoid.ker treeMoved, ?_⟩
  rw [ofWalk_natFlow sum_treeWeight]
  refine ⟨tree_coreAlgorithm, tree_movements, ?_⟩
  rw [ker_eq_ker (c := treeCore) (g := (![0, 0, 0, 0, 0, 5, 5, 5] : Fin 8 → Fin 8))
      (by decide +kernel),
    ker_eq_ker (c := treeMoved) (g := (![0, 0, 0, 0, 5, 5, 5, 5] : Fin 8 → Fin 8))
      (by decide +kernel),
    ← Flow.length_eq_lengthOf, ← Flow.length_eq_lengthOf, length_lt_iff _ _ (by norm_num)]
  decide +kernel

end Rosvall2009
