module

public import Rosvall2009.Search.NatFlow

/-! # The extensions can improve on the core algorithm: submodules

On a network of nine nodes, the core algorithm stops at the modules `{0, 1, 2, 4, 5, 6, 8}` and
`{3, 7}`. Applied to the first of them as a network on its own, it finds the submodules
`{0, 1, 4, 5, 8}` and `{2, 6}`, and to the second, a single one. When the submodules are freely
movable, `{2, 6}` joins `{3, 7}`, and the map equation decreases (`exists_submodule_movements_lt`).
-/

@[expose] public section

namespace Rosvall2009

open Finset

/-- The links of the network. -/
def nineLinks : List (Fin 9 × Fin 9) :=
  [(0, 1), (0, 4), (0, 5), (1, 2), (1, 4), (2, 3), (2, 6), (3, 7), (4, 8)]

/-- The weights of the network. -/
def nineWeight (α β : Fin 9) : ℕ := if (α, β) ∈ nineLinks ∨ (β, α) ∈ nineLinks then 1 else 0

/-- The degrees of the nodes. -/
def nineDegree : Fin 9 → ℕ := ![3, 3, 3, 2, 3, 1, 1, 1, 1]

theorem sum_nineWeight : ∀ α, ∑ β, nineWeight α β = nineDegree α := by decide +kernel

theorem nineWeight_comm : ∀ α β, nineWeight α β = nineWeight β α := by decide +kernel

/-! ### The core algorithm -/

/-- The first level: the modules `{0, 5}`, `{1, 2, 6}`, `{3, 7}` and `{4, 8}`. -/
def nineFirstTurns : List (Fin 9 × (Fin 9 → Fin 9)) :=
  [(0, ![5, 1, 2, 3, 4, 5, 6, 7, 8]), (4, ![5, 1, 2, 3, 8, 5, 6, 7, 8]),
    (5, ![5, 1, 2, 3, 8, 5, 6, 7, 8]), (1, ![5, 2, 2, 3, 8, 5, 6, 7, 8]),
    (8, ![5, 2, 2, 3, 8, 5, 6, 7, 8]), (6, ![5, 2, 2, 3, 8, 5, 2, 7, 8]),
    (3, ![5, 2, 2, 7, 8, 5, 2, 7, 8]), (2, ![5, 2, 2, 7, 8, 5, 2, 7, 8]),
    (7, ![5, 2, 2, 7, 8, 5, 2, 7, 8])]

/-- The second level, on the four modules of the first. -/
def nineSecondTurns : List (Fin 4 × (Fin 4 → Fin 4)) :=
  [(3, ![0, 1, 2, 0]), (1, ![0, 0, 2, 0]), (0, ![0, 0, 2, 0]), (2, ![0, 0, 2, 0])]

/-- The names of the modules of the first level, of the core algorithm, of the submodules, and of
the result of the submodule movements. -/
def nineFirst : Fin 9 → Fin 4 := ![0, 1, 1, 2, 3, 0, 1, 2, 3]

@[inherit_doc nineFirst]
def nineCore : Fin 9 → Fin 2 := ![0, 0, 0, 1, 0, 0, 0, 1, 0]

@[inherit_doc nineFirst]
def nineSub : Fin 9 → Fin 3 := ![0, 0, 1, 2, 0, 0, 1, 2, 0]

@[inherit_doc nineFirst]
def nineMoved : Fin 9 → Fin 2 := ![0, 0, 1, 1, 0, 0, 1, 1, 0]

theorem nine_coreAlgorithm :
    CoreAlgorithm (natFlow 18 nineDegree nineWeight) (Setoid.ker nineCore) := by
  have first : Level (natFlow 18 nineDegree nineWeight) (Setoid.ker id) (Setoid.ker nineFirst) :=
    level_natFlow (by norm_num) Function.surjective_id (d' := nineDegree) (f' := nineWeight)
      (by decide +kernel) (by decide +kernel) nineFirstTurns (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have second : Level (natFlow 18 nineDegree nineWeight) (Setoid.ker nineFirst)
      (Setoid.ker nineCore) :=
    level_natFlow (by norm_num) (by decide +kernel) (d' := ![4, 7, 3, 4])
      (f' := ![![2, 1, 0, 1], ![1, 4, 1, 1], ![0, 1, 2, 0], ![1, 1, 0, 2]]) (by decide +kernel)
      (by decide +kernel) nineSecondTurns (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  exact ⟨(Relation.ReflTransGen.single first).tail second,
    level_self_natFlow (by norm_num) (by decide +kernel) (d' := ![15, 3])
      (f' := ![![14, 1], ![1, 2]]) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-! ### The core algorithm on a module -/

section Restriction

variable {V κ κ' ι : Type*} [Fintype V] [Fintype κ] [DecidableEq κ] [DecidableEq κ'] {P : V → Prop}
  [Fintype {α // P α}] {m : V → κ'} {j : κ'} (hP : ∀ α, P α ↔ m α = j)
include hP

omit [Fintype κ] in
theorem sum_restrict (F : V → ℕ) (g : V → κ) (B : κ) :
    ∑ α : {α // P α} with g α.1 = B, F α.1 = ∑ α with m α = j ∧ g α = B, F α := by
  rw [sum_filter, ← filter_filter, sum_filter (s := univ.filter fun α => m α = j)]
  exact (Finset.sum_subtype _ (fun α => by simp [hP]) fun α => if g α = B then F α else 0).symm

variable {W : ℝ} (hW : 0 < W) {d : V → ℕ} {f : V → V → ℕ} {g : V → κ}
  (hg : ∀ A, ∃ α, m α = j ∧ g α = A) {d' : κ → ℕ} {f' : κ → κ → ℕ}
  (hd : ∀ A, ∑ α with m α = j ∧ g α = A, d α = d' A)
  (hf : ∀ A B, ∑ α with m α = j ∧ g α = A, ∑ β with m β = j ∧ g β = B, f α β = f' A B)
include hW hg hd hf

/-- `level_natFlow` for the nodes of the module `j`. -/
theorem level_restrict (l : List (κ × (κ → κ)))
    (order : (l.map Prod.fst).Nodup ∧ ∀ α, α ∈ l.map Prod.fst) (turns : TurnsNat d' f' id l)
    (hmin : IsLocalMinNat d' f' (final id l)) {h : V → ι}
    (hh : ∀ α β, m α = j → m β = j → (final id l (g α) = final id l (g β) ↔ h α = h β)) :
    Level (natFlow W (fun α : {α // P α} => d α) fun α β => f α β)
      (Setoid.ker fun α : {α // P α} => g α) (Setoid.ker fun α : {α // P α} => h α) := by
  refine level_natFlow hW (fun A => ?_) (fun A => ?_) (fun A B => ?_) l order turns hmin
    fun α β => hh α β ((hP _).1 α.2) ((hP _).1 β.2)
  · obtain ⟨α, hα, hA⟩ := hg A
    exact ⟨⟨α, (hP α).2 hα⟩, hA⟩
  · rw [sum_restrict hP d g, hd]
  · rw [sum_congr rfl fun α _ => sum_restrict hP (f α.1) g B,
      sum_restrict hP (fun α => ∑ β with m β = j ∧ g β = B, f α β) g, hf]

/-- `level_self_natFlow` for the nodes of the module `j`. -/
theorem level_self_restrict (hmin : IsLocalMinNat d' f' id) :
    Level (natFlow W (fun α : {α // P α} => d α) fun α β => f α β)
      (Setoid.ker fun α : {α // P α} => g α) (Setoid.ker fun α : {α // P α} => g α) := by
  refine level_self_natFlow hW (fun A => ?_) (fun A => ?_) (fun A B => ?_) hmin
  · obtain ⟨α, hα, hA⟩ := hg A
    exact ⟨⟨α, (hP α).2 hα⟩, hA⟩
  · rw [sum_restrict hP d g, hd]
  · rw [sum_congr rfl fun α _ => sum_restrict hP (f α.1) g B,
      sum_restrict hP (fun α => ∑ β with m β = j ∧ g β = B, f α β) g, hf]

end Restriction

/-- The total weight of the links from each node to the nodes of its module. -/
def nineInner : Fin 9 → ℕ := ![3, 3, 2, 1, 3, 1, 1, 1, 1]

/-- The nodes of the first module, renamed. -/
def nineLeft : Fin 9 → Fin 7 := ![0, 1, 2, 0, 3, 4, 5, 0, 6]

/-- The nodes of the second module, renamed. -/
def nineRight : Fin 9 → Fin 2 := ![0, 0, 0, 0, 0, 0, 0, 1, 0]

/-- The turns on the first module: the modules `{0, 1, 4, 5, 8}` and `{2, 6}`. -/
def nineLeftTurns : List (Fin 7 × (Fin 7 → Fin 7)) :=
  [(5, ![0, 1, 2, 3, 4, 2, 6]), (1, ![0, 0, 2, 3, 4, 2, 6]), (3, ![0, 0, 2, 0, 4, 2, 6]),
    (0, ![0, 0, 2, 0, 4, 2, 6]), (4, ![0, 0, 2, 0, 0, 2, 6]), (2, ![0, 0, 2, 0, 0, 2, 6]),
    (6, ![0, 0, 2, 0, 0, 2, 0])]

section Modules

variable {P : Fin 9 → Prop} [Fintype {α // P α}]

omit [Fintype {α // P α}] in
theorem ker_restrict_eq_bot {κ : Type*} {j : Fin 2} (hP : ∀ α, P α ↔ nineCore α = j) {h : Fin 9 → κ}
    (hinj : ∀ α β, nineCore α = j → nineCore β = j → h α = h β → α = β) :
    Setoid.ker (fun α : {α // P α} => h α) = ⊥ := by
  ext α β
  rw [Setoid.ker_def, Setoid.bot_def]
  exact ⟨fun hαβ => Subtype.ext (hinj _ _ ((hP _).1 α.2) ((hP _).1 β.2) hαβ),
    fun hαβ => by rw [hαβ]⟩

theorem nine_left (hP : ∀ α, P α ↔ nineCore α = 0) :
    CoreAlgorithm (natFlow 14 (fun α : {α // P α} => nineInner α) fun α β => nineWeight α β)
      (Setoid.ker fun α : {α // P α} => nineSub α) := by
  have first := level_restrict hP (W := 14) (by norm_num) (d := nineInner) (f := nineWeight)
    (g := nineLeft) (by decide +kernel) (d' := ![3, 3, 2, 3, 1, 1, 1])
    (f' := ![![0, 1, 0, 1, 1, 0, 0], ![1, 0, 1, 1, 0, 0, 0], ![0, 1, 0, 0, 0, 1, 0],
      ![1, 1, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0]])
    (by decide +kernel) (by decide +kernel) nineLeftTurns (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (h := fun α => (![0, 0, 1, 2, 0, 0, 1, 2, 0] : Fin 9 → Fin 2) α)
    (by decide +kernel)
  have last := level_self_restrict hP (W := 14) (by norm_num) (d := nineInner) (f := nineWeight)
    (g := fun α => (![0, 0, 1, 2, 0, 0, 1, 2, 0] : Fin 9 → Fin 2) α) (by decide +kernel)
    (d' := ![11, 3]) (f' := ![![10, 1], ![1, 2]]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have names : (Setoid.ker fun α : {α // P α} => nineSub α) =
      Setoid.ker fun α : {α // P α} => (![0, 0, 1, 2, 0, 0, 1, 2, 0] : Fin 9 → Fin 2) α :=
    ker_eq_ker fun α β => (by decide +kernel : ∀ α β, nineCore α = 0 → nineCore β = 0 →
      (nineSub α = nineSub β ↔ (![0, 0, 1, 2, 0, 0, 1, 2, 0] : Fin 9 → Fin 2) α =
        (![0, 0, 1, 2, 0, 0, 1, 2, 0] : Fin 9 → Fin 2) β)) α β ((hP _).1 α.2) ((hP _).1 β.2)
  rw [ker_restrict_eq_bot hP (by decide +kernel)] at first
  rw [names]
  exact ⟨.single first, last⟩

theorem nine_right (hP : ∀ α, P α ↔ nineCore α = 1) :
    CoreAlgorithm (natFlow 2 (fun α : {α // P α} => nineInner α) fun α β => nineWeight α β)
      (Setoid.ker fun α : {α // P α} => nineSub α) := by
  have first := level_restrict hP (W := 2) (by norm_num) (d := nineInner) (f := nineWeight)
    (g := nineRight) (by decide +kernel) (d' := ![1, 1]) (f' := ![![0, 1], ![1, 0]])
    (by decide +kernel) (by decide +kernel) [(1, ![0, 0]), (0, ![0, 0])] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (h := fun _ => (0 : Fin 1)) (by decide +kernel)
  have last := level_self_restrict hP (W := 2) (by norm_num) (d := nineInner) (f := nineWeight)
    (g := fun _ => (0 : Fin 1)) (by decide +kernel) (d' := ![2]) (f' := ![![2]]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have names : (Setoid.ker fun α : {α // P α} => nineSub α) =
      Setoid.ker fun _ : {α // P α} => (0 : Fin 1) :=
    ker_eq_ker fun α β => (by decide +kernel : ∀ α β, nineCore α = 1 → nineCore β = 1 →
      (nineSub α = nineSub β ↔ (0 : Fin 1) = 0)) α β ((hP _).1 α.2) ((hP _).1 β.2)
  rw [ker_restrict_eq_bot hP (by decide +kernel)] at first
  rw [names]
  exact ⟨.single first, last⟩

/-- A module as a network on its own, with the links between its nodes. -/
theorem nine_module {j : Fin 2} (hP : ∀ α, P α ↔ nineCore α = j) {W : ℕ}
    (hW : ∑ α with nineCore α = j, nineInner α = W) :
    let u : {α // P α} → {α // P α} → ℝ := fun α β => nineWeight α β
    Flow.ofWalk (linkWalk u) (fun α => ∑ β, relativeWeight u α β) u =
      natFlow W (fun α : {α // P α} => nineInner α) fun α β => nineWeight α β := by
  intro u
  have all (F : Fin 9 → ℕ) : ∑ α : {α // P α}, F α = ∑ α with nineCore α = j, F α :=
    (Finset.sum_subtype _ (fun α => by simp [hP]) F).symm
  have inner (α : {α // P α}) : ∑ β : {α // P α}, nineWeight α β = nineInner α := by
    rw [all fun β => nineWeight α β]
    exact (by decide +kernel : ∀ j α, nineCore α = j →
      ∑ β with nineCore β = j, nineWeight α β = nineInner α) j α ((hP _).1 α.2)
  have total : ∑ γ, ∑ δ, u γ δ = W := by
    simp only [u, ← Nat.cast_sum, inner]
    rw [all nineInner, hW]
  have visit : (fun α => ∑ β, relativeWeight u α β) =
      fun α : {α // P α} => (nineInner α : ℝ) / W := by
    funext α
    simp only [relativeWeight, total, ← sum_div]
    rw [← Nat.cast_sum, inner]
  rw [visit]
  exact ofWalk_natFlow inner W

end Modules

theorem nine_isSubmodules :
    IsSubmodules (fun α β => (nineWeight α β : ℝ)) (Setoid.ker nineCore) (Setoid.ker nineSub) := by
  classical
  refine ⟨fun α β =>
    (by decide +kernel : ∀ α β, nineSub α = nineSub β → nineCore α = nineCore β) α β, fun A => ?_⟩
  obtain ⟨γ, rfl⟩ := Quotient.exists_rep A
  have hP (α : Fin 9) : (⟦α⟧ : Quotient (Setoid.ker nineCore)) = ⟦γ⟧ ↔ nineCore α = nineCore γ :=
    Quotient.eq
  generalize nineCore γ = j at hP
  intro u
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl
  · rw [nine_module hP (W := 14) (by decide +kernel)]
    exact_mod_cast nine_left hP
  · rw [nine_module hP (W := 2) (by decide +kernel)]
    exact_mod_cast nine_right hP

/-! ### The submodule movements -/

theorem nine_movements : Movements (natFlow 18 nineDegree nineWeight) (Setoid.ker nineSub)
    (Setoid.ker nineCore) (Setoid.ker nineMoved) :=
  movements_natFlow (by norm_num) (by decide +kernel) (d' := ![11, 4, 3])
    (f' := ![![10, 1, 0], ![1, 2, 1], ![0, 1, 2]]) (by decide +kernel) (by decide +kernel)
    (c := ![0, 0, 2]) [(1, ![0, 2, 2]), (0, ![0, 2, 2]), (2, ![0, 2, 2])] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (level_self_natFlow (by norm_num) (by decide +kernel) (d' := ![11, 7])
      (f' := ![![10, 1], ![1, 6]]) (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- **Section 5** (`sec5:improve`): the submodule movements can improve on the core algorithm. On
some undirected network, the submodules `S` that the algorithm finds in the modules of a result `M`
of the core algorithm can be moved so that the map equation decreases. -/
theorem exists_submodule_movements_lt : ∃ (w : Fin 9 → Fin 9 → ℝ) (p : Fin 9 → ℝ),
    (∀ α β, 0 ≤ w α β) ∧ (∀ α β, w α β = w β α) ∧ IsSteadyState (linkWalk w) p ∧
    ∃ M S M', CoreAlgorithm (Flow.ofWalk (linkWalk w) p w) M ∧ IsSubmodules w M S ∧
      Movements (Flow.ofWalk (linkWalk w) p w) S M M' ∧
      (Flow.ofWalk (linkWalk w) p w).lengthOf M' < (Flow.ofWalk (linkWalk w) p w).lengthOf M := by
  refine ⟨fun α β => nineWeight α β, fun α => nineDegree α / (18 : ℕ), fun α β => Nat.cast_nonneg _,
    fun α β => congrArg _ (nineWeight_comm α β), isSteadyState_natWeights sum_nineWeight
      nineWeight_comm (by decide +kernel) (by norm_num), Setoid.ker nineCore, Setoid.ker nineSub,
    Setoid.ker nineMoved, ?_⟩
  rw [ofWalk_natFlow sum_nineWeight]
  refine ⟨nine_coreAlgorithm, nine_isSubmodules, nine_movements, ?_⟩
  rw [ker_eq_ker (c := nineCore) (g := (![0, 0, 0, 3, 0, 0, 0, 3, 0] : Fin 9 → Fin 9))
      (by decide +kernel),
    ker_eq_ker (c := nineMoved) (g := (![0, 0, 2, 2, 0, 0, 2, 2, 0] : Fin 9 → Fin 9))
      (by decide +kernel),
    ← Flow.length_eq_lengthOf, ← Flow.length_eq_lengthOf, length_lt_iff _ _ (by norm_num)]
  decide +kernel

end Rosvall2009
