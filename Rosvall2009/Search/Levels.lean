module

public import Mathlib.Data.Fintype.EquivFin
public import Rosvall2009.Search.LocalMoving

/-! # The core algorithm and its extensions

The levels of the hierarchical rebuilding only merge modules and decrease the map equation
(`level_cases`), so that they stop (`levels_stop`), and the core algorithm has a result
(`exists_coreAlgorithm`). The submodule movements and the single-node movements decrease the map
equation or change nothing (`movements_cases`), so that their repetition stops too
(`movements_stop`). -/

public section

namespace Rosvall2009

variable {V : Type*} [Fintype V] {F : Flow V}

open scoped Classical in
/-- The map equation of a partition of the modules of `M`, on the rebuilt network and on the
original one. -/
theorem lengthOf_ker_sub (visit : ∀ α, 0 ≤ F.visit α) (step : ∀ α β, 0 ≤ F.step α β) (M : Setoid V)
    (c c' : Quotient M → Quotient M) :
    F.lengthOf (Setoid.ker fun α => c' ⟦α⟧) - F.lengthOf (Setoid.ker fun α => c ⟦α⟧) =
      (F.rebuild M).length c' - (F.rebuild M).length c := by
  rw [length_rebuild_sub visit step, ← F.length_eq_lengthOf, ← F.length_eq_lengthOf]

omit [Fintype V] in
theorem ker_mk (M : Setoid V) : (Setoid.ker fun α => (⟦α⟧ : Quotient M)) = M := by
  ext α β
  exact Quotient.eq

variable (visit : ∀ α, 0 ≤ F.visit α) (step : ∀ α β, 0 ≤ F.step α β)
include visit step

open scoped Classical in
/-- The turns of the submodules of `S` change nothing or decrease the map equation. -/
theorem lengthOf_localMoving {S : Setoid V} {c c' : Quotient S → Quotient S}
    (h : LocalMoving (F.rebuild S) c c') : c' = c ∨
      F.lengthOf (Setoid.ker fun α => c' ⟦α⟧) < F.lengthOf (Setoid.ker fun α => c ⟦α⟧) :=
  (localMoving_cases h).imp_right fun h => by
    have := lengthOf_ker_sub visit step S c c'
    linarith

/-- **Section 5** (`sec5:joint`): modules that merge are never separated again, and a level that
changes the partition decreases the map equation. -/
theorem level_cases {M M' : Setoid V} (h : Level F M M') :
    M ≤ M' ∧ (M' = M ∨ F.lengthOf M' < F.lengthOf M) := by
  classical
  obtain ⟨c, hc, rfl⟩ := h
  refine ⟨fun α β hαβ => congrArg c (Quotient.sound hαβ), ?_⟩
  have e : (Setoid.ker fun α => id (⟦α⟧ : Quotient M)) = M := ker_mk M
  rcases lengthOf_localMoving visit step hc with rfl | h
  · exact .inl e
  · rw [e] at h
    exact .inr h

/-- A level that changes nothing is the last one: every further level changes nothing. -/
theorem Level.eq_of_level_self {M M' : Setoid V} (h : Level F M M) (h' : Level F M M') : M' = M := by
  classical
  obtain ⟨c, hc, e⟩ := h
  obtain ⟨c', hc', rfl⟩ := h'
  have hid : (Setoid.ker fun α => id (⟦α⟧ : Quotient M)) = M := ker_mk M
  have : c = id := (lengthOf_localMoving visit step hc).resolve_right fun h => by
    rw [← e, hid] at h
    exact lt_irrefl _ h
  subst this
  obtain ⟨_, _, _, hmin⟩ := hc
  rw [hc'.eq_of_isLocalMin hmin]
  exact hid

omit visit step in
open scoped Classical in
/-- A coarser partition has fewer modules. -/
theorem card_quotient_lt {M M' : Setoid V} (h : M ≤ M') (hne : M' ≠ M) :
    Fintype.card (Quotient M') < Fintype.card (Quotient M) := by
  refine Fintype.card_lt_of_surjective_not_injective
    (Quotient.map' id fun α β hαβ => h hαβ : Quotient M → Quotient M') ?_ fun inj => hne ?_
  · rintro ⟨α⟩
    exact ⟨⟦α⟧, rfl⟩
  · refine le_antisymm (fun α β hαβ => ?_) h
    exact Quotient.exact (inj (a₁ := ⟦α⟧) (a₂ := ⟦β⟧) (Quotient.sound hαβ))

/-- **Section 5** (`sec5:levels`): the hierarchical rebuilding stops. On a network of `n` nodes,
nothing changes from the level `n - 1` on, whatever the orders and the choices. -/
theorem levels_stop {H : ℕ → Setoid V} (hH : ∀ k, Level F (H k) (H (k + 1))) {k : ℕ}
    (hk : Fintype.card V ≤ k + 1) : H (k + 1) = H k := by
  classical
  have key (k : ℕ) : H (k + 1) = H k ∨
      Fintype.card (Quotient (H (k + 1))) + (k + 1) ≤ Fintype.card V := by
    induction k with
    | zero =>
      refine or_iff_not_imp_left.2 fun hne => ?_
      have h1 := card_quotient_lt (level_cases visit step (hH 0)).1 hne
      have h2 : Fintype.card (Quotient (H 0)) ≤ Fintype.card V := Fintype.card_quotient_le _
      omega
    | succ k ih =>
      refine or_iff_not_imp_left.2 fun hne => ?_
      have h1 := card_quotient_lt (level_cases visit step (hH (k + 1))).1 hne
      have h2 := ih.resolve_left fun h =>
        hne (Level.eq_of_level_self visit step (h ▸ hH k : Level F (H (k + 1)) (H (k + 1)))
          (hH (k + 1)))
      omega
  refine (key k).resolve_right fun h => ?_
  rcases isEmpty_or_nonempty V with hV | ⟨⟨α⟩⟩
  · have := Fintype.card_eq_zero (α := V)
    omega
  · have : 0 < Fintype.card (Quotient (H (k + 1))) := Fintype.card_pos_iff.2 ⟨⟦α⟧⟩
    omega

omit visit step in
/-- A level has a result from every partition. -/
theorem exists_level (F : Flow V) (M : Setoid V) : ∃ M', Level F M M' := by
  classical
  obtain ⟨c, hc⟩ := exists_localMoving (F.rebuild M) id
  exact ⟨_, c, hc, rfl⟩

/-- The rebuilding has a result from every partition. -/
theorem exists_rebuilding (M : Setoid V) : ∃ M', Rebuilding F M M' := by
  choose next hnext using exists_level F
  have hH (k : ℕ) : Level F (next^[k] M) (next^[k + 1] M) := by
    rw [Function.iterate_succ_apply']; exact hnext _
  have hstop := levels_stop visit step hH (k := Fintype.card V) (Nat.le_succ _)
  refine ⟨next^[Fintype.card V] M, ?_, by simpa only [hstop] using hH (Fintype.card V)⟩
  generalize Fintype.card V = n
  induction n with
  | zero => exact .refl
  | succ n ih => exact ih.tail (hH n)

/-- The core algorithm has a result on every network (`sec5:core`). -/
theorem exists_coreAlgorithm : ∃ M, CoreAlgorithm F M := exists_rebuilding visit step ⊥

theorem rebuilding_cases {M M' : Setoid V} (h : Rebuilding F M M') :
    M' = M ∨ F.lengthOf M' < F.lengthOf M := by
  obtain ⟨h, -⟩ := h
  induction h with
  | refl => exact .inl rfl
  | tail _ hlevel ih =>
    rcases (level_cases visit step hlevel).2 with rfl | h'
    · exact ih
    · rcases ih with rfl | ih
      · exact .inr h'
      · exact .inr (h'.trans ih)

/-- **Section 5** (`sec5:extensions`): the submodule movements and the single-node movements can be
carried out from every partition `M`, for all submodules `S`, and they decrease the map equation or
change nothing. -/
theorem movements_cases {S M : Setoid V} (hS : S ≤ M) : (∃ M', Movements F S M M') ∧
    ∀ M', Movements F S M M' → M' = M ∨ F.lengthOf M' < F.lengthOf M := by
  classical
  refine ⟨?_, ?_⟩
  · -- the submodules are moved back to their modules
    let c : Quotient S → Quotient S := fun A =>
      ⟦Quotient.out (Quotient.map' id (fun _ _ h => hS h) A : Quotient M)⟧
    have hc : (Setoid.ker fun α => c ⟦α⟧) = M := by
      ext α β
      have out (γ : V) : M (Quotient.out (⟦γ⟧ : Quotient M)) γ := Quotient.mk_out γ
      constructor
      · intro h
        have h' : S (Quotient.out (⟦α⟧ : Quotient M)) (Quotient.out (⟦β⟧ : Quotient M)) :=
          Quotient.exact h
        exact M.trans (M.symm (out α)) (M.trans (hS h') (out β))
      · intro h
        change (⟦Quotient.out (⟦α⟧ : Quotient M)⟧ : Quotient S) = ⟦Quotient.out (⟦β⟧ : Quotient M)⟧
        rw [Quotient.sound (s := M) h]
    obtain ⟨c', hc'⟩ := exists_localMoving (F.rebuild S) c
    obtain ⟨M', hM'⟩ := exists_rebuilding visit step (Setoid.ker fun α => c' ⟦α⟧)
    exact ⟨M', hS, c, c', hc, hc', hM'⟩
  · rintro M' ⟨-, c, c', hc, hc', hM'⟩
    have h₁ := lengthOf_localMoving visit step hc'
    have h₂ := rebuilding_cases visit step hM'
    rcases h₁ with rfl | h₁
    · rwa [hc] at h₂
    · rw [hc] at h₁
      rcases h₂ with rfl | h₂
      · exact .inr h₁
      · exact .inr (h₂.trans h₁)

/-- **Section 5** (`sec5:repeat`): the extensions, repeated as long as the clustering is improved,
stop: after some number of repetitions nothing changes, whatever the submodules, the orders and the
choices. -/
theorem movements_stop {H : ℕ → Setoid V} (hH : ∀ k, ∃ S, Movements F S (H k) (H (k + 1))) :
    ∃ T, ∀ t ≥ T, H t = H T := by
  have : Finite (Setoid V) := .of_injective (fun M : Setoid V => M.r) fun _ _ h =>
    Setoid.ext fun α β => iff_of_eq (congrFun₂ h α β)
  obtain ⟨_, ⟨T, rfl⟩, hT⟩ := Set.exists_min_image (Set.range fun k => H k) F.lengthOf
    (Set.toFinite _) ⟨_, 0, rfl⟩
  refine ⟨T, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t _ ih =>
    obtain ⟨S, hS⟩ := hH t
    rcases (movements_cases visit step hS.1).2 _ hS with h | h
    · exact h.trans ih
    · rw [ih] at h
      exact absurd (hT _ ⟨t + 1, rfl⟩) (not_le.2 h)

end Rosvall2009
