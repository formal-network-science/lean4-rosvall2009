module

public import NetSciCommunityDetection.LocalMoving
public import Rosvall2009.Search.Length

/-! # The turns of the nodes

The turns of the nodes stop, because each move decreases the map equation and a network has finitely
many partitions (`localMoving_stops`). Hence `LocalMoving` has a result from every partition
(`exists_localMoving`), which is the partition itself or has a smaller map equation
(`localMoving_cases`). -/

public section

namespace Rosvall2009

open NetSciCommunityDetection (IsLocalMoving)

variable {V : Type*} [Fintype V] {F : Flow V}

/-- Every node has a turn. -/
theorem exists_turn (F : Flow V) (c : V → V) (α : V) : ∃ c', Turn F c α c' := by
  classical
  by_cases h : ∀ β, F.Linked α β → F.length c ≤ F.length (moveTo c α β)
  · exact ⟨c, .stay h⟩
  · push Not at h
    obtain ⟨β₀, h₀, hlt⟩ := h
    obtain ⟨β, hβ, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun β => F.Linked α β)
      (fun β => F.length (moveTo c α β)) ⟨β₀, by simpa using h₀⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ hmin
    exact ⟨_, .move β hβ ((hmin β₀ h₀).trans_lt hlt) hmin⟩

/-- The nodes take turns in a local moving phase (`NetSciCommunityDetection`): the turn of a node
keeps the partition when none of its moves decreases the map equation, and decreases the map
equation otherwise. -/
theorem isLocalMoving (F : Flow V) : IsLocalMoving (fun α c c' => Turn F c α c')
    (fun α c => ∀ β, F.Linked α β → F.length c ≤ F.length (moveTo c α β))
    (fun c => OrderDual.toDual (F.length c)) where
  exists_step α c := exists_turn F c α
  eq_of_opt := by
    rintro α c _ (⟨β, linked, decrease, -⟩ | _) h
    exacts [absurd (h β linked) (not_le.2 decrease), rfl]
  lt_of_not_opt := by
    rintro α c _ (⟨β, -, decrease, -⟩ | h) hc
    exacts [decrease, absurd h hc]

theorem turns_iff {l : List V} {c c' : V → V} :
    Turns F l c c' ↔ NetSciCommunityDetection.Turns (fun α c c' => Turn F c α c') l c c' := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | cons head _ ih => exact ⟨_, head, ih⟩
  · intro h
    induction l generalizing c with
    | nil => obtain rfl := h; exact .nil _
    | cons α l ih => exact .cons h.choose_spec.1 (ih h.choose_spec.2)

/-- Where no move decreases the map equation, the turns change nothing. -/
theorem Turns.eq_of_isLocalMin {l : List V} {c c' : V → V} (h : Turns F l c c')
    (hc : IsLocalMin F c) : c' = c :=
  (isLocalMoving F).eq_of_forall_opt hc (turns_iff.1 h)

/-- **Section 5** (`sec5:core`): the turns of the nodes stop. For all orders there is a number of rounds
after which no move decreases the map equation, whichever of several equal decreases is chosen. -/
theorem localMoving_stops (F : Flow V) {orders : ℕ → List V} (h : ∀ t, IsOrder (orders t))
    (c₀ : V → V) :
    ∃ T, ∀ t ≥ T, ∀ c, Turns F ((List.range t).flatMap orders) c₀ c → IsLocalMin F c := by
  classical
  exact ⟨Fintype.card (V → V), fun t ht c hc =>
    (isLocalMoving F).opt_of_card_le (fun t => (h t).2) ht (turns_iff.1 hc)⟩

/-- The turns of the nodes have a result from every partition. -/
theorem exists_localMoving (F : Flow V) (c : V → V) : ∃ c', LocalMoving F c c' := by
  classical
  have order : IsOrder (Finset.univ : Finset V).toList :=
    ⟨Finset.nodup_toList _, fun α => Finset.mem_toList.2 (Finset.mem_univ α)⟩
  obtain ⟨T, hT⟩ := localMoving_stops F (orders := fun _ => Finset.univ.toList) (fun _ => order) c
  obtain ⟨c', hc'⟩ :=
    (isLocalMoving F).exists_turns ((List.range T).flatMap fun _ => Finset.univ.toList) c
  rw [← turns_iff] at hc'
  refine ⟨c', (List.range T).map fun _ => Finset.univ.toList, fun σ hσ => ?_, ?_, hT T le_rfl c' hc'⟩
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hσ
    exact order
  · rwa [← List.flatMap_def]

/-- The result is the partition itself, or it decreases the map equation. -/
theorem localMoving_cases {c c' : V → V} (h : LocalMoving F c c') :
    c' = c ∨ F.length c' < F.length c := by
  obtain ⟨orders, -, h, -⟩ := h
  exact ((isLocalMoving F).eq_or_lt (turns_iff.1 h)).imp_left And.left

theorem LocalMoving.eq_of_isLocalMin {c c' : V → V} (h : LocalMoving F c c')
    (hc : IsLocalMin F c) : c' = c := by
  obtain ⟨orders, -, h, -⟩ := h
  exact Turns.eq_of_isLocalMin h hc

theorem LocalMoving.self {c : V → V} (hc : IsLocalMin F c) : LocalMoving F c c :=
  ⟨[], by simp, .nil c, hc⟩

end Rosvall2009
