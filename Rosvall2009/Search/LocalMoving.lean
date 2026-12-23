module

public import Mathlib.Data.Fintype.Pigeonhole
public import Rosvall2009.Search.Length

/-! # The turns of the nodes

The turns of the nodes stop, because each move decreases the map equation and a network has finitely
many partitions (`localMoving_stops`). Hence `LocalMoving` has a result from every partition
(`exists_localMoving`), which is the partition itself or has a smaller map equation
(`localMoving_cases`). -/

public section

namespace Rosvall2009

variable {V : Type*} [Fintype V] {F : Flow V}

theorem Turn.cases {c c' : V → V} {α : V} (h : Turn F c α c') :
    c' = c ∨ F.length c' < F.length c := by
  cases h with
  | move β _ decrease _ => exact .inr decrease
  | stay _ => exact .inl rfl

/-- The turns of a list of nodes change nothing, in which case no node of the list has a move that
decreases the map equation, or they decrease the map equation. -/
theorem Turns.cases {l : List V} {c c' : V → V} (h : Turns F l c c') :
    (c' = c ∧ ∀ α ∈ l, ∀ β, F.Linked α β → F.length c ≤ F.length (moveTo c α β)) ∨
      F.length c' < F.length c := by
  induction h with
  | nil c => exact .inl ⟨rfl, by simp⟩
  | @cons α l c c' c'' head tail ih =>
    cases head with
    | move β _ decrease _ =>
      rcases ih with ⟨rfl, -⟩ | ih
      · exact .inr decrease
      · exact .inr (ih.trans decrease)
    | stay none =>
      rcases ih with ⟨rfl, ih⟩ | ih
      · exact .inl ⟨rfl, List.forall_mem_cons.2 ⟨none, ih⟩⟩
      · exact .inr ih

theorem Turns.append {l l' : List V} {c c' : V → V} (h : Turns F (l ++ l') c c') :
    ∃ d, Turns F l c d ∧ Turns F l' d c' := by
  induction l generalizing c with
  | nil => exact ⟨c, .nil c, h⟩
  | cons α l ih =>
    cases h with
    | cons head tail =>
      obtain ⟨d, h₁, h₂⟩ := ih tail
      exact ⟨d, .cons head h₁, h₂⟩

/-- Where no move decreases the map equation, the turns change nothing. -/
theorem Turns.eq_of_isLocalMin {l : List V} {c c' : V → V} (h : Turns F l c c')
    (hc : IsLocalMin F c) : c' = c := by
  induction h with
  | nil => rfl
  | cons head tail ih =>
    cases head with
    | move β linked decrease _ => exact absurd (hc _ β linked) (not_le.2 decrease)
    | stay _ => exact ih hc

/-- **Section 5** (`sec5:core`): the turns of the nodes stop. For all orders there is a number of rounds
after which no move decreases the map equation, whichever of several equal decreases is chosen. -/
theorem localMoving_stops (F : Flow V) {orders : ℕ → List V} (h : ∀ t, IsOrder (orders t))
    (c₀ : V → V) :
    ∃ T, ∀ t ≥ T, ∀ c, Turns F ((List.range t).flatMap orders) c₀ c → IsLocalMin F c := by
  classical
  -- each round before the end finds a partition with a smaller map equation
  have key (t : ℕ) : ∀ c, Turns F ((List.range t).flatMap orders) c₀ c → IsLocalMin F c ∨
      ∃ s : Finset (V → V), s.card = t ∧ ∀ d ∈ s, F.length c < F.length d := by
    induction t with
    | zero => exact fun c _ => .inr ⟨∅, rfl, by simp⟩
    | succ t ih =>
      intro c hc
      rw [List.range_succ, List.flatMap_append] at hc
      obtain ⟨d, h₁, h₂⟩ := hc.append
      rw [List.flatMap_singleton] at h₂
      rcases ih d h₁ with hd | ⟨s, hs, hd⟩
      · exact .inl (h₂.eq_of_isLocalMin hd ▸ hd)
      · rcases h₂.cases with ⟨rfl, hc⟩ | hc
        · exact .inl fun α β => hc α ((h t).2 α) β
        · refine .inr ⟨insert d s, ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem fun hds => lt_irrefl _ (hd d hds), hs]
          · simp only [Finset.mem_insert, forall_eq_or_imp]
            exact ⟨hc, fun e he => hc.trans (hd e he)⟩
  refine ⟨Fintype.card (V → V), fun t ht c hc => (key t c hc).resolve_right ?_⟩
  rintro ⟨s, hs, hd⟩
  have : (insert c s).card ≤ Fintype.card (V → V) := Finset.card_le_univ _
  rw [Finset.card_insert_of_notMem fun hcs => lt_irrefl _ (hd c hcs), hs] at this
  omega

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

theorem exists_turns (F : Flow V) (l : List V) (c : V → V) : ∃ c', Turns F l c c' := by
  induction l generalizing c with
  | nil => exact ⟨c, .nil c⟩
  | cons α l ih =>
    obtain ⟨d, hd⟩ := exists_turn F c α
    obtain ⟨c', hc'⟩ := ih d
    exact ⟨c', .cons hd hc'⟩

/-- The turns of the nodes have a result from every partition. -/
theorem exists_localMoving (F : Flow V) (c : V → V) : ∃ c', LocalMoving F c c' := by
  classical
  have order : IsOrder (Finset.univ : Finset V).toList :=
    ⟨Finset.nodup_toList _, fun α => Finset.mem_toList.2 (Finset.mem_univ α)⟩
  obtain ⟨T, hT⟩ := localMoving_stops F (orders := fun _ => Finset.univ.toList) (fun _ => order) c
  obtain ⟨c', hc'⟩ := exists_turns F ((List.range T).flatMap fun _ => Finset.univ.toList) c
  refine ⟨c', (List.range T).map fun _ => Finset.univ.toList, fun σ hσ => ?_, ?_, hT T le_rfl c' hc'⟩
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hσ
    exact order
  · rwa [← List.flatMap_def]

/-- The result is the partition itself, or it decreases the map equation. -/
theorem localMoving_cases {c c' : V → V} (h : LocalMoving F c c') :
    c' = c ∨ F.length c' < F.length c := by
  obtain ⟨orders, -, h, -⟩ := h
  exact h.cases.imp_left And.left

theorem LocalMoving.eq_of_isLocalMin {c c' : V → V} (h : LocalMoving F c c')
    (hc : IsLocalMin F c) : c' = c := by
  obtain ⟨orders, -, h, -⟩ := h
  exact Turns.eq_of_isLocalMin h hc

theorem LocalMoving.self {c : V → V} (hc : IsLocalMin F c) : LocalMoving F c c :=
  ⟨[], by simp, .nil c, hc⟩

end Rosvall2009
