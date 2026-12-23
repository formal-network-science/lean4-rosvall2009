module

public import Rosvall2009.Search.Levels

/-! # Networks whose nodes are renamed

The nodes of a rebuilt network are the modules of a partition. When a function `g` with values in a
type `κ` gives the modules, the rebuilt network is `F.push g`, whose nodes are the elements of `κ`
(`level_of_push`). This presents the levels of the algorithm on networks with a given list of
nodes. -/

public section

namespace Rosvall2009

open Finset

variable {V V' ι κ : Type*} [Fintype V] [Fintype V'] [Fintype ι] [Fintype κ]

/-- The network with its nodes renamed. -/
@[expose] def Flow.comap (F : Flow V') (e : V ≃ V') : Flow V where
  visit α := F.visit (e α)
  step α β := F.step (e α) (e β)
  Linked α β := F.Linked (e α) (e β)

theorem Flow.length_comap (F : Flow V') (e : V ≃ V') (c : V' → ι) :
    (F.comap e).length (c ∘ e) = F.length c := by
  classical
  have sum_eq (D : V' → Prop) [DecidablePred D] (h : V' → ℝ) :
      ∑ α with D (e α), h (e α) = ∑ α' with D α', h α' := by
    simp only [sum_filter]
    exact Equiv.sum_comp e fun α' => if D α' then h α' else 0
  have hexit : exitRate (F.comap e).step (c ∘ e) = exitRate F.step c := by
    funext i
    rw [exitRate, exitRate, ← sum_eq fun α' => c α' = i]
    exact sum_congr rfl fun α _ => sum_eq (fun β' => c β' ≠ i) (F.step (e α))
  rw [Flow.length_eq, Flow.length_eq, hexit]
  simp only [mapEquation, moduleEntropy, moduleVisit]
  have h₁ (i : ι) : ∑ α with (c ∘ e) α = i, (F.comap e).visit α = ∑ α' with c α' = i, F.visit α' :=
    sum_eq (fun α' => c α' = i) F.visit
  simp only [h₁]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  congr 2
  exact sum_eq (fun α' => c α' = i) fun α' =>
    F.visit α' / (exitRate F.step c i + ∑ β with c β = i, F.visit β) *
      Real.logb 2 (F.visit α' / (exitRate F.step c i + ∑ β with c β = i, F.visit β))

omit [Fintype V] [Fintype V'] in
theorem moveTo_comap (e : V ≃ V') (c : V' → V') (α β : V') :
    e.symm ∘ moveTo c α β ∘ e = moveTo (e.symm ∘ c ∘ e) (e.symm α) (e.symm β) := by
  classical
  funext γ
  by_cases h : e γ = α
  · have h' : γ = e.symm α := by rw [← h, e.symm_apply_apply]
    simp [moveTo, h']
  · have h' : γ ≠ e.symm α := fun h' => h (by rw [h', e.apply_symm_apply])
    simp [moveTo, h, h']

section

variable {F : Flow V'} (e : V ≃ V')

theorem Flow.length_comap_symm (F : Flow V') (c : V' → V') :
    (F.comap e).length (e.symm ∘ c ∘ e) = F.length c := by
  rw [Flow.length_comp _ _ e.symm.injective, Flow.length_comap]

theorem Turn.comap {c c' : V' → V'} {α : V'} (h : Turn F c α c') :
    Turn (F.comap e) (e.symm ∘ c ∘ e) (e.symm α) (e.symm ∘ c' ∘ e) := by
  have len (β : V) : (F.comap e).length (moveTo (e.symm ∘ c ∘ e) (e.symm α) β) =
      F.length (moveTo c α (e β)) := by
    rw [← F.length_comap_symm e, moveTo_comap, e.symm_apply_apply]
  have linked (β : V) : (F.comap e).Linked (e.symm α) β ↔ F.Linked α (e β) := by
    simp [Flow.comap]
  cases h with
  | move β h₁ h₂ h₃ =>
    rw [moveTo_comap]
    refine .move _ ((linked _).2 (by simpa using h₁)) ?_ fun γ hγ => ?_
    · rw [len, F.length_comap_symm e, e.apply_symm_apply]; exact h₂
    · rw [len, len, e.apply_symm_apply]; exact h₃ _ ((linked γ).1 hγ)
  | stay h₁ =>
    refine .stay fun γ hγ => ?_
    rw [len, F.length_comap_symm e]
    exact h₁ _ ((linked γ).1 hγ)

theorem LocalMoving.comap {c c' : V' → V'} (h : LocalMoving F c c') :
    LocalMoving (F.comap e) (e.symm ∘ c ∘ e) (e.symm ∘ c' ∘ e) := by
  obtain ⟨orders, h₁, h₂, h₃⟩ := h
  refine ⟨orders.map (List.map e.symm), fun σ hσ => ?_, ?_, fun α β hαβ => ?_⟩
  · obtain ⟨σ', hσ', rfl⟩ := List.mem_map.1 hσ
    exact ⟨(h₁ σ' hσ').1.map e.symm.injective, fun α =>
      List.mem_map.2 ⟨e α, (h₁ σ' hσ').2 _, e.symm_apply_apply α⟩⟩
  · rw [← List.map_flatten]
    generalize orders.flatten = l at h₂
    clear h₃
    induction h₂ with
    | nil c => exact .nil _
    | cons head tail ih => exact .cons (head.comap e) ih
  · have := h₃ (e α) (e β) hαβ
    rwa [← F.length_comap_symm e, ← F.length_comap_symm e, moveTo_comap, e.symm_apply_apply,
      e.symm_apply_apply] at this

end

/-- The network rebuilt with the modules that `g` gives. -/
@[expose] noncomputable def Flow.push [DecidableEq κ] (F : Flow V) (g : V → κ) : Flow κ where
  visit A := ∑ α with g α = A, F.visit α
  step A B := ∑ α with g α = A, ∑ β with g β = B, F.step α β
  Linked A B := ∃ α β, g α = A ∧ g β = B ∧ F.Linked α β

section

variable [DecidableEq κ] {F : Flow V} {M : Setoid V} {g : V → κ} (e : Quotient M ≃ κ)
  (he : ∀ α, e ⟦α⟧ = g α)
include he

omit [Fintype κ] in
theorem rebuild_eq_comap : F.rebuild M = (F.push g).comap e := by
  classical
  have h (α : V) (A : Quotient M) : ⟦α⟧ = A ↔ g α = e A := by rw [← he, e.injective.eq_iff]
  unfold Flow.rebuild Flow.push Flow.comap
  simp only [h]

open scoped Classical in
/-- The turns on the rebuilt network, from those on `F.push g`. -/
theorem localMoving_rebuild {c c' : κ → κ} (h : LocalMoving (F.push g) c c') :
    LocalMoving (F.rebuild M) (e.symm ∘ c ∘ e) (e.symm ∘ c' ∘ e) := by
  rw [rebuild_eq_comap e he]
  exact h.comap _

omit [Fintype V] [Fintype κ] [DecidableEq κ] in
theorem ker_symm_comp (c : κ → κ) :
    (Setoid.ker fun α => (e.symm ∘ c ∘ e) ⟦α⟧) = Setoid.ker (c ∘ g) := by
  ext α β
  simp only [Setoid.ker_def, Function.comp_apply, e.symm.injective.eq_iff, he]

/-- A level of the algorithm, from the turns on `F.push g`. -/
theorem level_of_push {c : κ → κ} (h : LocalMoving (F.push g) id c) :
    Level F M (Setoid.ker (c ∘ g)) := by
  classical
  refine ⟨_, ?_, (ker_symm_comp e he c).symm⟩
  have := localMoving_rebuild e he h
  rwa [Function.id_comp, Equiv.symm_comp_self] at this

/-- The movements of the submodules that `g` gives, from the turns on `F.push g`. -/
theorem movements_of_push {c c' : κ → κ} {M' : Setoid V} (h : LocalMoving (F.push g) c c')
    (h' : Rebuilding F (Setoid.ker (c' ∘ g)) M') :
    Movements F M (Setoid.ker (c ∘ g)) M' := by
  classical
  refine ⟨fun α β hαβ => ?_, _, _, ker_symm_comp e he c, localMoving_rebuild e he h,
    (ker_symm_comp e he c').symm ▸ h'⟩
  rw [Setoid.ker_def, Function.comp_apply, Function.comp_apply, ← he, ← he,
    Quotient.sound (s := M) hαβ]

end

/-- The modules of a partition that `g` gives. -/
@[expose] noncomputable def kerEquiv {g : V → κ} (hg : Function.Surjective g) :
    Quotient (Setoid.ker g) ≃ κ :=
  Setoid.quotientKerEquivOfSurjective g hg

omit [Fintype V] [Fintype κ] in
theorem kerEquiv_mk {g : V → κ} (hg : Function.Surjective g) (α : V) :
    kerEquiv hg ⟦α⟧ = g α := rfl

end Rosvall2009
