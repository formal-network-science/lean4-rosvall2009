module

public import Rosvall2009.MapEquation.Expanded

/-! # The map equation of a rebuilt network

The map equation depends on the partition, not on the names of its modules (`Flow.length_comp`), and
the rebuilt network measures its changes (`length_rebuild_sub`): the search algorithm works on
networks whose nodes are modules. -/

public section

namespace Rosvall2009

open Finset

variable {V ι κ : Type*} [Fintype V] [Fintype ι] [Fintype κ]

/-! ### The names of the modules -/

/-- The map equation for a partition whose modules are renamed. -/
theorem mapEquation_comp [DecidableEq ι] [DecidableEq κ] (p : V → ℝ) (f : V → V → ℝ) (c : V → κ)
    {g : κ → ι} (hg : Function.Injective g) :
    mapEquation p (exitRate f (g ∘ c)) (g ∘ c) = mapEquation p (exitRate f c) c := by
  have mem (i : κ) : (univ.filter fun α => (g ∘ c) α = g i) = univ.filter fun α => c α = i := by
    ext α; simp [hg.eq_iff]
  have empty {i : ι} (hi : i ∉ Set.range g) : (univ.filter fun α => (g ∘ c) α = i) = ∅ :=
    filter_eq_empty_iff.2 fun α _ h => hi ⟨c α, h⟩
  have exit_eq (i : κ) : exitRate f (g ∘ c) (g i) = exitRate f c i := by
    rw [exitRate, mem, exitRate]
    refine sum_congr rfl fun α _ => sum_congr ?_ fun _ _ => rfl
    ext β; simp [hg.eq_iff]
  have exit_zero {i : ι} (hi : i ∉ Set.range g) : exitRate f (g ∘ c) i = 0 := by
    rw [exitRate, empty hi, sum_empty]
  have visit_eq (i : κ) : moduleVisit p (g ∘ c) (g i) = moduleVisit p c i := by
    rw [moduleVisit, mem, moduleVisit]
  have visit_zero {i : ι} (hi : i ∉ Set.range g) : moduleVisit p (g ∘ c) i = 0 := by
    rw [moduleVisit, empty hi, sum_empty]
  have total : ∑ i, exitRate f (g ∘ c) i = ∑ i, exitRate f c i :=
    (Fintype.sum_of_injective g hg _ _ (fun i hi => exit_zero hi) fun i => (exit_eq i).symm).symm
  rw [mapEquation, mapEquation, total]
  congr 1
  · rw [indexEntropy, indexEntropy, total]
    congr 2
    exact (Fintype.sum_of_injective g hg _ _ (fun i hi => by rw [exit_zero hi]; simp)
      fun i => by rw [exit_eq]).symm
  · refine (Fintype.sum_of_injective g hg _ _
      (fun i hi => by rw [exit_zero hi, visit_zero hi]; simp) fun i => ?_).symm
    rw [exit_eq, visit_eq, moduleEntropy, moduleEntropy, mem, exit_eq]

/-- `Flow.length` with any way to decide the equality of modules. -/
theorem Flow.length_eq [DecidableEq ι] (F : Flow V) (c : V → ι) :
    F.length c = mapEquation F.visit (exitRate F.step c) c := by
  unfold Flow.length
  congr!

theorem Flow.length_comp (F : Flow V) (c : V → κ) {g : κ → ι} (hg : Function.Injective g) :
    F.length (g ∘ c) = F.length c := by
  classical
  rw [F.length_eq, F.length_eq, mapEquation_comp _ _ _ hg]

/-- What the search algorithm minimizes is the map equation of the walk. -/
theorem Flow.length_ofWalk [DecidableEq ι] (P : Matrix V V ℝ) (p : V → ℝ) (w : V → V → ℝ)
    (c : V → ι) : (Flow.ofWalk P p w).length c = codelength P p c :=
  Flow.length_eq _ _

/-- The map equation of a partition does not depend on its presentation. -/
theorem Flow.length_eq_lengthOf (F : Flow V) (c : V → ι) :
    F.length c = F.lengthOf (Setoid.ker c) := by
  classical
  have h : c = Quotient.lift c (fun _ _ h => h) ∘ Quotient.mk (Setoid.ker c) := rfl
  have inj : Function.Injective (Quotient.lift c (fun _ _ h => h) : Quotient (Setoid.ker c) → ι) := by
    rintro ⟨a⟩ ⟨b⟩ h
    exact Quotient.sound h
  rw [Flow.lengthOf, ← F.length_comp _ inj, ← h]

/-! ### The rebuilt network -/

section Rebuild

open scoped Classical in
/-- A sum over the nodes, taken module by module. -/
theorem sum_quotient (M : Setoid V) (D : Quotient M → Prop) [DecidablePred D] (h : V → ℝ) :
    ∑ A with D A, ∑ α with (⟦α⟧ : Quotient M) = A, h α = ∑ α with D ⟦α⟧, h α := by
  simp only [sum_filter]
  rw [sum_congr rfl fun A _ => show (if D A then ∑ α, if (⟦α⟧ : Quotient M) = A then h α else 0
    else 0) = ∑ α, if (⟦α⟧ : Quotient M) = A then if D A then h α else 0 else 0 by
      split_ifs <;> simp, sum_comm]
  exact sum_congr rfl fun α _ => by rw [sum_ite_eq]; simp

variable [DecidableEq ι] (F : Flow V) (M : Setoid V)

omit [Fintype ι] in
open scoped Classical in
theorem moduleVisit_rebuild (d : Quotient M → ι) (i : ι) :
    moduleVisit (F.rebuild M).visit d i = moduleVisit F.visit (fun α => d ⟦α⟧) i :=
  sum_quotient M (fun A => d A = i) F.visit

omit [Fintype ι] in
open scoped Classical in
theorem exitRate_rebuild (d : Quotient M → ι) (i : ι) :
    exitRate (F.rebuild M).step d i = exitRate F.step (fun α => d ⟦α⟧) i := by
  calc exitRate (F.rebuild M).step d i
      = ∑ A with d A = i, ∑ α with (⟦α⟧ : Quotient M) = A, ∑ B with d B ≠ i,
          ∑ β with (⟦β⟧ : Quotient M) = B, F.step α β := sum_congr rfl fun A _ => sum_comm
    _ = ∑ α with d ⟦α⟧ = i, ∑ B with d B ≠ i, ∑ β with (⟦β⟧ : Quotient M) = B, F.step α β :=
        sum_quotient M (fun A => d A = i) _
    _ = exitRate F.step (fun α => d ⟦α⟧) i :=
        sum_congr rfl fun α _ => sum_quotient M (fun B => d B ≠ i) (F.step α)

variable {F}

open scoped Classical in
/-- **Section 5** (`sec5:rebuild`): the rebuilt network measures the changes of the map equation.
Between two partitions of its nodes, the modules of `M`, the difference is that of the two partitions
of the original nodes. -/
theorem length_rebuild_sub (visit : ∀ α, 0 ≤ F.visit α) (step : ∀ α β, 0 ≤ F.step α β)
    (M : Setoid V) (d d' : Quotient M → ι) :
    (F.rebuild M).length d' - (F.rebuild M).length d =
      F.length (fun α => d' ⟦α⟧) - F.length (fun α => d ⟦α⟧) := by
  have visit' (A : Quotient M) : 0 ≤ (F.rebuild M).visit A := sum_nonneg fun α _ => visit α
  have step' (A B : Quotient M) : 0 ≤ (F.rebuild M).step A B :=
    sum_nonneg fun α _ => sum_nonneg fun β _ => step α β
  simp only [Flow.length_eq]
  rw [mapEquation_sub visit' (exitRate_nonneg step' d) (exitRate_nonneg step' d'),
    mapEquation_sub visit (exitRate_nonneg step _) (exitRate_nonneg step _)]
  simp only [moduleVisit_rebuild, exitRate_rebuild]

end Rebuild

end Rosvall2009
