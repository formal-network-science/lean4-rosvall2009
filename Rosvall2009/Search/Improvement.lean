module

public import Rosvall2009.Comparison.Flow
public import Rosvall2009.MapEquation.Undirected
public import Rosvall2009.Search.Transport

/-! # The extensions can improve on the core algorithm

On a tree with eight nodes, the core algorithm stops at two modules, and the single-node movements
then move one node and decrease the map equation (`exists_movements_lt`). The rates of the walk are
natural numbers up to a common factor, and the map equation for such rates is, up to constants, the
logarithm of a quotient of natural numbers (`logb_numer_sub`): the comparisons of the algorithm are
comparisons of products. -/

@[expose] public section

namespace Rosvall2009

open Finset Real Certificate

/-! ### The algorithm on a network with natural rates -/

section NatFlow

variable {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ] [DecidableEq κ]

/-- The network with the visit rates `d / W` and the rates `f / W` of the steps. -/
noncomputable def natFlow (W : ℝ) (d : V → ℕ) (f : V → V → ℕ) : Flow V where
  visit α := d α / W
  step α β := f α β / W
  Linked α β := f α β ≠ 0 ∨ f β α ≠ 0

variable (d : V → ℕ) (f : V → V → ℕ)

/-- `x ^ x` over the total exit rate and over the rates of the module codebooks. -/
def numer (c : V → V) : ℕ :=
  (∑ i, cut f (module c i)) ^ (∑ i, cut f (module c i)) *
    ∏ i, (cut f (module c i) + ∑ α ∈ module c i, d α) ^
      (cut f (module c i) + ∑ α ∈ module c i, d α)

/-- `x ^ (2 x)` over the exit rates of the modules. -/
def denom (c : V → V) : ℕ := ∏ i, cut f (module c i) ^ (2 * cut f (module c i))

/-- The partition `c` has a map equation at most that of `c'`. -/
def LE (c c' : V → V) : Prop := numer d f c * denom f c' ≤ numer d f c' * denom f c

theorem pow_self_pos (n : ℕ) : 0 < n ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · norm_num
  · positivity

theorem numer_pos (c : V → V) : 0 < numer d f c :=
  Nat.mul_pos (pow_self_pos _) (prod_pos fun _ _ => pow_self_pos _)

theorem denom_pos (c : V → V) : 0 < denom f c := prod_pos fun i _ => by
  rw [mul_comm, pow_mul]
  exact Nat.pow_pos (pow_self_pos _)

/-- The map equation of a network with natural rates. -/
theorem logb_numer_sub {W : ℝ} (hW : W ≠ 0) (c : V → V) :
    W * (natFlow W d f).length c + ∑ α, (d α : ℝ) * logb 2 (d α) =
      logb 2 (numer d f c) - logb 2 (denom f c) := by
  have h := mapEquation_const_mul hW (natFlow W d f).visit (exitRate (natFlow W d f).step c) c
  rw [Flow.length_eq, ← h]
  simp only [← exitRate_const_mul, natFlow, mul_div_cancel₀ _ hW]
  rw [mapEquation_cast]
  have hpow (n : ℕ) : ((n ^ n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_self_pos n).ne'
  have hpow2 (n : ℕ) : ((n ^ (2 * n) : ℕ) : ℝ) ≠ 0 := by
    rw [mul_comm, pow_mul]
    exact Nat.cast_ne_zero.2 (Nat.pow_pos (pow_self_pos n)).ne'
  have hlog (n : ℕ) : logb 2 ((n ^ n : ℕ) : ℝ) = n * logb 2 n := by rw [Nat.cast_pow, logb_pow]
  have hlog2 (n : ℕ) : logb 2 ((n ^ (2 * n) : ℕ) : ℝ) = 2 * (n * logb 2 n) := by
    rw [Nat.cast_pow, logb_pow]; push_cast; ring
  rw [numer, denom, Nat.cast_mul, logb_mul (hpow _) (by
    rw [Nat.cast_prod]; exact prod_ne_zero_iff.2 fun _ _ => hpow _), Nat.cast_prod, Nat.cast_prod,
    logb_prod _ _ fun _ _ => hpow _, logb_prod _ _ fun _ _ => hpow2 _]
  simp only [hlog, hlog2, ← mul_sum]
  ring

theorem length_le_iff {W : ℝ} (hW : 0 < W) (c c' : V → V) :
    (natFlow W d f).length c ≤ (natFlow W d f).length c' ↔ LE d f c c' := by
  have h := logb_numer_sub d f hW.ne' c
  have h' := logb_numer_sub d f hW.ne' c'
  have n₁ : (0 : ℝ) < numer d f c := Nat.cast_pos.2 (numer_pos d f c)
  have n₂ : (0 : ℝ) < numer d f c' := Nat.cast_pos.2 (numer_pos d f c')
  have d₁ : (0 : ℝ) < denom f c := Nat.cast_pos.2 (denom_pos f c)
  have d₂ : (0 : ℝ) < denom f c' := Nat.cast_pos.2 (denom_pos f c')
  have e : LE d f c c' ↔ logb 2 (numer d f c) + logb 2 (denom f c') ≤
      logb 2 (numer d f c') + logb 2 (denom f c) := by
    rw [← logb_mul n₁.ne' d₂.ne', ← logb_mul n₂.ne' d₁.ne', logb_le_logb one_lt_two
      (mul_pos n₁ d₂) (mul_pos n₂ d₁), LE]
    exact_mod_cast Iff.rfl
  rw [e, ← mul_le_mul_iff_right₀ hW]
  constructor <;> intro <;> linarith

theorem length_lt_iff {W : ℝ} (hW : 0 < W) (c c' : V → V) :
    (natFlow W d f).length c < (natFlow W d f).length c' ↔ ¬ LE d f c' c := by
  rw [← length_le_iff d f hW, not_le]

/-- A turn of the node `α`, from `c` to `c'`. -/
def TurnNat (c : V → V) (α : V) (c' : V → V) : Prop :=
  (∃ β, (f α β ≠ 0 ∨ f β α ≠ 0) ∧ (∀ γ, c' γ = Function.update c α (c β) γ) ∧ ¬ LE d f c c' ∧
      ∀ γ, (f α γ ≠ 0 ∨ f γ α ≠ 0) → LE d f c' (Function.update c α (c γ))) ∨
    (∀ γ, c' γ = c γ) ∧ ∀ β, (f α β ≠ 0 ∨ f β α ≠ 0) → LE d f c (Function.update c α (c β))

/-- The turns of the nodes of a list, with the partition after each turn. -/
def TurnsNat : (V → V) → List (V × (V → V)) → Prop
  | _, [] => True
  | c, (α, c') :: l => TurnNat d f c α c' ∧ TurnsNat c' l

/-- The partition after the last turn. -/
def final : (V → V) → List (V × (V → V)) → V → V
  | c, [] => c
  | _, (_, c') :: l => final c' l

/-- No move decreases the map equation. -/
def IsLocalMinNat (c : V → V) : Prop :=
  ∀ α β, (f α β ≠ 0 ∨ f β α ≠ 0) → LE d f c (Function.update c α (c β))

instance (c c' : V → V) : Decidable (LE d f c c') := inferInstanceAs (Decidable (_ ≤ _))

instance (c : V → V) (α : V) (c' : V → V) : Decidable (TurnNat d f c α c') :=
  inferInstanceAs (Decidable (_ ∨ _))

instance decidableTurnsNat : ∀ (c : V → V) (l : List (V × (V → V))), Decidable (TurnsNat d f c l)
  | _, [] => .isTrue trivial
  | _, (_, c') :: l => @instDecidableAnd _ _ _ (decidableTurnsNat c' l)

instance (c : V → V) : Decidable (IsLocalMinNat d f c) :=
  inferInstanceAs (Decidable (∀ _ _, _ → _))

variable {d f}

omit [Fintype V] in
theorem moveTo_eq (c : V → V) (α β : V) : moveTo c α β = Function.update c α (c β) := by
  unfold moveTo
  congr!

theorem TurnNat.turn {W : ℝ} (hW : 0 < W) {c c' : V → V} {α : V} (h : TurnNat d f c α c') :
    Turn (natFlow W d f) c α c' := by
  rcases h with ⟨β, linked, h₁, h₂, h₃⟩ | ⟨h₁, h₂⟩
  · obtain rfl : c' = moveTo c α β := by rw [moveTo_eq]; exact funext h₁
    exact .move β linked ((length_lt_iff d f hW _ _).2 h₂) fun γ hγ =>
      (length_le_iff d f hW _ _).2 (moveTo_eq c α γ ▸ h₃ γ hγ)
  · obtain rfl : c' = c := funext h₁
    exact .stay fun β hβ => (length_le_iff d f hW _ _).2 (moveTo_eq c' α β ▸ h₂ β hβ)

theorem TurnsNat.turns {W : ℝ} (hW : 0 < W) : ∀ {c : V → V} {l : List (V × (V → V))},
    TurnsNat d f c l → Turns (natFlow W d f) (l.map Prod.fst) c (final c l)
  | c, [], _ => .nil c
  | _, (_, _) :: _, h => .cons (h.1.turn hW) (h.2.turns hW)

/-- One round of turns, after which no move decreases the map equation. -/
theorem localMoving_natFlow {W : ℝ} (hW : 0 < W) {c : V → V} {l : List (V × (V → V))}
    (order : (l.map Prod.fst).Nodup ∧ ∀ α, α ∈ l.map Prod.fst) (h : TurnsNat d f c l)
    (hmin : IsLocalMinNat d f (final c l)) : LocalMoving (natFlow W d f) c (final c l) := by
  refine ⟨[l.map Prod.fst], by simpa [IsOrder] using order, by simpa using h.turns hW,
    fun α β hαβ => ?_⟩
  exact (length_le_iff d f hW _ _).2 (moveTo_eq _ α β ▸ hmin α β hαβ)

theorem isLocalMin_natFlow {W : ℝ} (hW : 0 < W) {c : V → V} (hmin : IsLocalMinNat d f c) :
    IsLocalMin (natFlow W d f) c := fun α β hαβ =>
  (length_le_iff d f hW _ _).2 (moveTo_eq _ α β ▸ hmin α β hαβ)

omit [Fintype κ] [DecidableEq V] in
/-- The rebuilt network has natural rates too. -/
theorem push_natFlow (W : ℝ) {g : V → κ} {d' : κ → ℕ} {f' : κ → κ → ℕ}
    (hd : ∀ A, ∑ α with g α = A, d α = d' A)
    (hf : ∀ A B, ∑ α with g α = A, ∑ β with g β = B, f α β = f' A B) :
    (natFlow W d f).push g = natFlow W d' f' := by
  have hne (A B : κ) : f' A B ≠ 0 ↔ ∃ α β, g α = A ∧ g β = B ∧ f α β ≠ 0 := by
    rw [← hf, Ne, sum_eq_zero_iff]
    simp only [mem_filter, mem_univ, true_and, sum_eq_zero_iff]
    push Not
    exact ⟨fun ⟨α, hα, β, hβ, h⟩ => ⟨α, β, hα, hβ, h⟩, fun ⟨α, β, hα, hβ, h⟩ => ⟨α, hα, β, hβ, h⟩⟩
  ext A B
  · simp only [Flow.push, natFlow, ← sum_div, ← hd, Nat.cast_sum]
  · simp only [Flow.push, natFlow, ← sum_div, ← hf, Nat.cast_sum]
  · simp only [Flow.push, natFlow, hne]
    constructor
    · rintro ⟨α, β, hα, hβ, h | h⟩
      · exact .inl ⟨α, β, hα, hβ, h⟩
      · exact .inr ⟨β, α, hβ, hα, h⟩
    · rintro (⟨α, β, hα, hβ, h⟩ | ⟨α, β, hα, hβ, h⟩)
      · exact ⟨α, β, hα, hβ, .inl h⟩
      · exact ⟨β, α, hβ, hα, .inr h⟩

end NatFlow

/-! ### The tree -/

/-- The links of the tree. -/
def treeLinks : List (Fin 8 × Fin 8) := [(0, 1), (0, 2), (0, 4), (1, 3), (4, 5), (5, 6), (5, 7)]

/-- The weights of the tree. -/
def treeNat (α β : Fin 8) : ℕ := if (α, β) ∈ treeLinks ∨ (β, α) ∈ treeLinks then 1 else 0

/-- The degrees of the nodes. -/
def treeDegree : Fin 8 → ℕ := ![3, 2, 1, 1, 2, 3, 1, 1]

theorem sum_treeNat : ∀ α, ∑ β, treeNat α β = treeDegree α := by decide +kernel

theorem treeNat_comm : ∀ α β, treeNat α β = treeNat β α := by decide +kernel

theorem treeDegree_pos : ∀ α, 0 < treeDegree α := by decide +kernel

theorem sum_treeDegree : ∑ α, treeDegree α = 14 := by decide +kernel

theorem tree_step (α β : Fin 8) : (treeDegree α / 14 : ℝ) *
    linkWalk (fun α β => (treeNat α β : ℝ)) α β = treeNat α β / 14 := by
  have h : (treeDegree α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (treeDegree_pos α).ne'
  rw [linkWalk, ← Nat.cast_sum, sum_treeNat]
  field_simp

theorem tree_isSteadyState : IsSteadyState (linkWalk fun α β => (treeNat α β : ℝ))
    (fun α => (treeDegree α : ℝ) / 14) := by
  refine ⟨fun α => by positivity, ?_, fun β => ?_⟩
  · rw [← sum_div, ← Nat.cast_sum, sum_treeDegree]
    norm_num
  · simp only [tree_step, ← sum_div]
    rw [← Nat.cast_sum, sum_congr rfl fun α _ => treeNat_comm α β, sum_treeNat]

theorem tree_flow : Flow.ofWalk (linkWalk fun α β => (treeNat α β : ℝ))
    (fun α => (treeDegree α : ℝ) / 14) (fun α β => (treeNat α β : ℝ)) =
      natFlow 14 treeDegree treeNat := by
  ext α β
  · rfl
  · exact tree_step α β
  · simp [Flow.ofWalk, natFlow]

/-- The first level: the modules `{0, 2, 4}`, `{1, 3}` and `{5, 6, 7}`. -/
def firstTurns : List (Fin 8 × (Fin 8 → Fin 8)) :=
  [(2, ![0, 1, 0, 3, 4, 5, 6, 7]), (4, ![0, 1, 0, 3, 0, 5, 6, 7]), (0, ![0, 1, 0, 3, 0, 5, 6, 7]),
    (7, ![0, 1, 0, 3, 0, 5, 6, 5]), (5, ![0, 1, 0, 3, 0, 5, 6, 5]), (1, ![0, 3, 0, 3, 0, 5, 6, 5]),
    (6, ![0, 3, 0, 3, 0, 5, 5, 5]), (3, ![0, 3, 0, 3, 0, 5, 5, 5])]

/-- The second level, on the three modules of the first: the modules `{0, 1, 2, 3, 4}` and
`{5, 6, 7}`. -/
def secondTurns : List (Fin 3 × (Fin 3 → Fin 3)) :=
  [(1, ![0, 0, 2]), (0, ![0, 0, 2]), (2, ![0, 0, 2])]

/-- The single-node movements: the node `4` moves to the module `{5, 6, 7}`. -/
def nodeTurns : List (Fin 8 × (Fin 8 → Fin 8)) :=
  [(4, ![0, 0, 0, 0, 5, 5, 5, 5]), (0, ![0, 0, 0, 0, 5, 5, 5, 5]), (1, ![0, 0, 0, 0, 5, 5, 5, 5]),
    (2, ![0, 0, 0, 0, 5, 5, 5, 5]), (3, ![0, 0, 0, 0, 5, 5, 5, 5]), (5, ![0, 0, 0, 0, 5, 5, 5, 5]),
    (6, ![0, 0, 0, 0, 5, 5, 5, 5]), (7, ![0, 0, 0, 0, 5, 5, 5, 5])]

/-- The names of the modules of the first level, of the core algorithm, and of its extension. -/
def firstModules : Fin 8 → Fin 3 := ![0, 1, 0, 1, 0, 2, 2, 2]

@[inherit_doc firstModules]
def coreModules : Fin 8 → Fin 2 := ![0, 0, 0, 0, 0, 1, 1, 1]

@[inherit_doc firstModules]
def movedModules : Fin 8 → Fin 2 := ![0, 0, 0, 0, 1, 1, 1, 1]

/-- The partition of the core algorithm, with the modules named by nodes. -/
def coreLabels : Fin 8 → Fin 8 := ![0, 0, 0, 0, 0, 5, 5, 5]

theorem ker_eq_ker {V ι κ : Type*} {c : V → ι} {g : V → κ} (h : ∀ α β, c α = c β ↔ g α = g β) :
    Setoid.ker c = Setoid.ker g := by
  ext α β; exact h α β

theorem first_level : Level (natFlow 14 treeDegree treeNat) ⊥ (Setoid.ker firstModules) := by
  have h := localMoving_natFlow (W := 14) (by norm_num) (d := treeDegree) (f := treeNat) (c := id)
    (l := firstTurns) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [← push_natFlow 14 (g := id) (d := treeDegree) (f := treeNat) (by decide +kernel)
    (by decide +kernel)] at h
  have hbot : (⊥ : Setoid (Fin 8)) = Setoid.ker id := rfl
  have hlevel := level_of_push _ (kerEquiv_mk Function.surjective_id) h
  rw [hbot]
  convert hlevel using 1
  exact ker_eq_ker (by decide +kernel)

theorem second_level : Level (natFlow 14 treeDegree treeNat) (Setoid.ker firstModules)
    (Setoid.ker coreModules) := by
  have h := localMoving_natFlow (W := 14) (by norm_num) (d := ![6, 3, 5])
    (f := ![![4, 1, 1], ![1, 2, 0], ![1, 0, 4]]) (c := id) (l := secondTurns) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [← push_natFlow 14 (g := firstModules) (d := treeDegree) (f := treeNat) (by decide +kernel)
    (by decide +kernel)] at h
  have hlevel := level_of_push _ (kerEquiv_mk (g := firstModules) (by decide +kernel)) h
  convert hlevel using 1
  exact ker_eq_ker (by decide +kernel)

/-- Merging the two modules of a partition of the tree does not decrease the map equation. -/
theorem last_level {g : Fin 8 → Fin 2} (hg : Function.Surjective g) {d' : Fin 2 → ℕ}
    {f' : Fin 2 → Fin 2 → ℕ} (hd : ∀ A, ∑ α with g α = A, treeDegree α = d' A)
    (hf : ∀ A B, ∑ α with g α = A, ∑ β with g β = B, treeNat α β = f' A B)
    (hmin : IsLocalMinNat d' f' id) :
    Level (natFlow 14 treeDegree treeNat) (Setoid.ker g) (Setoid.ker g) := by
  have h := LocalMoving.self (isLocalMin_natFlow (W := 14) (by norm_num) hmin)
  rw [← push_natFlow 14 hd hf] at h
  exact level_of_push _ (kerEquiv_mk hg) h

theorem core : CoreAlgorithm (natFlow 14 treeDegree treeNat) (Setoid.ker coreModules) :=
  ⟨(Relation.ReflTransGen.single first_level).tail second_level,
    last_level (d' := ![9, 5]) (f' := ![![8, 1], ![1, 4]]) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)⟩

theorem moved : Movements (natFlow 14 treeDegree treeNat) ⊥ (Setoid.ker coreModules)
    (Setoid.ker movedModules) := by
  have h := localMoving_natFlow (W := 14) (by norm_num) (d := treeDegree) (f := treeNat)
    (c := coreLabels) (l := nodeTurns) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [← push_natFlow 14 (g := id) (d := treeDegree) (f := treeNat) (by decide +kernel)
    (by decide +kernel)] at h
  have e₁ : Setoid.ker (coreLabels ∘ id) = Setoid.ker coreModules := ker_eq_ker (by decide +kernel)
  have e₂ : Setoid.ker (final coreLabels nodeTurns ∘ id) = Setoid.ker movedModules :=
    ker_eq_ker (by decide +kernel)
  have hbot : (⊥ : Setoid (Fin 8)) = Setoid.ker id := rfl
  rw [hbot, ← e₁]
  refine movements_of_push _ (kerEquiv_mk Function.surjective_id) h ?_
  rw [e₂]
  exact ⟨.refl, last_level (d' := ![7, 7]) (f' := ![![6, 1], ![1, 6]]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- **Section 5** (`sec5:improve`): the extensions can improve on the core algorithm. On some
undirected network, single-node movements applied to a result of the core algorithm decrease the map
equation. -/
theorem exists_movements_lt : ∃ (w : Fin 8 → Fin 8 → ℝ) (p : Fin 8 → ℝ), (∀ α β, 0 ≤ w α β) ∧
    (∀ α β, w α β = w β α) ∧ IsSteadyState (linkWalk w) p ∧
    ∃ M M', CoreAlgorithm (Flow.ofWalk (linkWalk w) p w) M ∧
      Movements (Flow.ofWalk (linkWalk w) p w) ⊥ M M' ∧
      (Flow.ofWalk (linkWalk w) p w).lengthOf M' < (Flow.ofWalk (linkWalk w) p w).lengthOf M := by
  refine ⟨fun α β => treeNat α β, fun α => treeDegree α / 14, fun α β => Nat.cast_nonneg _,
    fun α β => congrArg _ (treeNat_comm α β), tree_isSteadyState, Setoid.ker coreModules,
    Setoid.ker movedModules, ?_⟩
  rw [tree_flow]
  refine ⟨core, moved, ?_⟩
  have e₁ : Setoid.ker coreLabels = Setoid.ker coreModules := ker_eq_ker (by decide +kernel)
  have e₂ : Setoid.ker (final coreLabels nodeTurns) = Setoid.ker movedModules :=
    ker_eq_ker (by decide +kernel)
  rw [← e₁, ← e₂, ← Flow.length_eq_lengthOf, ← Flow.length_eq_lengthOf,
    length_lt_iff _ _ (by norm_num)]
  decide +kernel

end Rosvall2009
