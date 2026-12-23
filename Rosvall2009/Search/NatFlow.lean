module

public import Rosvall2009.Comparison.Flow
public import Rosvall2009.MapEquation.Undirected
public import Rosvall2009.Search.Transport

/-! # The search algorithm on a network with natural rates

When the rates of the walk are natural numbers up to a common factor, the map equation is, up to
constants, the logarithm of a quotient of natural numbers (`logb_numer_sub`), and the comparisons of
the algorithm are comparisons of products. A level of the algorithm is then a finite computation
(`level_natFlow`). -/

@[expose] public section

namespace Rosvall2009

open Finset Real Certificate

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
def LengthLE (c c' : V → V) : Prop := numer d f c * denom f c' ≤ numer d f c' * denom f c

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
    (natFlow W d f).length c ≤ (natFlow W d f).length c' ↔ LengthLE d f c c' := by
  have h := logb_numer_sub d f hW.ne' c
  have h' := logb_numer_sub d f hW.ne' c'
  have n₁ : (0 : ℝ) < numer d f c := Nat.cast_pos.2 (numer_pos d f c)
  have n₂ : (0 : ℝ) < numer d f c' := Nat.cast_pos.2 (numer_pos d f c')
  have d₁ : (0 : ℝ) < denom f c := Nat.cast_pos.2 (denom_pos f c)
  have d₂ : (0 : ℝ) < denom f c' := Nat.cast_pos.2 (denom_pos f c')
  have e : LengthLE d f c c' ↔ logb 2 (numer d f c) + logb 2 (denom f c') ≤
      logb 2 (numer d f c') + logb 2 (denom f c) := by
    rw [← logb_mul n₁.ne' d₂.ne', ← logb_mul n₂.ne' d₁.ne', logb_le_logb one_lt_two
      (mul_pos n₁ d₂) (mul_pos n₂ d₁), LengthLE]
    exact_mod_cast Iff.rfl
  rw [e, ← mul_le_mul_iff_right₀ hW]
  constructor <;> intro <;> linarith

theorem length_lt_iff {W : ℝ} (hW : 0 < W) (c c' : V → V) :
    (natFlow W d f).length c < (natFlow W d f).length c' ↔ ¬ LengthLE d f c' c := by
  rw [← length_le_iff d f hW, not_le]

/-- A turn of the node `α`, from `c` to `c'`. -/
def TurnNat (c : V → V) (α : V) (c' : V → V) : Prop :=
  (∃ β, (f α β ≠ 0 ∨ f β α ≠ 0) ∧ (∀ γ, c' γ = Function.update c α (c β) γ) ∧ ¬ LengthLE d f c c' ∧
      ∀ γ, (f α γ ≠ 0 ∨ f γ α ≠ 0) → LengthLE d f c' (Function.update c α (c γ))) ∨
    (∀ γ, c' γ = c γ) ∧ ∀ β, (f α β ≠ 0 ∨ f β α ≠ 0) → LengthLE d f c (Function.update c α (c β))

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
  ∀ α β, (f α β ≠ 0 ∨ f β α ≠ 0) → LengthLE d f c (Function.update c α (c β))

instance (c c' : V → V) : Decidable (LengthLE d f c c') := inferInstanceAs (Decidable (_ ≤ _))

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

omit [Fintype V] [Fintype κ] [DecidableEq κ] [DecidableEq V] in
theorem ker_eq_ker {ι : Type*} {c : V → ι} {g : V → κ} (h : ∀ α β, c α = c β ↔ g α = g β) :
    Setoid.ker c = Setoid.ker g := by
  ext α β; exact h α β

omit [DecidableEq V] in
/-- A level of the algorithm on a network with natural rates, from the partition that `g` gives to
the one that `h` gives: one round of turns on the network rebuilt with the modules of `g`, whose
rates are `d'` and `f'`. -/
theorem level_natFlow {ι : Type*} {W : ℝ} (hW : 0 < W) {g : V → κ} (hg : Function.Surjective g)
    {d' : κ → ℕ} {f' : κ → κ → ℕ} (hd : ∀ A, ∑ α with g α = A, d α = d' A)
    (hf : ∀ A B, ∑ α with g α = A, ∑ β with g β = B, f α β = f' A B) (l : List (κ × (κ → κ)))
    (order : (l.map Prod.fst).Nodup ∧ ∀ α, α ∈ l.map Prod.fst) (turns : TurnsNat d' f' id l)
    (hmin : IsLocalMinNat d' f' (final id l)) {h : V → ι}
    (hh : ∀ α β, final id l (g α) = final id l (g β) ↔ h α = h β) :
    Level (natFlow W d f) (Setoid.ker g) (Setoid.ker h) := by
  have hl := localMoving_natFlow hW order turns hmin
  rw [← push_natFlow W hd hf] at hl
  have hlevel := level_of_push _ (kerEquiv_mk hg) hl
  rwa [ker_eq_ker (c := final id l ∘ g) hh] at hlevel

omit [DecidableEq V] in
/-- A level that changes nothing: no move of a module that `g` gives decreases the map equation. -/
theorem level_self_natFlow {W : ℝ} (hW : 0 < W) {g : V → κ} (hg : Function.Surjective g)
    {d' : κ → ℕ} {f' : κ → κ → ℕ} (hd : ∀ A, ∑ α with g α = A, d α = d' A)
    (hf : ∀ A B, ∑ α with g α = A, ∑ β with g β = B, f α β = f' A B)
    (hmin : IsLocalMinNat d' f' id) :
    Level (natFlow W d f) (Setoid.ker g) (Setoid.ker g) := by
  have h := LocalMoving.self (isLocalMin_natFlow hW hmin)
  rw [← push_natFlow W hd hf] at h
  exact level_of_push _ (kerEquiv_mk hg) h

omit [DecidableEq V] in
/-- The movements of the submodules that `g` gives, one round of turns from the partition `c`, after
which no level changes anything. -/
theorem movements_natFlow {κ' ι : Type*} [Fintype κ'] [DecidableEq κ'] {W : ℝ} (hW : 0 < W) {g : V → κ}
    (hg : Function.Surjective g) {d' : κ → ℕ} {f' : κ → κ → ℕ}
    (hd : ∀ A, ∑ α with g α = A, d α = d' A)
    (hf : ∀ A B, ∑ α with g α = A, ∑ β with g β = B, f α β = f' A B) {c : κ → κ}
    (l : List (κ × (κ → κ))) (order : (l.map Prod.fst).Nodup ∧ ∀ α, α ∈ l.map Prod.fst)
    (turns : TurnsNat d' f' c l) (hmin : IsLocalMinNat d' f' (final c l)) {m : V → ι} {m' : V → κ'}
    (hm : ∀ α β, c (g α) = c (g β) ↔ m α = m β)
    (hm' : ∀ α β, final c l (g α) = final c l (g β) ↔ m' α = m' β)
    (last : Level (natFlow W d f) (Setoid.ker m') (Setoid.ker m')) :
    Movements (natFlow W d f) (Setoid.ker g) (Setoid.ker m) (Setoid.ker m') := by
  have hl := localMoving_natFlow hW order turns hmin
  rw [← push_natFlow W hd hf] at hl
  have h : Rebuilding (natFlow W d f) (Setoid.ker (final c l ∘ g)) (Setoid.ker m') := by
    rw [ker_eq_ker (c := final c l ∘ g) hm']
    exact ⟨.refl, last⟩
  have hmoves := movements_of_push _ (kerEquiv_mk hg) hl h
  rwa [ker_eq_ker (c := c ∘ g) hm] at hmoves

/-! ### Undirected networks with natural weights -/

omit [DecidableEq V] in
/-- The walk on an undirected network with natural weights `w`. The visit rates are the total
weights `d` of the links of the nodes, over the sum `W`. -/
theorem ofWalk_natFlow {w : V → V → ℕ} (hw : ∀ α, ∑ β, w α β = d α) (W : ℝ) :
    Flow.ofWalk (linkWalk fun α β => (w α β : ℝ)) (fun α => (d α : ℝ) / W) (fun α β => (w α β : ℝ)) =
      natFlow W d w := by
  ext α β
  · rfl
  · change (d α : ℝ) / W * (w α β / ∑ γ, (w α γ : ℝ)) = w α β / W
    rw [← Nat.cast_sum, hw]
    rcases eq_or_ne (d α) 0 with h | h
    · rw [(sum_eq_zero_iff.1 ((hw α).trans h)) β (mem_univ β)]; simp
    · have h : (d α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h
      field_simp
  · simp [Flow.ofWalk, natFlow]

omit [DecidableEq V] in
theorem isSteadyState_natWeights {w : V → V → ℕ} (hw : ∀ α, ∑ β, w α β = d α)
    (comm : ∀ α β, w α β = w β α) {W : ℕ} (hW : ∑ α, d α = W) (pos : 0 < W) :
    IsSteadyState (linkWalk fun α β => (w α β : ℝ)) (fun α => (d α : ℝ) / W) := by
  have pos : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.2 pos.ne'
  refine ⟨fun α => by positivity, ?_, fun β => ?_⟩
  · rw [← sum_div, ← Nat.cast_sum, hW, div_self pos]
  · have step (α : V) : (d α : ℝ) / W * linkWalk (fun α β => (w α β : ℝ)) α β = w α β / W :=
      congrFun (congrFun (congrArg Flow.step (ofWalk_natFlow hw W)) α) β
    simp only [step, ← sum_div]
    rw [← Nat.cast_sum, sum_congr rfl fun α _ => comm α β, hw]

end NatFlow

end Rosvall2009
