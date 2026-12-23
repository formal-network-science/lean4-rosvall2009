module

public import Rosvall2009.Certificate.Sound
public import Rosvall2009.MapEquation.LowerBound

/-! # From the sets of nodes to the partitions

The search of `Rosvall2009.Certificate.Check` bounds a function of each set of nodes. This file sums
these bounds over the modules of a partition, for a network whose visit rates and rates of steps are
natural numbers: the common denominator of the rates is taken out of the map equation, which is
homogeneous (`mapEquation_const_mul`), and the term of the total exit rate is replaced by its
tangent (`tangent_le_mapEquation`). -/

@[expose] public section

namespace Rosvall2009

open Finset Real

variable {V ι κ : Type*} [Fintype V] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### The map equation is homogeneous -/

theorem mapEquation_const_mul {W : ℝ} (hW : W ≠ 0) (p : V → ℝ) (q : ι → ℝ) (c : V → ι) :
    mapEquation (fun α => W * p α) (fun i => W * q i) c = W * mapEquation p q c := by
  simp only [mapEquation, indexEntropy, moduleEntropy, moduleVisit, ← mul_sum, ← mul_add,
    mul_div_mul_left _ _ hW]
  rw [mul_add, mul_assoc, mul_sum]
  simp only [mul_assoc]

omit [Fintype ι] in
theorem exitRate_const_mul (W : ℝ) (f : V → V → ℝ) (c : V → ι) (i : ι) :
    exitRate (fun α β => W * f α β) c i = W * exitRate f c i := by
  simp only [exitRate, mul_sum]

/-- `W` times the map equation of a walk whose rates are multiples of `1 / W`. -/
theorem mul_codelength {W : ℝ} (hW : W ≠ 0) {P : Matrix V V ℝ} {p : V → ℝ} {d : V → ℕ}
    {f : V → V → ℕ} (hd : ∀ α, W * p α = d α) (hf : ∀ α β, W * stepRate P p α β = f α β)
    (c : V → ι) : W * codelength P p c =
      mapEquation (fun α => (d α : ℝ)) (exitRate (fun α β => (f α β : ℝ)) c) c := by
  rw [codelength, ← mapEquation_const_mul hW]
  simp only [← exitRate_const_mul, hd, hf]

/-! ### The tangent of the index term -/

/-- The slope of `x log₂ x` at `Q`. -/
noncomputable def slope (Q : ℝ) : ℝ := logb 2 Q + 1 / log 2

theorem slope_mul_sub_le {Q x : ℝ} (hQ : 0 < Q) (hx : 0 ≤ x) :
    slope Q * x - Q / log 2 ≤ x * logb 2 x := by
  have h := mul_logb_add_le_mul_logb_self hx hQ
  have e : x * logb 2 Q + (x - Q) / log 2 = slope Q * x - Q / log 2 := by rw [slope]; ring
  rwa [e] at h

theorem slope_mul_self (Q : ℝ) : slope Q * Q - Q / log 2 = Q * logb 2 Q := by
  rw [slope]; ring

/-- The part of a module in the map equation, when the index term is replaced by its tangent of
slope `C`: `k` is the exit rate and `P` the visit rate of the module. -/
noncomputable def modulePart (C k P : ℝ) : ℝ :=
  C * k - 2 * (k * logb 2 k) + (k + P) * logb 2 (k + P)

theorem tangent_le_mapEquation {p : V → ℝ} (hp : ∀ α, 0 ≤ p α) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i)
    (c : V → ι) {Q : ℝ} (hQ : 0 < Q) :
    ∑ i, modulePart (slope Q) (q i) (moduleVisit p c i) - Q / log 2 - ∑ α, p α * logb 2 (p α) ≤
      mapEquation p q c := by
  rw [equation4 hp hq]
  have h := slope_mul_sub_le hQ (sum_nonneg fun i (_ : i ∈ univ) => hq i)
  simp only [modulePart, sum_add_distrib, sum_sub_distrib, ← mul_sum, moduleVisit] at h ⊢
  linarith

/-- The tangent at the total exit rate is exact. -/
theorem mapEquation_eq_tangent {p : V → ℝ} (hp : ∀ α, 0 ≤ p α) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i)
    (c : V → ι) : mapEquation p q c =
      ∑ i, modulePart (slope (∑ i, q i)) (q i) (moduleVisit p c i) - (∑ i, q i) / log 2 -
        ∑ α, p α * logb 2 (p α) := by
  rw [equation4 hp hq]
  have h := slope_mul_self (∑ i, q i)
  simp only [modulePart, sum_add_distrib, sum_sub_distrib, ← mul_sum, moduleVisit] at h ⊢
  linarith

namespace Certificate

/-! ### Networks with natural rates -/

variable (d : V → ℕ) (f : V → V → ℕ)

/-- The exit rate of a set of nodes. -/
def cut [DecidableEq V] (S : Finset V) : ℕ := ∑ α ∈ S, ∑ β ∈ Sᶜ, f α β

/-- The nodes of the module `i`. -/
def module (c : V → ι) (i : ι) : Finset V := {α | c α = i}

omit [Fintype ι] in
theorem exitRate_cast [DecidableEq V] (c : V → ι) (i : ι) :
    exitRate (fun α β => (f α β : ℝ)) c i = cut f (module c i) := by
  simp only [exitRate, cut, module, Nat.cast_sum]
  refine sum_congr rfl fun α _ => sum_congr ?_ fun _ _ => rfl
  ext β; simp

omit [Fintype ι] in
theorem moduleVisit_cast (c : V → ι) (i : ι) :
    moduleVisit (fun α => (d α : ℝ)) c i = (∑ α ∈ module c i, d α : ℕ) := by
  simp only [moduleVisit, module, Nat.cast_sum]

/-- The bound of the certificates in terms of `modulePart`. -/
theorem Bound.le_modulePart {C k P Y : ℕ} (h : Bound C k P Y) {Q : ℝ}
    (hC : (C : ℝ) ≤ 1024 * slope Q) : (Y : ℝ) / 1024 ≤ modulePart (slope Q) k P := by
  unfold Bound at h
  have := mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg (α := ℝ) k)
  rw [div_le_iff₀ (by norm_num), modulePart]
  linarith

/-- The lower bound of the map equation from bounds of the parts of the modules. -/
theorem sum_le_mapEquation [DecidableEq V] {Q : ℝ} (hQ : 0 < Q) (c : V → ι) {y : V → ℝ}
    (hy : ∀ i, ∑ α ∈ module c i, y α ≤
      modulePart (slope Q) (cut f (module c i)) (∑ α ∈ module c i, d α : ℕ)) :
    ∑ α, y α - Q / log 2 - ∑ α, (d α : ℝ) * logb 2 (d α) ≤
      mapEquation (fun α => (d α : ℝ)) (exitRate (fun α β => (f α β : ℝ)) c) c := by
  refine le_trans ?_ (tangent_le_mapEquation (fun α => Nat.cast_nonneg _)
    (exitRate_nonneg (fun _ _ => Nat.cast_nonneg _) c) c hQ)
  have h := sum_le_sum fun i (_ : i ∈ univ) => hy i
  rw [show ∑ i, ∑ α ∈ module c i, y α = ∑ α, y α from sum_module c y] at h
  simp only [exitRate_cast, moduleVisit_cast]
  linarith

/-- The partition `c₀` minimizes the map equation, when the certificates `Y` bound the parts of all
other sets from below, and the parts of its modules from above. -/
theorem minimal_of_bound [DecidableEq V] {C : ℕ} {Y : V → ℕ} {c₀ : V → κ}
    (hQ : 0 < ∑ k, cut f (module c₀ k))
    (hC : (C : ℝ) ≤ 1024 * slope (∑ k, cut f (module c₀ k) : ℕ))
    (bound : ∀ S : Finset V, S = ∅ ∨ (∃ k, S = module c₀ k) ∨
      Bound C (cut f S) (∑ α ∈ S, d α) (∑ α ∈ S, Y α))
    (nonempty : ∀ k, (module c₀ k).Nonempty)
    (exact : ∀ k, modulePart (slope (∑ k, cut f (module c₀ k) : ℕ)) (cut f (module c₀ k))
      (∑ α ∈ module c₀ k, d α : ℕ) ≤ (∑ α ∈ module c₀ k, Y α : ℕ) / 1024) (c : V → ι) :
    mapEquation (fun α => (d α : ℝ)) (exitRate (fun α β => (f α β : ℝ)) c₀) c₀ ≤
      mapEquation (fun α => (d α : ℝ)) (exitRate (fun α β => (f α β : ℝ)) c) c := by
  set Q : ℝ := ((∑ k, cut f (module c₀ k) : ℕ) : ℝ) with hQdef
  -- the shares, lowered in each module of `c₀` so that its bound is an equality
  set part : κ → ℝ := fun k =>
    modulePart (slope Q) (cut f (module c₀ k)) (∑ α ∈ module c₀ k, d α : ℕ) with hpart
  set gap : κ → ℝ := fun k => (∑ α ∈ module c₀ k, Y α : ℕ) / 1024 - part k with hgap
  have gap_nonneg (k : κ) : 0 ≤ gap k := sub_nonneg.2 (exact k)
  set y : V → ℝ := fun α => (Y α : ℝ) / 1024 - gap (c₀ α) / #(module c₀ (c₀ α)) with hy
  have y_le (α : V) : y α ≤ (Y α : ℝ) / 1024 :=
    sub_le_self _ (div_nonneg (gap_nonneg _) (Nat.cast_nonneg _))
  have y_module (k : κ) : ∑ α ∈ module c₀ k, y α = part k := by
    have h1 : ∑ α ∈ module c₀ k, y α =
        ∑ α ∈ module c₀ k, ((Y α : ℝ) / 1024 - gap k / #(module c₀ k)) :=
      sum_congr rfl fun α hα => by
        have : c₀ α = k := by simpa [module] using hα
        simp only [hy, this]
    have h2 : (#(module c₀ k) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (nonempty k).card_pos.ne'
    rw [h1, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ h2, ← sum_div, hgap]
    push_cast
    ring
  have key := sum_le_mapEquation d f (Q := Q) (hQdef ▸ Nat.cast_pos.2 hQ) c (y := y) fun i => by
    rcases bound (module c i) with h | ⟨k, h⟩ | h
    · rw [h]; simp [cut, modulePart]
    · rw [h, y_module]
    · refine (sum_le_sum fun α _ => y_le α).trans ?_
      have := h.le_modulePart hC
      rwa [Nat.cast_sum, sum_div] at this
  refine le_trans (le_of_eq ?_) key
  rw [mapEquation_eq_tangent (fun α => Nat.cast_nonneg _)
    (exitRate_nonneg (fun _ _ => Nat.cast_nonneg _) c₀)]
  have e : ∑ k, exitRate (fun α β => (f α β : ℝ)) c₀ k = Q := by
    simp only [exitRate_cast, hQdef, Nat.cast_sum]
  have e2 : ∑ α, y α = ∑ k, part k := by
    rw [← sum_module c₀ y]
    exact sum_congr rfl fun k _ => y_module k
  rw [e, e2]
  simp only [exitRate_cast, moduleVisit_cast, hpart]

/-- The certificates of the sets give a lower bound of the map equation of all partitions of which
no module is an exception. -/
theorem le_mapEquation_of_bound [DecidableEq V] {C : ℕ} {Y : V → ℕ} {Q : ℕ} (hQ : 0 < Q)
    (hC : (C : ℝ) ≤ 1024 * slope Q) (c : V → ι)
    (bound : ∀ i, module c i = ∅ ∨
      Bound C (cut f (module c i)) (∑ α ∈ module c i, d α) (∑ α ∈ module c i, Y α)) :
    (∑ α, Y α : ℕ) / 1024 - Q / log 2 - ∑ α, (d α : ℝ) * logb 2 (d α) ≤
      mapEquation (fun α => (d α : ℝ)) (exitRate (fun α β => (f α β : ℝ)) c) c := by
  have key := sum_le_mapEquation d f (Q := (Q : ℝ)) (by exact_mod_cast hQ) c
    (y := fun α => (Y α : ℝ) / 1024) fun i => by
      rcases bound i with h | h
      · rw [h]; simp [cut, modulePart]
      · have := h.le_modulePart hC
        rwa [Nat.cast_sum, sum_div] at this
  rwa [← sum_div, ← Nat.cast_sum] at key

/-! ### The search covers all sets -/

section List

variable [DecidableEq V] {l : List V} (nodup : l.Nodup) (all : ∀ v, v ∈ l) (S : Finset V)
include nodup all

theorem sum_list (g : V → ℕ) : (l.map g).sum = ∑ α, g α := by
  rw [← List.sum_toFinset _ nodup]
  exact sum_congr (by ext v; simp [all]) fun _ _ => rfl

theorem pick_eq_sum (g : V → ℕ) : pick (fun v => decide (v ∈ S)) g l = ∑ α ∈ S, g α := by
  rw [pick, sum_list nodup all, ← sum_filter_add_sum_filter_not univ (· ∈ S)]
  rw [sum_eq_zero (s := {x | x ∉ S}) fun α hα => by simp [(mem_filter.1 hα).2], add_zero]
  exact sum_congr (by ext; simp) fun α hα => by simp [hα]

theorem out_eq_cut :
    out f (fun v => decide (v ∈ S)) l (fun _ => 0) (fun _ => 0) 0 = cut f S := by
  have h0 : (l.map fun u => bif decide (u ∈ S) then 0 else 0).sum = 0 :=
    List.sum_eq_zero fun x hx => by
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 hx
      cases decide (u ∈ S) <;> rfl
  rw [out, h0, inner, cut, ← pick_eq_sum nodup all, pick, zero_add, zero_add]
  refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
  rw [sum_list nodup all]
  cases hu : decide (u ∈ S)
  · simp
  · rw [← sum_filter_add_sum_filter_not univ (· ∈ S),
      sum_eq_zero fun α hα => by simp [(mem_filter.1 hα).2], zero_add]
    exact sum_congr (by ext; simp) fun α hα => by simp [mem_compl.1 hα]

end List

/-- The checked bound for every set of nodes that is not an exception. -/
theorem bound_of_check [DecidableEq V] {C : ℕ} {exc : List (List ℕ)} {cert : Cert} {id : V → ℕ}
    (inj : Function.Injective id) {l : List V} (nodup : l.Nodup) (all : ∀ v, v ∈ l) {Y : V → ℕ}
    (h : check C exc cert (nodes id d Y f l) (l.map fun _ => 0) (l.map fun _ => 0) 0 0 0 [] = true)
    (S : Finset V) : (∃ m ∈ exc, ∀ v, v ∈ S ↔ id v ∈ m) ∨
      Bound C (cut f S) (∑ α ∈ S, d α) (∑ α ∈ S, Y α) := by
  have hnames : ∀ (l : List V) (m : List ℕ) (n : ℕ),
      n ∈ names (fun v => decide (v ∈ S)) id l m ↔ n ∈ m ∨ ∃ v ∈ l, v ∈ S ∧ id v = n := by
    intro l
    induction l with
    | nil => simp [names]
    | cons u l ih =>
      intro m n
      have e : names (fun v => decide (v ∈ S)) id (u :: l) m =
        names (fun v => decide (v ∈ S)) id l (bif decide (u ∈ S) then id u :: m else m) := rfl
      rw [e, ih]
      by_cases hu : u ∈ S <;> simp [hu, or_assoc, or_left_comm, eq_comm]
  rcases check_sound f (fun v => decide (v ∈ S)) id d Y cert h with h | h
  · refine .inl ⟨_, h, fun v => ?_⟩
    rw [hnames]
    simp only [List.not_mem_nil, false_or]
    exact ⟨fun hv => ⟨v, all v, hv, rfl⟩, fun ⟨u, _, hu, e⟩ => inj e ▸ hu⟩
  · rw [out_eq_cut f nodup all, pick_eq_sum nodup all, pick_eq_sum nodup all, zero_add,
      zero_add] at h
    exact .inr h

/-- An exception of the search, as a set of nodes. -/
def excSet {n : ℕ} (m : List ℕ) : Finset (Fin n) := {v | v.val ∈ m}

theorem eq_excSet {n : ℕ} {S : Finset (Fin n)} {m : List ℕ} (h : ∀ v, v ∈ S ↔ v.val ∈ m) :
    S = excSet m := by
  ext v; simp [excSet, h v]

/-! ### Upper bounds of the parts of a few sets -/

/-- `modulePart (slope Q) k P` is at most `Y / 1024`, with the bounds `a`, `b`, `c` of the
logarithms of `Q`, `k` and `k + P`. -/
def upper (Q k P Y a b c : ℕ) : Bool :=
  powLe Q 1024 2 a && powLe 2 b k 1024 && powLe (k + P) 1024 2 c &&
    Nat.ble ((a + 1478) * k + (k + P) * c) (Y + 2 * k * b)

theorem slope_le_of_powLe {Q a : ℕ} (hQ : 0 < Q) (h : powLe Q 1024 2 a = true) :
    1024 * slope Q ≤ (a + 1478 : ℕ) := by
  have h1 := mul_logb_le_of_powLe hQ h
  have h2 := div_log_two_lt
  rw [slope, mul_add, mul_one_div]
  push_cast
  linarith

theorem modulePart_le_of_upper {Q k P Y a b c : ℕ} (hQ : 0 < Q) (hkP : 0 < k + P)
    (h : upper Q k P Y a b c = true) : modulePart (slope Q) k P ≤ (Y : ℝ) / 1024 := by
  rw [upper, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨ha, hb⟩, hc⟩, h⟩ := h
  have e₁ := mul_le_mul_of_nonneg_right (slope_le_of_powLe hQ ha) (Nat.cast_nonneg (α := ℝ) k)
  have e₂ := mul_le_mul_of_nonneg_left (le_mul_logb_of_powLe hb) (Nat.cast_nonneg (α := ℝ) k)
  have e₃ := mul_le_mul_of_nonneg_left (mul_logb_le_of_powLe hkP hc)
    (Nat.cast_nonneg (α := ℝ) (k + P))
  have e₄ : ((a + 1478 : ℕ) * k + (k + P : ℕ) * c : ℝ) ≤ Y + 2 * k * b := by
    exact_mod_cast Nat.le_of_ble_eq_true h
  rw [le_div_iff₀ (by norm_num), modulePart]
  push_cast at e₁ e₃ e₄ ⊢
  linarith

end Certificate

end Rosvall2009
