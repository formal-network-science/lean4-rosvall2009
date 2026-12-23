module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Rosvall2009.Basic.MulLogb
public import Rosvall2009.Certificate.Check

/-! # The soundness of the certificates

`check_sound`: when the search succeeds, the sum of the shares of every set of nodes that is not an
exception is at most `C k - 2 k log₂ k + (k + P) log₂ (k + P)`, for the exit rate `k` and the visit
rate `P` of the set. -/

@[expose] public section

namespace Rosvall2009.Certificate

open Real

/-! ### The logarithms -/

theorem logb_two_pow (g : ℕ) : logb 2 ((2 : ℝ) ^ g) = g := by
  rw [logb_pow, logb_self_eq_one one_lt_two, mul_one]

theorem mul_logb_le_of_ble {k g : ℕ} (hk : 0 < k) (h : Nat.ble (k ^ 1024) (2 ^ g) = true) :
    1024 * logb 2 k ≤ g := by
  have h2 : (k : ℝ) ^ 1024 ≤ (2 : ℝ) ^ g := by exact_mod_cast Nat.le_of_ble_eq_true h
  have h3 := logb_le_logb_of_le (b := 2) one_lt_two (by positivity) h2
  rw [logb_two_pow, logb_pow] at h3
  exact h3

theorem le_mul_logb_of_ble {T g : ℕ} (h : Nat.ble (2 ^ g) (T ^ 1024) = true) :
    g ≤ 1024 * logb 2 T := by
  have h2 : (2 : ℝ) ^ g ≤ (T : ℝ) ^ 1024 := by exact_mod_cast Nat.le_of_ble_eq_true h
  have h3 := logb_le_logb_of_le (b := 2) one_lt_two (by positivity) h2
  rw [logb_two_pow, logb_pow] at h3
  exact h3

theorem lt_div_log_two : (1477 : ℝ) < 1024 / log 2 := by
  rw [lt_div_iff₀ (log_pos one_lt_two)]
  have := Real.log_two_lt_d9
  linarith

theorem div_log_two_lt : 1024 / log 2 < (1478 : ℝ) := by
  rw [div_lt_iff₀ (log_pos one_lt_two)]
  have := Real.log_two_gt_d9
  linarith

/-- A slope that passes the check is at most the slope of `x log x` at `T`. -/
theorem slope_le {T t : ℕ} (h : Nat.ble (2 ^ (t - 1477)) (T ^ 1024) = true) :
    (t : ℝ) ≤ 1024 * (logb 2 T + 1 / log 2) := by
  have h1 := le_mul_logb_of_ble h
  have h2 := lt_div_log_two
  have h3 : (t : ℝ) ≤ (t - 1477 : ℕ) + 1477 := by exact_mod_cast (by omega : t ≤ t - 1477 + 1477)
  rw [mul_add, mul_one_div]
  linarith

/-- The tangent of `x log x` at `T`. -/
theorem tangent_le {T t : ℕ} (hT : 0 < T) (h : Nat.ble (2 ^ (t - 1477)) (T ^ 1024) = true) {x : ℝ}
    (hx : 0 ≤ x) : (t : ℝ) * x - 1478 * T ≤ 1024 * (x * logb 2 x) := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have h1 := mul_logb_add_le_mul_logb_self hx hT'
  have h2 := mul_le_mul_of_nonneg_right (slope_le h) hx
  have h3 := mul_le_mul_of_nonneg_right div_log_two_lt.le hT'.le
  have h4 : 1024 * (x * logb 2 T + (x - T) / log 2) =
      1024 * (logb 2 T + 1 / log 2) * x - 1024 / log 2 * T := by ring
  linarith

/-! ### One inequality for all sets of a branch -/

set_option exponentiation.threshold 2000 in
theorem ok_sound {C t m r k g : ℕ} (h : ok C t m r k g = true) :
    2048 * ((k : ℝ) * logb 2 k) + m ≤ (C + t) * k + r := by
  rw [ok, Bool.and_eq_true] at h
  obtain ⟨hg, h1⟩ := h
  have h2 : (2 * k * g + m : ℝ) ≤ (C + t) * k + r := by exact_mod_cast Nat.le_of_ble_eq_true h1
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using h2
  · have h3 := mul_le_mul_of_nonneg_left (mul_logb_le_of_ble hk hg)
      (show (0 : ℝ) ≤ 2 * k by positivity)
    linarith

set_option exponentiation.threshold 2000 in
/-- The checked bound at two exit rates holds between them. -/
theorem ok_between {C t m r k₁ k₂ k g₁ g₂ : ℕ} (h₁ : ok C t m r k₁ g₁ = true)
    (h₂ : ok C t m r k₂ g₂ = true) (hk₁ : k₁ ≤ k) (hk₂ : k ≤ k₂) :
    2048 * ((k : ℝ) * logb 2 k) + m ≤ (C + t) * k + r := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ))
      (fun x => 2048 * (x * logb 2 x) + -((C + t : ℝ) * x)) := by
    refine ConvexOn.add ?_ ?_
    · simpa only [smul_eq_mul] using convexOn_mul_logb.smul (show (0 : ℝ) ≤ 2048 by norm_num)
    · refine ⟨convex_Ici 0, fun x _ y _ a b _ _ _ => le_of_eq ?_⟩
      simp only [smul_eq_mul]; ring
  have h := hconv.le_max_of_mem_Icc (x := (k₁ : ℝ)) (y := k₂) (z := k)
    (Set.mem_Ici.2 (by positivity)) (Set.mem_Ici.2 (by positivity)) ⟨by exact_mod_cast hk₁, by exact_mod_cast hk₂⟩
  have e₁ := ok_sound h₁
  have e₂ := ok_sound h₂
  rcases le_max_iff.1 h with h | h <;> linarith

/-! ### The sets of a branch -/

variable {V : Type*} (f : V → V → ℕ) (s : V → Bool)

/-- The rate of the steps from the nodes of `l` in the set `s` to the nodes of `l` outside it. -/
def inner (l : List V) : ℕ :=
  (l.map fun u => (l.map fun v => bif s u && !s v then f u v else 0).sum).sum

/-- The exit rate of the set `s`, when the nodes of `l` are undecided, `k` is the rate of the steps
from the chosen nodes to the excluded ones, `a v` that from the chosen nodes to `v`, and `b v` that
from `v` to the excluded nodes. -/
def out (l : List V) (a b : V → ℕ) (k : ℕ) : ℕ :=
  k + (l.map fun u => bif s u then b u else a u).sum + inner f s l

/-- The sum of `g` over the nodes of `l` in the set `s`. -/
def pick (g : V → ℕ) (l : List V) : ℕ := (l.map fun u => bif s u then g u else 0).sum

theorem inner_cons (u : V) (l : List V) : inner f s (u :: l) =
    (l.map fun v => bif s u then (bif s v then 0 else f u v) else (bif s v then f v u else 0)).sum +
      inner f s l := by
  unfold inner
  simp only [List.map_cons, List.sum_cons, List.sum_map_add]
  have h0 : (bif s u && !s u then f u u else 0) = 0 := by cases s u <;> rfl
  rw [h0, zero_add, ← add_assoc, ← List.sum_map_add]
  congr 2
  refine List.map_congr_left fun v _ => ?_
  cases s u <;> cases s v <;> simp

theorem out_cons (u : V) (l : List V) (a b : V → ℕ) (k : ℕ) : out f s (u :: l) a b k =
    bif s u then out f s l (fun v => a v + f u v) b (k + b u)
      else out f s l a (fun v => b v + f v u) (k + a u) := by
  unfold out
  rw [inner_cons]
  cases hu : s u
  · simp only [List.map_cons, List.sum_cons, hu, Bool.cond_false]
    have : (l.map fun v => bif s v then b v + f v u else a v).sum =
        (l.map fun v => bif s v then b v else a v).sum +
          (l.map fun v => bif s v then f v u else 0).sum := by
      rw [← List.sum_map_add]
      exact congrArg _ (List.map_congr_left fun v _ => by cases s v <;> simp)
    omega
  · simp only [List.map_cons, List.sum_cons, hu, Bool.cond_true]
    have : (l.map fun v => bif s v then b v else a v + f u v).sum =
        (l.map fun v => bif s v then b v else a v).sum +
          (l.map fun v => bif s v then 0 else f u v).sum := by
      rw [← List.sum_map_add]
      exact congrArg _ (List.map_congr_left fun v _ => by cases s v <;> simp)
    omega

theorem lo_eq (a b : V → ℕ) (l : List V) (k : ℕ) :
    lo (l.map a) (l.map b) k = k + (l.map fun u => min (a u) (b u)).sum := by
  induction l generalizing k with
  | nil => rfl
  | cons u l ih => simp only [List.map_cons, lo, ih, List.sum_cons]; omega

theorem hi_eq (a b : V → ℕ) (l : List V) (k : ℕ) :
    hi (l.map a) (l.map b) k = k + (l.map fun u => max (a u) (b u)).sum := by
  induction l generalizing k with
  | nil => rfl
  | cons u l ih => simp only [List.map_cons, hi, ih, List.sum_cons]; omega

variable (id d y : V → ℕ)

theorem inner_le_rest (l : List V) : inner f s l ≤ rest (nodes id d y f l) := by
  induction l with
  | nil => exact le_rfl
  | cons u l ih =>
    simp only [nodes, rest, hi_eq]
    rw [inner_cons, add_comm]
    refine add_le_add ih (List.sum_le_sum fun v _ => ?_)
    cases s u <;> cases s v <;> simp

theorem lo_le_out (a b : V → ℕ) (l : List V) (k : ℕ) :
    lo (l.map a) (l.map b) k ≤ out f s l a b k := by
  rw [lo_eq]
  have : (l.map fun u => min (a u) (b u)).sum ≤ (l.map fun u => bif s u then b u else a u).sum :=
    List.sum_le_sum fun v _ => by cases s v <;> simp
  unfold out
  omega

theorem out_le_hi (a b : V → ℕ) (l : List V) (k : ℕ) :
    out f s l a b k ≤ hi (l.map a) (l.map b) k + rest (nodes id d y f l) := by
  rw [hi_eq]
  have h1 : (l.map fun u => bif s u then b u else a u).sum ≤ (l.map fun u => max (a u) (b u)).sum :=
    List.sum_le_sum fun v _ => by cases s v <;> simp
  have h2 := inner_le_rest f s id d y l
  unfold out
  omega

/-- The shares of the chosen nodes exceed `t` times their rates by at most `excess`. -/
theorem pick_le_excess (t : ℕ) (l : List V) (n : ℕ) :
    n + pick s y l ≤ excess t (nodes id d y f l) n + t * pick s d l := by
  induction l generalizing n with
  | nil => simp [pick, nodes, excess]
  | cons u l ih =>
    have h := ih (n + (y u - t * d u))
    simp only [nodes, excess, pick, List.map_cons, List.sum_cons] at h ⊢
    cases s u
    · simp only [Bool.cond_false, zero_add]; omega
    · simp only [Bool.cond_true, mul_add]; omega

/-- The bound of the certificates, for a set with exit rate `k`, visit rate `P` and sum of shares
`Y`. -/
def Bound (C k P Y : ℕ) : Prop :=
  (Y : ℝ) ≤ C * k - 2048 * (k * logb 2 k) + 1024 * ((k + P : ℝ) * logb 2 (k + P))

set_option exponentiation.threshold 2000 in
theorem leaf_sound {C T t g g' : ℕ} {l : List V} {a b : V → ℕ} {k P Y : ℕ}
    (h : leaf C T t g g' (nodes id d y f l) (l.map a) (l.map b) k P Y = true) :
    Bound C (out f s l a b k) (P + pick s d l) (Y + pick s y l) := by
  rw [leaf, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hT, hslope⟩, h₁⟩, h₂⟩ := h
  have e₁ := ok_between h₁ h₂ (lo_le_out f s a b l k) (out_le_hi f s id d y a b l k)
  have e₂ := tangent_le (x := (out f s l a b k + (P + pick s d l : ℕ) : ℝ))
    (Nat.blt_eq ▸ hT) hslope (by positivity)
  have e₃ : ((Y + 1478 * T + pick s y l : ℕ) : ℝ) ≤
      (excess t (nodes id d y f l) (Y + 1478 * T) + t * pick s d l : ℕ) := by
    exact_mod_cast pick_le_excess f s id d y t l (Y + 1478 * T)
  unfold Bound
  push_cast at e₁ e₂ e₃ ⊢
  linarith

/-- The names of the nodes of `l` in the set `s`, in the reverse order, before those of `m`. -/
def names (l : List V) (m : List ℕ) : List ℕ := l.foldl (fun m u => bif s u then id u :: m else m) m

theorem check_sound {C : ℕ} {exc : List (List ℕ)} (cert : Cert) :
    ∀ {l : List V} {a b : V → ℕ} {k P Y : ℕ} {m : List ℕ},
      check C exc cert (nodes id d y f l) (l.map a) (l.map b) k P Y m = true →
      names s id l m ∈ exc ∨ Bound C (out f s l a b k) (P + pick s d l) (Y + pick s y l) := by
  induction cert with
  | l T t g g' =>
    intro l a b k P Y m h
    exact .inr (leaf_sound f s id d y (by simpa only [check] using h))
  | e =>
    intro l a b k P Y m h
    cases l with
    | nil => exact .inl (by simpa [check, nodes, names] using h)
    | cons u l => simp [check, nodes] at h
  | n i o ihi iho =>
    intro l a b k P Y m h
    cases l with
    | nil => simp [check, nodes] at h
    | cons u l =>
      simp only [check, nodes, List.map_cons, Bool.and_eq_true] at h
      obtain ⟨h₁, h₂⟩ := h
      rw [List.zipWith_map, List.zipWith_self] at h₁ h₂
      have e₁ := ihi h₁
      have e₂ := iho h₂
      rw [out_cons]
      simp only [names, pick, List.foldl_cons, List.map_cons, List.sum_cons] at e₁ e₂ ⊢
      cases s u
      · simpa only [Bool.cond_false, zero_add] using e₂
      · simpa only [Bool.cond_true, add_assoc] using e₁

end Rosvall2009.Certificate
