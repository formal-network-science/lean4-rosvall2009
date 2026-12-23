module

public import Mathlib.Data.Multiset.Sort
public import Mathlib.Logic.Relation
public import Rosvall2009.Basic.Coding

/-! # Huffman 1952: optimal prefix-free codes

D. A. Huffman, *A method for the construction of minimum-redundancy codes*, Proc. IRE 40 (1952),
1098-1101. The construction joins the two least probable messages into one again and again. It gives a
code of least mean length among all uniquely decodable codes (`huffman_optimal`).

As in Huffman's paper, the proof says that in an optimal code the two least probable messages can be
taken to have the two longest codewords, of equal length (`exists_shorter`), so that joining them
shortens the code by their weight. Here it is a statement on lengths that satisfy Kraft's
inequality: a multiset of pairs `(weight, length)`. -/

@[expose] public section

open Multiset

namespace External.Huffman1952

/-- The mean length: the sum of `weight * length`. -/
noncomputable def cost (M : Multiset (ℝ × ℕ)) : ℝ := (M.map fun a => a.1 * (a.2 : ℝ)).sum

/-- The Kraft sum of the lengths. -/
noncomputable def kraft (M : Multiset (ℝ × ℕ)) : ℝ := (M.map fun a => (1 / 2 : ℝ) ^ a.2).sum

theorem cost_cons (a : ℝ × ℕ) (M : Multiset (ℝ × ℕ)) : cost (a ::ₘ M) = a.1 * (a.2 : ℝ) + cost M := by
  simp [cost]

theorem kraft_cons (a : ℝ × ℕ) (M : Multiset (ℝ × ℕ)) :
    kraft (a ::ₘ M) = (1 / 2) ^ a.2 + kraft M := by
  simp [kraft]

/-- The least weight can be given the greatest length, by an exchange that does not increase the mean
length and keeps the Kraft sum. -/
theorem exists_exchange (p : ℝ) (l : ℕ) (M : Multiset (ℝ × ℕ)) (hp : ∀ a ∈ M, p ≤ a.1) :
    ∃ (l' : ℕ) (M' : Multiset (ℝ × ℕ)), M'.map Prod.fst = M.map Prod.fst ∧
      kraft ((p, l') ::ₘ M') = kraft ((p, l) ::ₘ M) ∧
      cost ((p, l') ::ₘ M') ≤ cost ((p, l) ::ₘ M) ∧ (∀ a ∈ M', a.2 ≤ l') ∧
      ∀ n, l ≤ n → (∀ a ∈ M, a.2 ≤ n) → l' ≤ n := by
  rcases M.empty_or_exists_mem with rfl | ⟨a₀, ha₀⟩
  · exact ⟨l, 0, by simp +contextual⟩
  · obtain ⟨a, ha, hmax⟩ := Multiset.exists_max_image Prod.snd (s := M) (by rintro rfl; simp at ha₀)
    rcases le_total a.2 l with h | h
    · exact ⟨l, M, rfl, rfl, le_rfl, fun b hb => (hmax b hb).trans h, fun n hn _ => hn⟩
    · obtain ⟨N, rfl⟩ := Multiset.exists_cons_of_mem ha
      refine ⟨a.2, (a.1, l) ::ₘ N, by simp, by simp only [kraft_cons]; ring, ?_, ?_,
        fun n _ hn => hn a (Multiset.mem_cons_self _ _)⟩
      · simp only [cost_cons]
        have h1 : p ≤ a.1 := hp a ha
        have h2 : (l : ℝ) ≤ a.2 := by exact_mod_cast h
        nlinarith
      · intro b hb
        rcases Multiset.mem_cons.1 hb with rfl | hb
        · exact h
        · exact hmax b (Multiset.mem_cons_of_mem hb)

theorem cost_nonneg {M : Multiset (ℝ × ℕ)} (h : ∀ p ∈ M.map Prod.fst, 0 ≤ p) : 0 ≤ cost M := by
  refine Multiset.sum_nonneg (s := M.map fun a => a.1 * (a.2 : ℝ)) fun x hx => ?_
  obtain ⟨a, ha, rfl⟩ := mem_map.1 hx
  exact mul_nonneg (h _ (mem_map_of_mem _ ha)) (Nat.cast_nonneg _)

/-- When all the lengths of `M` are at most `l` and the Kraft sum of `M` with one more length `l` is
less than one, there is room for two more lengths `l`: the Kraft sum is a multiple of
`2 ^ (-l)`. -/
theorem kraft_add_two_mul_le {M : Multiset (ℝ × ℕ)} {l : ℕ} (hl : ∀ a ∈ M, a.2 ≤ l)
    (h : kraft M + (1 / 2) ^ l < 1) : kraft M + 2 * (1 / 2) ^ l ≤ 1 := by
  have e : kraft M * 2 ^ l = ((M.map fun a => 2 ^ (l - a.2)).sum : ℕ) := by
    rw [kraft, ← Multiset.sum_map_mul_right, Nat.cast_multiset_sum, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun a ha => ?_)
    rw [Function.comp_apply, Nat.cast_pow, Nat.cast_ofNat, pow_sub₀ _ two_ne_zero (hl a ha), one_div,
      inv_pow, mul_comm]
  set K := (M.map fun a => 2 ^ (l - a.2)).sum
  have h2 : (0 : ℝ) < 2 ^ l := by positivity
  have hinv : (1 / 2 : ℝ) ^ l * 2 ^ l = 1 := by rw [← mul_pow]; norm_num
  have h1 : (K : ℝ) + 1 < 2 ^ l := by
    have := mul_lt_mul_of_pos_right h h2
    rw [add_mul, e, hinv, one_mul] at this
    exact this
  have h3 : (K : ℝ) + 2 ≤ 2 ^ l := by
    have : K + 1 < 2 ^ l := by exact_mod_cast h1
    exact_mod_cast this
  refine le_of_mul_le_mul_right ?_ h2
  rw [add_mul, e, mul_assoc, hinv, one_mul, mul_one]
  exact h3

/-- **Huffman's reduction.** For lengths that satisfy Kraft's inequality, with `p₁` and `p₂` the two
least weights, there are lengths for the weights with `p₁` and `p₂` joined into one that satisfy
Kraft's inequality too and whose mean is smaller by at least `p₁ + p₂`. -/
theorem exists_shorter {p₁ p₂ : ℝ} {R : Multiset ℝ} (h0 : 0 ≤ p₁) (h12 : p₁ ≤ p₂)
    (hR : ∀ p ∈ R, p₂ ≤ p) {M : Multiset (ℝ × ℕ)} (hM : M.map Prod.fst = p₁ ::ₘ p₂ ::ₘ R)
    (hk : kraft M ≤ 1) : ∃ M' : Multiset (ℝ × ℕ), M'.map Prod.fst = (p₁ + p₂) ::ₘ R ∧
      kraft M' ≤ 1 ∧ cost M' + (p₁ + p₂) ≤ cost M := by
  classical
  -- the least weight `p₁` takes the greatest length
  obtain ⟨⟨_, l₁⟩, hl₁, rfl, hN⟩ := (Multiset.map_eq_cons _ _ _ _).2 hM
  rw [← Multiset.cons_erase hl₁] at hk ⊢
  set N := M.erase (_, l₁)
  obtain ⟨a, N', hN', hk', hc', ha, -⟩ := exists_exchange _ l₁ N fun x hx => by
    have : x.1 ∈ N.map Prod.fst := Multiset.mem_map_of_mem _ hx
    rw [hN, Multiset.mem_cons] at this
    rcases this with h | h
    · exact h12.trans h.ge
    · exact h12.trans (hR _ h)
  -- the next one takes the greatest length of the others
  rw [hN] at hN'
  obtain ⟨⟨_, l₂⟩, hl₂, rfl, hQ⟩ := (Multiset.map_eq_cons _ _ _ _).2 hN'
  rw [← Multiset.cons_erase hl₂] at hk' hc' ha
  set Q := N'.erase (_, l₂)
  obtain ⟨b, Q', hQ', hk'', hc'', hb, hba⟩ := exists_exchange _ l₂ Q fun x hx => by
    have : x.1 ∈ Q.map Prod.fst := Multiset.mem_map_of_mem _ hx
    rw [hQ] at this
    exact hR _ this
  have hba : b ≤ a := hba a (ha _ (Multiset.mem_cons_self _ _)) fun x hx =>
    ha x (Multiset.mem_cons_of_mem hx)
  simp only [kraft_cons, cost_cons] at hk hk' hk'' hc' hc'' ⊢
  have hpos : (0 : ℝ) < (1 / 2) ^ a := by positivity
  have room := kraft_add_two_mul_le hb (by linarith)
  have hb0 : b ≠ 0 := by
    rintro rfl
    have : 0 ≤ kraft Q' := Multiset.sum_nonneg fun x hx => by
      obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx
      positivity
    norm_num at room
    linarith
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb0
  refine ⟨(_, b) ::ₘ Q', by rw [Multiset.map_cons, hQ', hQ], ?_, ?_⟩
  · rw [kraft_cons]
    rw [Nat.succ_eq_add_one, pow_succ] at room
    linarith
  · rw [cost_cons]
    have h1 : ((b.succ : ℕ) : ℝ) ≤ a := by exact_mod_cast hba
    push_cast at h1 hc'' ⊢
    nlinarith

end External.Huffman1952
