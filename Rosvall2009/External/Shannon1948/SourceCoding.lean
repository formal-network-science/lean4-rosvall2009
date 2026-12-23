module

public import Rosvall2009.Basic.Coding
public import Rosvall2009.Basic.MulLogb

/-! # Shannon 1948: the noiseless coding of a random variable, symbol by symbol

C. E. Shannon, *A mathematical theory of communication*, Bell Syst. Tech. J. 27 (1948), 379-423,
Section 9. The mean length of the codewords that describe the states of a random variable is at
least its entropy, and some code comes within one bit of it. The proof of the bound is the textbook
one for symbol codes, with Kraft's inequality and Gibbs' inequality. Shannon's own proof of the
converse, for his Theorem 9, compares the entropies of a source and of the input of a channel. The
code within one bit has codewords of the lengths `⌈-log₂ p⌉`, as in his second proof of that
theorem, and Kraft's converse gives the code. -/

public section

open Finset Real

namespace External.Shannon1948

variable {σ : Type*} [Fintype σ]

/-- A lower bound of the mean length of a code whose lengths satisfy Kraft's inequality
(`sec3:shannon`), for weights `p` of any sum `S`: `S log₂ S - ∑ p log₂ p`, which is `S` times the
entropy of `p / S`. -/
theorem mul_logb_sub_le_sum_mul_length {p : σ → ℝ} (nonneg : ∀ s, 0 ≤ p s) {n : σ → ℕ}
    (kraft : ∑ s, (1 / 2 : ℝ) ^ n s ≤ 1) :
    (∑ s, p s) * logb 2 (∑ s, p s) - ∑ s, p s * logb 2 (p s) ≤ ∑ s, p s * n s := by
  set S := ∑ s, p s with hS
  rcases (sum_nonneg fun s _ => nonneg s : 0 ≤ ∑ s, p s).eq_or_lt with h | h
  · have h0 : ∀ s, p s = 0 := fun s => (sum_eq_zero_iff_of_nonneg fun s _ => nonneg s).1 h.symm s
      (mem_univ s)
    simp [hS, h0]
  · have g := sum_mul_logb_le_sum_mul_logb_self (s := univ) (p := p)
      (r := fun s => S * (1 / 2) ^ n s) (fun s _ => nonneg s) (fun s _ => by positivity)
      (fun s _ h0 => absurd h0 (by positivity))
      (by rw [← mul_sum]; exact mul_le_of_le_one_right h.le kraft)
    have e : ∑ s, p s * logb 2 (S * (1 / 2) ^ n s) = S * logb 2 S - ∑ s, p s * n s := by
      rw [hS, sum_mul, ← sum_sub_distrib, ← hS]
      refine sum_congr rfl fun s _ => ?_
      rw [logb_mul h.ne' (by positivity), logb_pow, one_div, logb_inv, logb_self_eq_one one_lt_two]
      ring
    linarith

/-- **Shannon's source coding theorem** for symbol codes (`sec3:shannon`): the mean length of the
codewords is at least the entropy, for every uniquely decodable code. -/
theorem entropy_le_sum_mul_length {p : σ → ℝ} (nonneg : ∀ s, 0 ≤ p s) (sum_eq : ∑ s, p s = 1)
    {w : σ → List Bool} (hw : Function.Injective fun l : List σ => l.flatMap w) :
    -∑ s, p s * logb 2 (p s) ≤ ∑ s, p s * (w s).length := by
  have h := mul_logb_sub_le_sum_mul_length nonneg
    (InformationTheory.sum_one_half_pow_length_le_one hw)
  rw [sum_eq, logb_one, mul_zero, zero_sub] at h
  exact h

/-- A prefix-free code that exceeds the lower bound by at most one bit per codeword
(`sec3:shannon`), for weights of sum `S`. The codewords have the lengths `⌈log₂ (S / p)⌉` for the
names of positive weight. When these use up Kraft's sum and other names are left, one of them grows
by one bit to make room. -/
theorem exists_sum_mul_length_le {p : σ → ℝ} (nonneg : ∀ s, 0 ≤ p s) :
    ∃ w : σ → List Bool, (∀ a b, w a <+: w b → a = b) ∧ ∑ s, p s * (w s).length ≤
      (∑ s, p s) * logb 2 (∑ s, p s) - ∑ s, p s * logb 2 (p s) + ∑ s, p s := by
  classical
  suffices H : ∃ n : σ → ℕ, ∑ s, (1 / 2 : ℝ) ^ n s ≤ 1 ∧ ∑ s, p s * n s ≤
      (∑ s, p s) * logb 2 (∑ s, p s) - ∑ s, p s * logb 2 (p s) + ∑ s, p s by
    obtain ⟨n, h1, h2⟩ := H
    obtain ⟨w, hw, hp⟩ := InformationTheory.exists_prefixFree_of_sum_le_one n h1
    exact ⟨w, hp, by simpa only [hw] using h2⟩
  set S := ∑ s, p s with hS
  -- room for the names of weight zero: a large common length
  have room {m : σ → ℕ} (hm : ∑ s with 0 < p s, (1 / 2 : ℝ) ^ m s < 1) :
      ∃ n : σ → ℕ, ∑ s, (1 / 2 : ℝ) ^ n s ≤ 1 ∧ ∑ s, p s * n s = ∑ s, p s * m s := by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (y := (1 / 2 : ℝ))
      (div_pos (sub_pos.2 hm) (by positivity : (0 : ℝ) < Fintype.card σ + 1)) (by norm_num)
    refine ⟨fun s => if 0 < p s then m s else N, ?_, sum_congr rfl fun s _ => ?_⟩
    · rw [← sum_filter_add_sum_filter_not univ (fun s => 0 < p s)]
      have h1 : ∑ s with 0 < p s, (1 / 2 : ℝ) ^ (if 0 < p s then m s else N) =
          ∑ s with 0 < p s, (1 / 2 : ℝ) ^ m s :=
        sum_congr rfl fun s hs => by rw [ite_eq_left (mem_filter.1 hs).2]
      have h2 : ∑ s with ¬ 0 < p s, (1 / 2 : ℝ) ^ (if 0 < p s then m s else N) =
          #{s | ¬ 0 < p s} * (1 / 2 : ℝ) ^ N := by
        rw [sum_congr rfl fun s hs => by rw [ite_eq_right (mem_filter.1 hs).2], sum_const, nsmul_eq_mul]
      have h3 : (#{s | ¬ 0 < p s} : ℝ) ≤ Fintype.card σ + 1 := by
        have : #{s | ¬ 0 < p s} ≤ Fintype.card σ := card_le_univ _
        exact_mod_cast this.trans (Nat.le_succ _)
      have h4 := (lt_div_iff₀ (by positivity)).1 hN
      have h5 : (0 : ℝ) < (1 / 2) ^ N := by positivity
      rw [h1, h2]
      nlinarith
    · by_cases h : 0 < p s
      · simp only [h, ite_true]
      · rw [le_antisymm (not_lt.1 h) (nonneg s), zero_mul, zero_mul]
  rcases (sum_nonneg fun s _ => nonneg s : 0 ≤ ∑ s, p s).eq_or_lt with h | hpos
  · have h0 : ∀ s, p s = 0 := fun s => (sum_eq_zero_iff_of_nonneg fun s _ => nonneg s).1 h.symm s
      (mem_univ s)
    obtain ⟨n, h1, h2⟩ := room (m := fun _ => 0) (by simp [h0])
    exact ⟨n, h1, by simp [h0, hS]⟩
  -- the lengths of the names of positive weight
  set l : σ → ℕ := fun s => ⌈logb 2 (S / p s)⌉₊ with hl
  have hpS (s : σ) : p s ≤ S := single_le_sum (f := p) (fun s _ => nonneg s) (mem_univ s)
  have hlog {s : σ} (hs : 0 < p s) : logb 2 (S / p s) = logb 2 S - logb 2 (p s) :=
    logb_div hpos.ne' hs.ne'
  have hle {s : σ} (hs : 0 < p s) : (1 / 2 : ℝ) ^ l s ≤ p s / S := by
    have h1 : logb 2 (S / p s) ≤ l s := Nat.le_ceil _
    rw [logb_le_iff_le_rpow one_lt_two (by positivity), rpow_natCast] at h1
    rw [one_div, inv_pow, inv_le_comm₀ (by positivity) (by positivity), inv_div]
    exact h1
  have hsum : ∑ s with 0 < p s, p s / S = 1 := by
    rw [← sum_div, sum_filter_of_ne fun s _ h => (nonneg s).lt_of_ne' h, ← hS, div_self hpos.ne']
  have hK : ∑ s with 0 < p s, (1 / 2 : ℝ) ^ l s ≤ 1 :=
    (sum_le_sum fun s hs => hle (mem_filter.1 hs).2).trans hsum.le
  have hH : S * logb 2 S - ∑ s, p s * logb 2 (p s) = ∑ s, p s * (logb 2 S - logb 2 (p s)) := by
    rw [hS, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun s _ => by ring
  have hcost : ∑ s, p s * l s ≤ S * logb 2 S - ∑ s, p s * logb 2 (p s) + S := by
    rw [hH, hS, ← sum_add_distrib, ← hS]
    refine sum_le_sum fun s _ => ?_
    rcases (nonneg s).eq_or_lt with h | h
    · simp [← h]
    · have h1 : (l s : ℝ) < logb 2 (S / p s) + 1 :=
        Nat.ceil_lt_add_one (logb_nonneg one_lt_two ((one_le_div h).2 (hpS s)))
      rw [hlog h] at h1
      nlinarith
  by_cases hall : ∀ s, 0 < p s
  · refine ⟨l, ?_, hcost⟩
    rwa [filter_true_of_mem fun s _ => hall s] at hK
  rcases hK.lt_or_eq with hK | hK
  · obtain ⟨n, h1, h2⟩ := room hK
    exact ⟨n, h1, h2 ▸ hcost⟩
  · -- every codeword has the length `log₂ (S / p)` exactly; the one of `t` grows by one bit
    have heq := (sum_eq_sum_iff_of_le fun s hs => hle (mem_filter.1 hs).2).1 (hK.trans hsum.symm)
    have hlen {s : σ} (hs : 0 < p s) : (l s : ℝ) = logb 2 S - logb 2 (p s) := by
      have := congrArg (logb 2) (heq s (by simpa using hs))
      rw [logb_pow, one_div, logb_inv, logb_self_eq_one one_lt_two, logb_div hs.ne' hpos.ne'] at this
      linarith
    obtain ⟨t, -, ht⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ : σ => (0 : ℝ)) (g := p)
      (by simpa using hpos)
    obtain ⟨n, h1, h2⟩ := room (m := Function.update l t (l t + 1)) (by
      refine lt_of_lt_of_eq ?_ hK
      refine sum_lt_sum (fun s _ => ?_) ⟨t, by simpa using ht, ?_⟩
      · by_cases h : s = t
        · subst h
          rw [Function.update_self]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)
        · rw [Function.update_of_ne h]
      · rw [Function.update_self]
        exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self _))
    refine ⟨n, h1, ?_⟩
    rw [h2, hH]
    have e : ∑ s, p s * (Function.update l t (l t + 1) s : ℕ) = ∑ s, p s * l s + p t := by
      rw [← add_sum_erase _ _ (mem_univ t), ← add_sum_erase _ (fun s => p s * (l s : ℝ)) (mem_univ t),
        Function.update_self, sum_congr rfl fun s hs => by
          rw [Function.update_of_ne (ne_of_mem_erase hs)]]
      push_cast
      ring
    have e' : ∑ s, p s * (l s : ℝ) = ∑ s, p s * (logb 2 S - logb 2 (p s)) := by
      refine sum_congr rfl fun s _ => ?_
      rcases (nonneg s).eq_or_lt with h | h
      · rw [← h, zero_mul, zero_mul]
      · rw [hlen h]
    rw [e, e']
    linarith [hpS t]

end External.Shannon1948
