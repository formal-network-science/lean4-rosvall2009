module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.InformationTheory.Coding.KraftMcMillan
public import Mathlib.InformationTheory.Coding.PrefixFree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Binary codes given by the codeword of each name

Kraft's inequality for a family of codewords `w : σ → List Bool`, from Mathlib's inequality for sets
of codewords, and its converse: lengths whose Kraft sum is at most one are the lengths of a
prefix-free code. -/

public section

open Finset

namespace InformationTheory

variable {σ : Type*}

/-- Two messages that begin with codewords of a prefix-free code begin with the same one. -/
theorem eq_of_append_eq_of_prefixFree {w : σ → List Bool} (hw : ∀ a b, w a <+: w b → a = b)
    {a b : σ} {l l' : List Bool} (h : w a ++ l = w b ++ l') : a = b ∧ l = l' := by
  have hab : a = b := by
    rcases List.prefix_or_prefix_of_prefix (List.prefix_append (w a) l)
      (h ▸ List.prefix_append (w b) l') with h' | h'
    · exact hw _ _ h'
    · exact (hw _ _ h').symm
  subst hab
  exact ⟨rfl, List.append_cancel_left h⟩

/-- A prefix-free code with nonempty codewords is uniquely decodable. -/
theorem flatMap_injective_of_prefixFree {w : σ → List Bool} (hw : ∀ a b, w a <+: w b → a = b)
    (ne : ∀ a, w a ≠ []) : Function.Injective fun l : List σ => l.flatMap w := by
  intro l
  induction l with
  | nil =>
    rintro (_ | ⟨b, l'⟩) h
    · rfl
    · simp [ne b] at h
  | cons a l ih =>
    rintro (_ | ⟨b, l'⟩) h
    · simp [ne a] at h
    · simp only [List.flatMap_cons] at h
      obtain ⟨rfl, h'⟩ := eq_of_append_eq_of_prefixFree hw h
      exact congrArg (a :: ·) (ih (a₂ := l') h')

/-- **The Kraft–McMillan inequality** for a family of codewords: when the names can be decoded from
the concatenated codewords, the sum of `2 ^ (-length)` is at most one. -/
theorem sum_one_half_pow_length_le_one [Fintype σ] {w : σ → List Bool}
    (hw : Function.Injective fun l : List σ => l.flatMap w) :
    ∑ s, (1 / 2 : ℝ) ^ (w s).length ≤ 1 := by
  classical
  have inj : Function.Injective w := fun a b h => by
    simpa using hw (a₁ := [a]) (a₂ := [b]) (by simpa using h)
  have dec : IsUniquelyDecodable ((univ.image w : Finset _) : Set (List Bool)) := by
    intro L₁ L₂ h₁ h₂ h
    have lift (L : List (List Bool)) (hL : ∀ x ∈ L, x ∈ ((univ.image w : Finset _) : Set _)) :
        ∃ l : List σ, l.map w = L := by
      have : L ∈ Set.range (List.map w) := by
        rw [Set.range_list_map]
        intro x hx
        simpa using hL x hx
      exact this
    obtain ⟨l₁, rfl⟩ := lift L₁ h₁
    obtain ⟨l₂, rfl⟩ := lift L₂ h₂
    have : l₁ = l₂ := hw (by simpa [List.flatMap] using h)
    rw [this]
  have h := dec.finsetSum_one_div_card_pow_length_le_one
  rw [sum_image fun a _ b _ h => inj h] at h
  simpa using h

/-- Kraft's inequality for a prefix-free family of codewords. -/
theorem sum_one_half_pow_length_le_one_of_prefixFree [Fintype σ] {w : σ → List Bool}
    (hw : ∀ a b, w a <+: w b → a = b) : ∑ s, (1 / 2 : ℝ) ^ (w s).length ≤ 1 := by
  by_cases h : ∀ a, w a ≠ []
  · exact sum_one_half_pow_length_le_one (flatMap_injective_of_prefixFree hw h)
  · push Not at h
    obtain ⟨a, ha⟩ := h
    have h1 : ∀ b, b = a := fun b => (hw a b (ha ▸ List.nil_prefix)).symm
    have : (univ : Finset σ) = {a} := by ext b; simp [h1 b]
    simp [this, ha]

/-- The words of length `n` with the prefix `u`: there are at most `2 ^ (n - |u|)`. -/
private theorem card_filter_prefix_le (u : List Bool) (n : ℕ) :
    #{v : List.Vector Bool n | u <+: v.toList} ≤ 2 ^ (n - u.length) := by
  classical
  have : #{v : List.Vector Bool n | u <+: v.toList} ≤
      #(univ : Finset (List.Vector Bool (n - u.length))) := by
    refine card_le_card_of_injOn (fun v => ⟨v.toList.drop u.length, by simp⟩) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
    intro v hv v' hv' h
    obtain ⟨t, ht⟩ := (mem_filter.1 hv).2
    obtain ⟨t', ht'⟩ := (mem_filter.1 hv').2
    have h := congrArg List.Vector.toList h
    simp only [List.Vector.toList_mk, ← ht, ← ht', List.drop_left] at h
    exact List.Vector.toList_injective (by rw [← ht, ← ht', h])
  simpa using this

/-- **Kraft's theorem**, the converse: lengths whose Kraft sum is at most one are the lengths of a
prefix-free code. Proof: the codewords are chosen by increasing length; the earlier ones are prefixes
of less than all the words of the next length. -/
theorem exists_prefixFree_of_sum_le_one [Fintype σ] (n : σ → ℕ)
    (h : ∑ s, (1 / 2 : ℝ) ^ n s ≤ 1) :
    ∃ w : σ → List Bool, (∀ s, (w s).length = n s) ∧ ∀ a b, w a <+: w b → a = b := by
  classical
  suffices H : ∀ S : Finset σ, ∑ s ∈ S, (1 / 2 : ℝ) ^ n s ≤ 1 → ∃ w : σ → List Bool,
      (∀ s ∈ S, (w s).length = n s) ∧ ∀ a ∈ S, ∀ b ∈ S, w a <+: w b → a = b by
    obtain ⟨w, h1, h2⟩ := H univ h
    exact ⟨w, fun s => h1 s (mem_univ s), fun a b => h2 a (mem_univ a) b (mem_univ b)⟩
  intro S
  refine Finset.induction_on_max_value n S (fun _ => ⟨fun _ => [], by simp, by simp⟩) ?_
  · intro a S ha hmax ih hS
    rw [sum_insert ha] at hS
    have hpos : (0 : ℝ) < (1 / 2) ^ n a := by positivity
    obtain ⟨w, hw, hp⟩ := ih (by linarith)
    -- some word of length `n a` has no earlier codeword as a prefix
    obtain ⟨v, hv⟩ : ∃ v : List.Vector Bool (n a), ∀ s ∈ S, ¬ w s <+: v.toList := by
      by_contra hcon
      push Not at hcon
      have hcard : (univ : Finset (List.Vector Bool (n a))) ⊆
          S.biUnion fun s => {v : List.Vector Bool (n a) | w s <+: v.toList} := by
        intro v _
        obtain ⟨s, hs, h⟩ := hcon v
        simp only [mem_biUnion, mem_filter, mem_univ, true_and]
        exact ⟨s, hs, h⟩
      have h1 : 2 ^ n a ≤ ∑ s ∈ S, 2 ^ (n a - n s) := by
        calc 2 ^ n a = #(univ : Finset (List.Vector Bool (n a))) := by simp
          _ ≤ _ := card_le_card hcard
          _ ≤ _ := card_biUnion_le
          _ ≤ _ := sum_le_sum fun s hs => by simpa [hw s hs] using card_filter_prefix_le (w s) (n a)
      have h2 : (2 : ℝ) ^ n a ≤ 2 ^ n a * ∑ s ∈ S, (1 / 2 : ℝ) ^ n s := by
        calc (2 : ℝ) ^ n a ≤ ∑ s ∈ S, 2 ^ (n a - n s) := by exact_mod_cast h1
          _ = _ := by
            rw [mul_sum]
            refine sum_congr rfl fun s hs => ?_
            rw [pow_sub₀ _ two_ne_zero (hmax s hs), one_div, inv_pow]
      have h3 : (0 : ℝ) < 2 ^ n a := by positivity
      have : 1 ≤ ∑ s ∈ S, (1 / 2 : ℝ) ^ n s := le_of_mul_le_mul_left (by linarith) h3
      linarith
    refine ⟨Function.update w a v.toList, fun s hs => ?_, fun s hs t ht h => ?_⟩
    · rcases mem_insert.1 hs with rfl | hs
      · simp
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hs ha), hw s hs]
    · by_cases h1 : s = a <;> by_cases h2 : t = a
      · rw [h1, h2]
      · have ht := mem_of_mem_insert_of_ne ht h2
        rw [h1, Function.update_self, Function.update_of_ne h2] at h
        have hl := h.length_le
        rw [hw t ht, List.Vector.toList_length] at hl
        have := h.eq_of_length (by
          rw [hw t ht, List.Vector.toList_length]; exact hl.antisymm (hmax t ht))
        exact absurd (this ▸ List.prefix_rfl) (hv t ht)
      · have hs := mem_of_mem_insert_of_ne hs h1
        rw [h2, Function.update_self, Function.update_of_ne h1] at h
        exact absurd h (hv s hs)
      · rw [Function.update_of_ne h1, Function.update_of_ne h2] at h
        exact hp s (mem_of_mem_insert_of_ne hs h1) t (mem_of_mem_insert_of_ne ht h2) h

end InformationTheory
