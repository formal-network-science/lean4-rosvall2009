module

public import Rosvall2009.Basic.Coding
public import Rosvall2009.Defs

/-! # Prefix-free codes and their decoding

Section 2 of the paper: concatenated codewords of a prefix-free code can be decoded
(`flatMap_injective`), and so can the two-level description of a walk (`describe_injective`). -/

public section

namespace Rosvall2009

open Finset

variable {V ι σ : Type*}

theorem IsPrefixCode.injective {w : σ → List Bool} (hw : IsPrefixCode w) : Function.Injective w :=
  fun a b h => hw a b (h ▸ List.prefix_rfl)

/-- Two messages that begin with codewords of a prefix-free code begin with the same one. -/
theorem IsPrefixCode.eq_of_append_eq {w : σ → List Bool} (hw : IsPrefixCode w) {a b : σ}
    {l l' : List Bool} (h : w a ++ l = w b ++ l') : a = b ∧ l = l' :=
  InformationTheory.eq_of_append_eq_of_prefixFree hw h

/-- In a prefix-free code with two names, no codeword is empty. -/
theorem IsPrefixCode.ne_nil {w : σ → List Bool} (hw : IsPrefixCode w) {a b : σ} (hab : a ≠ b) :
    w a ≠ [] := fun h => hab (hw a b (h ▸ List.nil_prefix))

/-- **Section 2** (`sec2:prefix-free`): codewords of a prefix-free code, none of them empty, can be
sent concatenated without punctuation and still be unambiguously decoded. -/
theorem flatMap_injective {w : σ → List Bool} (hw : IsPrefixCode w) (ne : ∀ a, w a ≠ []) :
    Function.Injective fun l : List σ => l.flatMap w :=
  InformationTheory.flatMap_injective_of_prefixFree hw ne

/-- **Section 2** (`sec2:decode`): the receiver decodes the two-level description of a walk, when
the index codebook and each module codebook are prefix-free. -/
theorem describe_injective [DecidableEq ι] {c : V → ι} {index : ι → List Bool}
    {book : (i : ι) → ModuleName c i → List Bool} (hindex : IsPrefixCode index)
    (hbook : ∀ i, IsPrefixCode (book i)) : Function.Injective (describe c index book) := by
  -- a codeword of a node, `book (c α) (some α)`, determines the node inside a known module
  have node {i : ι} {α β : V} (hα : c α = i) (hβ : c β = i) {l l' : List Bool}
      (h : book i (some ⟨α, hα⟩) ++ l = book i (some ⟨β, hβ⟩) ++ l') : α = β ∧ l = l' := by
    obtain ⟨h1, h2⟩ := (hbook i).eq_of_append_eq h
    exact ⟨congrArg Subtype.val (Option.some.inj h1), h2⟩
  have cast {i : ι} {α : V} (h : c α = i) :
      book (c α) (some ⟨α, rfl⟩) = book i (some ⟨α, h⟩) := by subst h; rfl
  have ne (α : V) : book (c α) (some ⟨α, rfl⟩) ≠ [] := (hbook _).ne_nil (b := none) (by simp)
  have step : ∀ (l : List V) (α : V) (l' : List V),
      describeFrom c index book α l = describeFrom c index book α l' → l = l' := by
    intro l
    induction l with
    | nil =>
      rintro α (_ | ⟨β, l'⟩) h
      · rfl
      · simp [describeFrom, ne β] at h
    | cons β l ih =>
      rintro α (_ | ⟨γ, l'⟩) h
      · simp [describeFrom, ne β] at h
      · simp only [describeFrom, List.append_assoc] at h
        by_cases hβ : c β = c α <;> by_cases hγ : c γ = c α
        · simp only [hβ, hγ, ite_true, List.nil_append] at h
          rw [cast hβ, cast hγ] at h
          obtain ⟨rfl, h⟩ := node hβ hγ h
          rw [ih _ _ h]
        · simp only [hβ, hγ, ite_true, ite_false, List.nil_append, List.append_assoc] at h
          rw [cast hβ] at h
          simpa using ((hbook _).eq_of_append_eq h).1
        · simp only [hβ, hγ, ite_true, ite_false, List.nil_append, List.append_assoc] at h
          rw [cast hγ] at h
          simpa using ((hbook _).eq_of_append_eq h).1
        · simp only [hβ, hγ, ite_false, List.append_assoc] at h
          have h := List.append_cancel_left h
          obtain ⟨hi, h⟩ := hindex.eq_of_append_eq h
          rw [cast hi] at h
          obtain ⟨rfl, h⟩ := node hi rfl h
          rw [ih _ _ h]
  rintro (_ | ⟨α, l⟩) (_ | ⟨β, l'⟩) h
  · rfl
  · simp [describe, ne β] at h
  · simp [describe, ne α] at h
  · simp only [describe, List.append_assoc] at h
    obtain ⟨hi, h⟩ := hindex.eq_of_append_eq h
    rw [cast hi] at h
    obtain ⟨rfl, h⟩ := node hi rfl h
    rw [step _ _ _ h]

end Rosvall2009
