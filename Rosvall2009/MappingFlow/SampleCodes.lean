module

public import Rosvall2009.MappingFlow.SampleOptimal

/-! # The walk and the codebooks of Figs. 1 and 2

The descriptions of the walk of Fig. 1 with the printed codewords, and the mean lengths of Fig. 2
for one module, for the four modules and for one module per node. The codewords are those that the
figures print. -/

@[expose] public section

namespace Rosvall2009

open Finset Certificate

/-! ### Figure 1 -/

theorem sampleWalk_isChain :
    sampleWalk.IsChain fun α β => sampleWeight α β ≠ 0 := by decide +kernel

theorem isPrefixCode_oneLevelWords : IsPrefixCode fun α => bits (oneLevelWords α) := by
  unfold IsPrefixCode; decide +kernel

/-- **Figure 1** (`fig1`): the walk visits `71` nodes along links, in `70` steps. The codebook of
(b) is prefix-free, and describes the walk with the `314` bits of (b). The codebooks of (c) describe
it with the `243` bits of (c), and give each node a shorter codeword. -/
theorem figure1 :
    sampleWalk.length = 71 ∧ sampleWalk.IsChain (fun α β => sampleNetwork α β ≠ 0) ∧
    IsPrefixCode (fun α => bits (oneLevelWords α)) ∧
    (sampleWalk.flatMap fun α => bits (oneLevelWords α)) = bits oneLevelBits ∧
    (bits oneLevelBits).length = 314 ∧
    describe sampleModules (fun i => bits (indexWords i)) (moduleBooks exitWords nodeWords)
      sampleWalk = bits twoLevelBits ∧
    (bits twoLevelBits).length = 243 ∧
    ∀ α, (bits (nodeWords α)).length < (bits (oneLevelWords α)).length := by
  refine ⟨by decide +kernel, ?_, isPrefixCode_oneLevelWords, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  simpa only [sampleNetwork_eq, ne_eq, Nat.cast_eq_zero] using sampleWalk_isChain

/-- Another sequence of nodes that the codebooks of Fig. 1(c) describe with the bits of (c). It does
not follow the links of the network. -/
def otherWalk : List (Fin 25) :=
  [5, 4, 1, 7, 8, 7, 1, 2, 3, 6, 2, 6, 9, 12, 13, 16, 12, 13, 12, 16, 20, 16, 13, 12, 16, 12, 16,
   17, 16, 20, 22, 20, 16, 13, 12, 9, 14, 10, 3, 6, 9, 6, 3, 6, 9, 6, 9, 2, 9, 2, 1, 7, 1, 2, 9,
   6, 3, 2, 9, 12, 6, 3, 10, 14, 9, 14, 11, 14, 18, 23, 24]

/-- The green and the blue module codebook of Fig. 1(c), as printed, are not prefix-free
(`fig1:prefix`): the codeword `000` of the node `13` starts the codeword `0001` of the exit from the
green module, and the codeword `00` of the node `18` starts the codeword `000` of the exit from the
blue module. The `243` bits also describe another sequence of nodes. -/
theorem figure1_ambiguous :
    ¬ IsPrefixCode (moduleBooks exitWords nodeWords 2) ∧
    ¬ IsPrefixCode (moduleBooks exitWords nodeWords 3) ∧
    ∃ walk ≠ sampleWalk, describe sampleModules (fun i => bits (indexWords i))
      (moduleBooks exitWords nodeWords) walk = bits twoLevelBits := by
  refine ⟨fun h => ?_, fun h => ?_, otherWalk, by decide +kernel, by decide +kernel⟩
  · have := h (some ⟨13, by decide +kernel⟩) none (by decide +kernel)
    simp at this
  · have := h (some ⟨18, by decide +kernel⟩) none (by decide +kernel)
    simp at this

/-! ### Figure 2 -/

/-- The codebooks of **Figure 2** are prefix-free (`fig2:prefix`), and their codewords have the
lengths of those of Fig. 1: the codebook of the top, for one module, those of Fig. 1(b), and the
codebooks of the bottom, for the four modules, those of Fig. 1(c). -/
theorem figure2_codebooks :
    IsPrefixCode (fun α => bits (oneLevelWords₂ α)) ∧
    (∀ α, (bits (oneLevelWords₂ α)).length = (bits (oneLevelWords α)).length) ∧
    IsPrefixCode (fun i => bits (indexWords i)) ∧
    (∀ i, IsPrefixCode (moduleBooks exitWords nodeWords₂ i)) ∧
    ∀ α, (bits (nodeWords₂ α)).length = (bits (nodeWords α)).length := by
  unfold IsPrefixCode
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

variable {p : Fin 25 → ℝ}

/-- The degrees in increasing order. -/
def sortedDegrees : List ℕ :=
  [2, 4, 6, 7, 7, 8, 8, 8, 9, 10, 10, 10, 10, 11, 11, 12, 13, 14, 15, 16, 16, 17, 19, 20, 23]

/-- The bits per `286` steps of a prefix-free code for the nodes. -/
theorem le_one_level {w : Fin 25 → List Bool} (hw : IsPrefixCode w) :
    (1295 : ℝ) ≤ ∑ α, (sampleDegree α : ℝ) * (w α).length := by
  have h := mergeCost_le_bits (x := fun α => (sampleDegree α : ℝ)) hw (l := sortedDegrees)
    (by decide +kernel) (by
      have : (univ : Finset (Fin 25)).val.map sampleDegree = (sortedDegrees : Multiset ℕ) := by
        decide +kernel
      rw [← this, Multiset.map_map]
      rfl) 25
  have e : External.Huffman1952.mergeCost 25 sortedDegrees = 1295 := by decide +kernel
  rw [e] at h
  exact_mod_cast h

theorem sum_oneLevelWords :
    ∑ α, sampleDegree α * (bits (oneLevelWords α)).length = 1295 := by decide +kernel

/-- **Figure 2** (top) (`fig2:one-module`): with a single codebook, the least mean length of a
prefix-free code is `4.53` bits per step, and the codebook of Fig. 1(b) attains it. -/
theorem figure2_one_module (hp : IsSteadyState (linkWalk sampleNetwork) p) :
    ∑ α, p α * (bits (oneLevelWords α)).length = 1295 / 286 ∧
    |(1295 / 286 : ℝ) - 4.53| < 0.005 ∧
    ∀ w : Fin 25 → List Bool, IsPrefixCode w → 1295 / 286 ≤ ∑ α, p α * (w α).length := by
  have scale (w : Fin 25 → List Bool) :
      ∑ α, p α * (w α).length = (∑ α, (sampleDegree α : ℝ) * (w α).length) / 286 := by
    rw [sum_div]
    exact sum_congr rfl fun α _ => by rw [sample_visit_eq hp]; ring
  refine ⟨?_, by norm_num [abs_lt], fun w hw => ?_⟩
  · rw [scale]
    have := congrArg (Nat.cast : ℕ → ℝ) sum_oneLevelWords
    push_cast at this
    rw [this]
  · rw [scale]
    exact div_le_div_of_nonneg_right (le_one_level hw) (by norm_num)

theorem sum_index_bits : ∑ i, cut sampleWeight (module sampleModules i) *
    (bits (indexWords i)).length = 37 := by decide +kernel

theorem sum_module_words : ∑ α, sampleDegree α *
      (moduleBooks exitWords nodeWords₂ (sampleModules α) (some ⟨α, rfl⟩)).length +
    ∑ i, cut sampleWeight (module sampleModules i) *
      (moduleBooks exitWords nodeWords₂ i none).length = 848 := by decide +kernel

/-- **Figure 2** (bottom) (`fig2:four-modules`): with the four modules, the index codebook takes
`0.13` and the module codebooks take `2.97` bits per step, together `3.09`, which is shorter by 32 %
than `4.53`. -/
theorem figure2_four_modules (hp : IsSteadyState (linkWalk sampleNetwork) p) :
    ∑ i, exitRate (stepRate (linkWalk sampleNetwork) p) sampleModules i *
      (bits (indexWords i)).length = 37 / 286 ∧
    bitsPerStep p (exitRate (stepRate (linkWalk sampleNetwork) p) sampleModules) sampleModules
      (fun i => bits (indexWords i)) (moduleBooks exitWords nodeWords₂) = 37 / 286 + 848 / 286 ∧
    |(37 / 286 : ℝ) - 0.13| < 0.005 ∧ |(848 / 286 : ℝ) - 2.97| < 0.005 ∧
    |(37 / 286 + 848 / 286 : ℝ) - 3.09| < 0.005 ∧
    |1 - (37 / 286 + 848 / 286) / (1295 / 286 : ℝ) - 0.32| < 0.005 := by
  have hq (i : Fin 4) : exitRate (stepRate (linkWalk sampleNetwork) p) sampleModules i =
      cut sampleWeight (module sampleModules i) / 286 := by
    rw [← sample_exitRate hp]; field_simp
  have h₁ := congrArg (Nat.cast : ℕ → ℝ) sum_index_bits
  have h₂ := congrArg (Nat.cast : ℕ → ℝ) sum_module_words
  push_cast at h₁ h₂
  have e₁ : ∑ i, exitRate (stepRate (linkWalk sampleNetwork) p) sampleModules i *
      (bits (indexWords i)).length = 37 / 286 := by
    simp only [hq, div_mul_eq_mul_div, ← sum_div, h₁]
  refine ⟨e₁, ?_, by norm_num [abs_lt], by norm_num [abs_lt], by norm_num [abs_lt],
    by norm_num [abs_lt]⟩
  rw [bitsPerStep, e₁]
  simp only [hq, sample_visit_eq hp, div_mul_eq_mul_div, ← sum_div, ← add_div, h₂]

/-! ### One module per node -/

theorem cut_singleton : ∀ α, cut sampleWeight (module id α) = sampleDegree α := by decide +kernel

/-- **Figure 2** (`fig2:singletons`), the partition with one module for each node: the least mean
length is `6.53 = 4.53 + 2.00` bits per step. -/
theorem figure2_singletons (hp : IsSteadyState (linkWalk sampleNetwork) p) :
    IsLeast {L | ∃ (index : Fin 25 → List Bool) (book : (i : Fin 25) → ModuleName id i → List Bool),
      IsPrefixCode index ∧ (∀ i, IsPrefixCode (book i)) ∧
      L = bitsPerStep p (exitRate (stepRate (linkWalk sampleNetwork) p) id) id index book}
      (1295 / 286 + 2) ∧ |(1295 / 286 + 2 : ℝ) - 6.53| < 0.005 := by
  have hq (i : Fin 25) : exitRate (stepRate (linkWalk sampleNetwork) p) id i = p i := by
    have := sample_exitRate hp id i
    rw [cut_singleton, ← sample_visit hp] at this
    exact mul_left_cancel₀ (by norm_num) this
  have hsum : ∑ α, p α = 1 := hp.2.1
  have value (index : Fin 25 → List Bool) (book : (i : Fin 25) → ModuleName id i → List Bool) :
      bitsPerStep p (exitRate (stepRate (linkWalk sampleNetwork) p) id) id index book =
        ∑ α, p α * (index α).length +
          ∑ α, p α * (((book α (some ⟨α, rfl⟩)).length : ℝ) + (book α none).length) := by
    simp only [bitsPerStep, hq, mul_add, sum_add_distrib]
    rfl
  refine ⟨⟨⟨fun α => bits (oneLevelWords α), fun _ s => [s.isNone], isPrefixCode_oneLevelWords,
    fun i => ?_, ?_⟩, ?_⟩, by norm_num [abs_lt]⟩
  · -- a node and an exit
    rintro (_ | ⟨a, rfl⟩) (_ | ⟨b, hb⟩) h
    · rfl
    · simp at h
    · simp at h
    · simp only [Option.some.injEq, Subtype.mk.injEq]; exact hb.symm
  · rw [value, (figure2_one_module hp).1]
    simp only [List.length_singleton, Nat.cast_one, ← sum_mul, hsum]
    norm_num
  · rintro L ⟨index, book, hindex, hbook, rfl⟩
    rw [value]
    refine add_le_add ((figure2_one_module hp).2.2 index hindex) ?_
    have two (i : Fin 25) :
        (2 : ℝ) ≤ ((book i (some ⟨i, rfl⟩)).length : ℝ) + (book i none).length := by
      have h₁ : book i (some ⟨i, rfl⟩) ≠ [] := fun h => by
        simpa using hbook i (some ⟨i, rfl⟩) none (h ▸ List.nil_prefix)
      have h₂ : book i none ≠ [] := fun h => by
        simpa using hbook i none (some ⟨i, rfl⟩) (h ▸ List.nil_prefix)
      have h₃ := List.length_pos_iff.2 h₁
      have h₄ := List.length_pos_iff.2 h₂
      exact_mod_cast (by omega :
        2 ≤ (book i (some ⟨i, rfl⟩)).length + (book i none).length)
    calc (2 : ℝ) = ∑ α, p α * 2 := by rw [← sum_mul, hsum, one_mul]
      _ ≤ _ := sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (two α) (hp.1 α)

end Rosvall2009
