module

public import Rosvall2009.External.Shannon1948.SourceCoding
public import Rosvall2009.MapEquation.Expanded
public import Rosvall2009.MappingFlow.Codes

/-! # The map equation as the limit of the two-level descriptions

Shannon's theorem applied to each codebook (Section 3 and the caption of Fig. 2): the index term
bounds the bits of the index codebook, the module terms those of the module codebooks
(`mapEquation_le_bitsPerStep`), and some codebooks exceed the bound by at most one bit per codeword
on average (`exists_bitsPerStep_le`). -/

@[expose] public section

namespace Rosvall2009

open Finset Real

variable {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]

/-- The weights of the names of the codebook of the module `i`: the visit rates of its nodes, and
the exit probability. -/
def nameWeight (p : V → ℝ) (q : ι → ℝ) (c : V → ι) (i : ι) : ModuleName c i → ℝ
  | none => q i
  | some α => p α

omit [Fintype V] [Fintype ι] [DecidableEq ι] in
theorem nameWeight_nonneg {p : V → ℝ} (hp : ∀ α, 0 ≤ p α) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i)
    (c : V → ι) (i : ι) : ∀ s, 0 ≤ nameWeight p q c i s
  | none => hq i
  | some α => hp α

omit [Fintype ι] in
/-- The total weight of the names of a module codebook. -/
theorem sum_nameWeight (p : V → ℝ) (q : ι → ℝ) (c : V → ι) (i : ι) :
    ∑ s, nameWeight p q c i s = q i + moduleVisit p c i := by
  rw [Fintype.sum_option, moduleVisit, Finset.sum_subtype (p := fun α => c α = i) _ (fun α => by simp) p]
  rfl

omit [Fintype ι] in
/-- The rate of use times the entropy of a module codebook, through the weights of its names. -/
theorem mul_moduleEntropy_eq_nameWeight {p : V → ℝ} (hp : ∀ α, 0 ≤ p α) {q : ι → ℝ}
    (hq : ∀ i, 0 ≤ q i) (c : V → ι) (i : ι) :
    (moduleVisit p c i + q i) * moduleEntropy p q c i =
      (∑ s, nameWeight p q c i s) * logb 2 (∑ s, nameWeight p q c i s) -
        ∑ s, nameWeight p q c i s * logb 2 (nameWeight p q c i s) := by
  rw [mul_moduleEntropy hp hq, sum_nameWeight, Fintype.sum_option,
    Finset.sum_subtype (p := fun α => c α = i) _ (fun α => by simp) fun α => p α * logb 2 (p α)]
  simp only [nameWeight]
  ring

/-- The bits of the module codebooks, module by module. -/
theorem sum_module_bits (p : V → ℝ) (q : ι → ℝ) (c : V → ι)
    (book : (i : ι) → ModuleName c i → List Bool) :
    ∑ α, p α * (book (c α) (some ⟨α, rfl⟩)).length + ∑ i, q i * (book i none).length =
      ∑ i, ∑ s, nameWeight p q c i s * (book i s).length := by
  simp only [Fintype.sum_option, sum_add_distrib]
  rw [add_comm, ← Fintype.sum_sigma']
  congr 1
  refine Fintype.sum_equiv (Equiv.sigmaFiberEquiv c).symm _ _ fun α => ?_
  rfl

omit [Fintype V] [DecidableEq ι] in
/-- **Figure 2** (`fig2:index-limit`): the index term of the map equation is a lower bound of the
bits of the index codebook. -/
theorem index_le_bits {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) {index : ι → List Bool}
    (hindex : IsPrefixCode index) :
    (∑ i, q i) * indexEntropy q ≤ ∑ i, q i * (index i).length := by
  rw [sum_mul_indexEntropy hq]
  exact External.Shannon1948.mul_logb_sub_le_sum_mul_length hq
    (InformationTheory.sum_one_half_pow_length_le_one_of_prefixFree hindex)

omit [Fintype ι] in
/-- **Figure 2** (`fig2:module-limit`): the term of the module `i` in the map equation is a lower
bound of the bits of its codebook. -/
theorem module_le_bits {p : V → ℝ} (hp : ∀ α, 0 ≤ p α) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) {c : V → ι}
    {i : ι} {w : ModuleName c i → List Bool} (hw : IsPrefixCode w) :
    (moduleVisit p c i + q i) * moduleEntropy p q c i ≤
      ∑ s, nameWeight p q c i s * (w s).length := by
  rw [mul_moduleEntropy_eq_nameWeight hp hq]
  exact External.Shannon1948.mul_logb_sub_le_sum_mul_length (nameWeight_nonneg hp hq c i)
    (InformationTheory.sum_one_half_pow_length_le_one_of_prefixFree hw)

/-- **Section 3** (`sec3:limit`): the map equation is a lower bound of the mean length per step of
every binary prefix-free two-level code with the modules `c` and one codeword per symbol, and each
of its two terms is a lower bound of its part (`fig2:index-limit`, `fig2:module-limit`). -/
theorem mapEquation_le_bitsPerStep {p : V → ℝ} (hp : ∀ α, 0 ≤ p α) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i)
    {c : V → ι} {index : ι → List Bool} {book : (i : ι) → ModuleName c i → List Bool}
    (hindex : IsPrefixCode index) (hbook : ∀ i, IsPrefixCode (book i)) :
    (∑ i, q i) * indexEntropy q ≤ ∑ i, q i * (index i).length ∧
    ∑ i, (moduleVisit p c i + q i) * moduleEntropy p q c i ≤
      ∑ α, p α * (book (c α) (some ⟨α, rfl⟩)).length + ∑ i, q i * (book i none).length ∧
    mapEquation p q c ≤ bitsPerStep p q c index book := by
  have h1 := index_le_bits hq hindex
  have h2 : ∑ i, (moduleVisit p c i + q i) * moduleEntropy p q c i ≤
      ∑ α, p α * (book (c α) (some ⟨α, rfl⟩)).length + ∑ i, q i * (book i none).length := by
    rw [sum_module_bits]
    exact sum_le_sum fun i _ => module_le_bits hp hq (hbook i)
  exact ⟨h1, h2, add_le_add h1 h2⟩

/-- Some prefix-free codebooks exceed the bound (`sec3:limit`) by at most one bit per codeword on
average. -/
theorem exists_bitsPerStep_le {p : V → ℝ} (hp : ∀ α, 0 ≤ p α) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i)
    (c : V → ι) : ∃ (index : ι → List Bool) (book : (i : ι) → ModuleName c i → List Bool),
      IsPrefixCode index ∧ (∀ i, IsPrefixCode (book i)) ∧
      bitsPerStep p q c index book ≤
        mapEquation p q c + (∑ i, q i + ∑ i, (moduleVisit p c i + q i)) := by
  obtain ⟨index, h1, h2⟩ := External.Shannon1948.exists_sum_mul_length_le hq
  choose book h3 h4 using fun i =>
    External.Shannon1948.exists_sum_mul_length_le (nameWeight_nonneg hp hq c i)
  refine ⟨index, book, h1, h3, ?_⟩
  have h5 := sum_le_sum fun i (_ : i ∈ univ) => h4 i
  rw [sum_add_distrib, ← sum_module_bits,
    sum_congr rfl fun i _ => (mul_moduleEntropy_eq_nameWeight hp hq c i).symm] at h5
  simp only [sum_nameWeight] at h5
  rw [← sum_mul_indexEntropy hq] at h2
  rw [bitsPerStep, mapEquation]
  simp only [add_comm (moduleVisit p c _) (q _)] at h5 ⊢
  linarith

end Rosvall2009
