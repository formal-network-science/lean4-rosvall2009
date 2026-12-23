module

public import Rosvall2009.External.Huffman1952.Algorithm
public import Rosvall2009.Certificate.Partition
public import Rosvall2009.MappingFlow.SampleCertificate

/-! # The four modules of Fig. 2 are optimal

Among all partitions of the network of Figs. 1 and 2, the four modules have the shortest two-level
description with prefix-free codebooks (`figure2_optimal`), and the least value of the map equation
(`sampleModules_minimal`). Both follow from one certificate. For the codebooks, the modules of the
four-module partition are bounded by Huffman's theorem, and all other sets of nodes by Shannon's. -/

@[expose] public section

namespace Rosvall2009

open Finset Real Certificate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- `286` times the rates at which the walker exits the modules. -/
theorem sample_exitRate {p : Fin 25 → ℝ} (hp : IsSteadyState (linkWalk sampleNetwork) p)
    (c : Fin 25 → ι) (i : ι) : 286 * exitRate (stepRate (linkWalk sampleNetwork) p) c i =
      cut sampleWeight (module c i) := by
  rw [← exitRate_cast, ← exitRate_const_mul]
  simp only [sample_step hp]

namespace Certificate.Sample

theorem cut_total : ∑ k, cut sampleWeight (module sampleModules k) = 20 := by decide +kernel

theorem cut_pos : ∀ k, 0 < cut sampleWeight (module sampleModules k) := by decide +kernel

theorem slope_ge : ((5902 : ℕ) : ℝ) ≤ 1024 * slope (20 : ℕ) :=
  slope_le (T := 20) (t := 5902) (by decide +kernel)

theorem exceptions_eq : ∀ m ∈ exceptions, (excSet m : Finset (Fin 25)) = ∅ ∨
    ∃ k, (excSet m : Finset (Fin 25)) = module sampleModules k := by decide +kernel

/-- The bound for all sets but the four modules. -/
theorem bound (S : Finset (Fin 25)) : S = ∅ ∨ (∃ k, S = module sampleModules k) ∨
    Bound 5902 (cut sampleWeight S) (∑ α ∈ S, sampleDegree α) (∑ α ∈ S, share α) := by
  rcases bound_of_check sampleDegree sampleWeight Fin.val_injective order_nodup mem_order
    (data_eq ▸ check_cert) S with ⟨m, hm, h⟩ | h
  · rw [eq_excSet h]
    rcases exceptions_eq m hm with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- Bounds of the logarithms of the sums of exit rate and visit rate of the four modules. -/
theorem upper_modules : ∀ k, upper 20 (cut sampleWeight (module sampleModules k))
    (∑ α ∈ module sampleModules k, sampleDegree α) (∑ α ∈ module sampleModules k, share α) 4426
    (![1623, 3246, 2377, 1623] k) (![6234, 6744, 6744, 5657] k) = true := by decide +kernel

/-- `⌊1024 log₂ d⌋` for the visit rates `d` of the nodes. -/
def logDegree : Fin 25 → ℕ :=
  ![3072, 4096, 4000, 3401, 4425, 1024, 4349, 3542, 3072, 4096, 3542, 2647, 4185, 3246, 3401, 2874,
    4632, 2048, 3401, 3072, 3789, 3898, 3401, 3671, 2874]

theorem logDegree_le : ∀ α, Nat.ble (2 ^ logDegree α) (sampleDegree α ^ 1024) = true := by
  decide +kernel

theorem le_logDegree : ∀ α, Nat.ble (sampleDegree α ^ 1024) (2 ^ (logDegree α + 1)) = true := by
  decide +kernel

/-- The rates of the names of the four module codebooks, in increasing order. -/
def names : Fin 4 → List ℕ :=
  ![[2, 3, 8, 8, 11, 16, 20], [6, 9, 10, 10, 11, 15, 16, 19], [4, 5, 7, 8, 9, 10, 13, 17, 23],
    [3, 7, 10, 12, 14]]

theorem names_eq : ∀ k, cut sampleWeight (module sampleModules k) ::ₘ
    (module sampleModules k).val.map sampleDegree = (names k : Multiset ℕ) := by decide +kernel

theorem names_sorted : ∀ k, (names k).Pairwise (· ≤ ·) := by decide +kernel

/-- The bits of Huffman's codes for the four modules, per `286` steps. -/
def huffmanBits : Fin 4 → ℕ := ![173, 284, 289, 102]

theorem mergeCost_names : ∀ k, External.Huffman1952.mergeCost 10 (names k) = huffmanBits k := by
  decide +kernel

/-- The shares of the four modules are bounded by the bits of Huffman's codes. -/
theorem share_modules : ∀ k, Nat.ble (cut sampleWeight (module sampleModules k) ^ 1024)
      (2 ^ ![1624, 3247, 2378, 1624] k) = true ∧
    ∑ α ∈ module sampleModules k, share α +
        cut sampleWeight (module sampleModules k) * ![1624, 3247, 2378, 1624] k ≤
      5902 * cut sampleWeight (module sampleModules k) + 1024 * huffmanBits k +
        ∑ α ∈ module sampleModules k, sampleDegree α * logDegree α := by decide +kernel

theorem sum_share : 1024 * 884 + 1478 * 20 + ∑ α, sampleDegree α * (logDegree α + 1) <
    ∑ α, share α := by decide +kernel

end Certificate.Sample

open Certificate.Sample

/-- The four-module partition also minimizes the map equation of the network of Figs. 1 and 2
(`fig2:shannon-optimal`). -/
theorem sampleModules_minimal {p : Fin 25 → ℝ} (hp : IsSteadyState (linkWalk sampleNetwork) p)
    (c : Fin 25 → ι) :
    codelength (linkWalk sampleNetwork) p sampleModules ≤
      codelength (linkWalk sampleNetwork) p c := by
  have h := minimal_of_bound sampleDegree sampleWeight (C := 5902) (Y := share)
    (c₀ := sampleModules) (by rw [cut_total]; norm_num) (by rw [cut_total]; exact slope_ge) bound (by decide +kernel)
    (fun k => by
      rw [cut_total]
      exact modulePart_le_of_upper (by norm_num) (by revert k; decide +kernel) (upper_modules k)) c
  rw [← mul_codelength (by norm_num) (sample_visit hp) (sample_step hp),
    ← mul_codelength (by norm_num) (sample_visit hp) (sample_step hp)] at h
  linarith

/-! ### Huffman's bound for a codebook -/

omit [Fintype ι] in
/-- The multiset of the rates of the names of a module codebook. -/
theorem map_nameWeight {V : Type*} [Fintype V] (d : V → ℕ) (q : ι → ℕ) (c : V → ι) (i : ι) :
    (univ : Finset (ModuleName c i)).val.map
        (nameWeight (fun α => (d α : ℝ)) (fun i => (q i : ℝ)) c i) =
      (q i ::ₘ (module c i).val.map d).map (Nat.cast : ℕ → ℝ) := by
  have h : (module c i).val = (univ : Finset {α // c α = i}).val.map Subtype.val := by
    have := Finset.subtype_map (fun α => c α = i) (s := (univ : Finset V))
    rw [Finset.subtype_univ] at this
    rw [module, ← this]
    rfl
  rw [univ_option, h, Multiset.map_cons, Multiset.map_map, Multiset.map_map]
  change Multiset.map _ (none ::ₘ (univ : Finset {α // c α = i}).val.map some) = _
  rw [Multiset.map_cons, Multiset.map_map]
  rfl

omit [Fintype ι] in
/-- The bits of a prefix-free codebook, for names used at natural rates, are at least the sum of the
merges of Huffman's algorithm. -/
theorem mergeCost_le_bits {σ : Type*} [Fintype σ] {x : σ → ℝ} {w : σ → List Bool}
    (hw : IsPrefixCode w) {l : List ℕ} (hl : l.Pairwise (· ≤ ·))
    (h : (univ : Finset σ).val.map x = (l : Multiset ℕ).map (Nat.cast : ℕ → ℝ)) (n : ℕ) :
    (External.Huffman1952.mergeCost n l : ℝ) ≤ ∑ s, x s * (w s).length := by
  have := External.Huffman1952.mergeCost_le_cost n l hl
    ((univ : Finset σ).val.map fun s => (x s, (w s).length))
    (by rw [Multiset.map_map]; exact h)
    (by
      have := InformationTheory.sum_one_half_pow_length_le_one_of_prefixFree hw
      rw [External.Huffman1952.kraft, Multiset.map_map]
      exact this)
  rw [External.Huffman1952.cost, Multiset.map_map] at this
  exact this

/-! ### All partitions and all codebooks -/

attribute [local irreducible] sampleWeight sampleDegree sampleModules share logDegree

omit [Fintype ι] in
/-- The bits per `286` steps of the codebook of the module `i`, with the rates of `sampleNetwork`.
-/
theorem part_le_bits (c : Fin 25 → ι) (i : ι) {w : ModuleName c i → List Bool}
    (hw : IsPrefixCode w) :
    ∑ α ∈ module c i, ((share α : ℝ) / 1024 - sampleDegree α * logb 2 (sampleDegree α)) ≤
      slope (20 : ℕ) * cut sampleWeight (module c i) -
        cut sampleWeight (module c i) * logb 2 (cut sampleWeight (module c i)) +
        ∑ s, nameWeight (fun α => (sampleDegree α : ℝ))
          (fun i => (cut sampleWeight (module c i) : ℝ)) c i s * (w s).length := by
  have shannon := module_le_bits (p := fun α => (sampleDegree α : ℝ))
    (q := fun i => (cut sampleWeight (module c i) : ℝ)) (fun _ => Nat.cast_nonneg _)
    (fun _ => Nat.cast_nonneg _) hw
  rw [mul_moduleEntropy (p := fun α => (sampleDegree α : ℝ))
    (q := fun i => (cut sampleWeight (module c i) : ℝ)) (fun _ => Nat.cast_nonneg _)
    (fun _ => Nat.cast_nonneg _), moduleVisit_cast] at shannon
  rw [show (univ.filter fun α => c α = i) = module c i from rfl] at shannon
  rw [sum_sub_distrib, ← sum_div, ← Nat.cast_sum]
  rcases bound (module c i) with h | ⟨k, h⟩ | h
  · have h0 : cut sampleWeight ∅ = 0 := sum_empty
    simp only [h, h0, sum_empty, Nat.cast_zero, zero_mul, add_zero, sub_zero, zero_div, mul_zero,
      zero_add] at shannon ⊢
    exact shannon
  · -- a module of the four-module partition
    have huffman := mergeCost_le_bits hw (names_sorted k)
      ((map_nameWeight sampleDegree (fun i => cut sampleWeight (module c i)) c i).trans
        (by rw [h, names_eq])) 10
    rw [mergeCost_names] at huffman
    obtain ⟨h₁, h₂⟩ := share_modules k
    have e₁ := mul_le_mul_of_nonneg_left (mul_logb_le_of_ble (cut_pos k) h₁)
      (Nat.cast_nonneg (α := ℝ) (cut sampleWeight (module sampleModules k)))
    have e₂ := mul_le_mul_of_nonneg_right slope_ge
      (Nat.cast_nonneg (α := ℝ) (cut sampleWeight (module sampleModules k)))
    have e₃ : (∑ α ∈ module sampleModules k, sampleDegree α * logDegree α : ℕ) ≤
        1024 * ∑ α ∈ module sampleModules k, (sampleDegree α : ℝ) * logb 2 (sampleDegree α) := by
      rw [Nat.cast_sum, mul_sum]
      refine sum_le_sum fun α _ => ?_
      have := mul_le_mul_of_nonneg_left (le_mul_logb_of_ble (logDegree_le α))
        (Nat.cast_nonneg (α := ℝ) (sampleDegree α))
      push_cast
      linarith
    have e₄ := (Nat.cast_le (α := ℝ)).2 h₂
    rw [h]
    push_cast at e₁ e₂ e₃ e₄ ⊢
    linarith
  · have := h.le_modulePart slope_ge
    rw [modulePart] at this
    linarith

/-- The four-module partition of **Figure 2** is optimal (`fig2:optimal`): whatever the partition
and the prefix-free codebooks, a two-level description takes at least the `3.09 = 885 / 286` bits
per step of the four modules. -/
theorem figure2_optimal {p : Fin 25 → ℝ} (hp : IsSteadyState (linkWalk sampleNetwork) p)
    (c : Fin 25 → ι) {index : ι → List Bool} {book : (i : ι) → ModuleName c i → List Bool}
    (hindex : IsPrefixCode index) (hbook : ∀ i, IsPrefixCode (book i)) :
    885 / 286 ≤ bitsPerStep p (exitRate (stepRate (linkWalk sampleNetwork) p) c) c index book := by
  set q : ι → ℝ := fun i => (cut sampleWeight (module c i) : ℝ) with hq
  -- the bits per `286` steps are a natural number
  have scale : 286 * bitsPerStep p (exitRate (stepRate (linkWalk sampleNetwork) p) c) c index book =
      bitsPerStep (fun α => (sampleDegree α : ℝ)) q c index book := by
    simp only [bitsPerStep, mul_add, mul_sum, ← mul_assoc, sample_exitRate hp, sample_visit hp, hq]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, bitsPerStep (fun α => (sampleDegree α : ℝ)) q c index book = N :=
    ⟨∑ i, cut sampleWeight (module c i) * (index i).length +
      (∑ α, sampleDegree α * (book (c α) (some ⟨α, rfl⟩)).length +
        ∑ i, cut sampleWeight (module c i) * (book i none).length), by
      simp only [bitsPerStep, hq]; push_cast; rfl⟩
  have h₁ := index_le_bits (q := q) (fun _ => Nat.cast_nonneg _) hindex
  rw [sum_mul_indexEntropy fun _ => Nat.cast_nonneg _] at h₁
  have h₂ := slope_mul_sub_le (Q := (20 : ℕ)) (x := ∑ i, q i) (by norm_num)
    (sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have h₃ := sum_le_sum fun i (_ : i ∈ univ) => part_le_bits c i (hbook i)
  rw [show ∑ i, ∑ α ∈ module c i, ((share α : ℝ) / 1024 -
      sampleDegree α * logb 2 (sampleDegree α)) = _ from sum_module c _, sum_sub_distrib, ← sum_div,
    sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_module_bits] at h₃
  have h₄ : 1024 * ∑ α, (sampleDegree α : ℝ) * logb 2 (sampleDegree α) ≤
      (∑ α, sampleDegree α * (logDegree α + 1) : ℕ) := by
    rw [Nat.cast_sum, mul_sum]
    refine sum_le_sum fun α _ => ?_
    have := mul_le_mul_of_nonneg_left (mul_logb_le_of_ble (sampleDegree_pos α) (le_logDegree α))
      (Nat.cast_nonneg (α := ℝ) (sampleDegree α))
    push_cast at this ⊢
    linarith
  have h₅ := (Nat.cast_lt (α := ℝ)).2 sum_share
  have h₆ := div_log_two_lt
  have h₇ : (884 : ℝ) < N := by
    rw [← hN, bitsPerStep]
    have e : ((20 : ℕ) : ℝ) / log 2 = 1024 / log 2 * (20 / 1024) := by push_cast; ring
    rw [e] at h₂
    push_cast at h₂ h₄ h₅
    simp only [hq] at h₁ h₂ h₃ ⊢
    linarith
  have h₈ : (885 : ℝ) ≤ N := by exact_mod_cast (by exact_mod_cast h₇ : 884 < N)
  rw [div_le_iff₀ (by norm_num), mul_comm, scale, hN]
  exact h₈

end Rosvall2009
