module

public import Rosvall2009.MappingFlow.SampleCodes

/-! # The lengths of the codewords: the uniform code, and the effect of dividing a module

The uniform code of Section 2, and examples that delimit the paper's account of how the codewords
change when a module is divided. The description length of the movements within modules can
increase, on the sample network for Huffman codes (`figure2_module_length_lt`) and on two linked
nodes for the map equation (`exists_module_term_lt`), and the codeword of a node in an optimal
module codebook can be longer than in an optimal single codebook (`exists_codeword_longer`). -/

@[expose] public section

namespace Rosvall2009

open Finset Certificate

/-- **Section 2** (`sec2:uniform`): in a uniform code for the `25` nodes each codeword is
`⌈log 25⌉ = 5` bits long, the least possible, and the walk of Fig. 1 takes `71 ⋅ 5 = 355` bits. -/
theorem uniform_code :
    ⌈Real.logb 2 25⌉ = 5 ∧
    (∀ (n : ℕ) (w : Fin 25 → List Bool), Function.Injective w → (∀ α, (w α).length = n) → 5 ≤ n) ∧
    (∃ w : Fin 25 → List Bool, IsPrefixCode w ∧ ∀ α, (w α).length = 5) ∧
    ∀ w : Fin 25 → List Bool, (∀ α, (w α).length = 5) → (sampleWalk.flatMap w).length = 355 := by
  refine ⟨?_, fun n w hw hn => ?_, ⟨fun α => List.ofFn fun k : Fin 5 => α.val.testBit k, ?_, ?_⟩,
    fun w hw => ?_⟩
  · rw [Int.ceil_eq_iff]
    constructor
    · rw [Real.lt_logb_iff_rpow_lt one_lt_two (by norm_num)]
      norm_num [← Real.rpow_natCast]
    · rw [Real.logb_le_iff_le_rpow one_lt_two (by norm_num)]
      norm_num
  · have h := Fintype.card_le_of_injective (β := List.Vector Bool n) (fun α => ⟨w α, hn α⟩)
      fun α β h => hw (congrArg Subtype.val h)
    rw [card_vector, Fintype.card_fin, Fintype.card_bool] at h
    by_contra hlt
    have := Nat.pow_le_pow_right (n := 2) two_pos (show n ≤ 4 by omega)
    omega
  · unfold IsPrefixCode; decide +kernel
  · decide +kernel
  · rw [List.length_flatMap, List.map_congr_left fun α _ => hw α, List.map_const', List.sum_replicate]
    decide +kernel

/-- Five modules of the network of Figs. 1 and 2: the nodes `12`, `17`, `19` and `20` are taken off
the green module. -/
def splitModules : Fin 25 → Fin 5 :=
  ![0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 4, 2, 1, 2, 2, 4, 3, 4, 4, 3, 2, 3, 3]

/-- The rates of the names of the five module codebooks, in increasing order. -/
def splitNames : Fin 5 → List ℕ :=
  ![[2, 3, 8, 8, 11, 16, 20], [6, 9, 10, 10, 11, 15, 16, 19], [7, 9, 10, 23, 33], [3, 7, 10, 12, 14],
    [4, 8, 13, 17, 38]]

theorem splitNames_eq : ∀ i, cut sampleWeight (module splitModules i) ::ₘ
    (module splitModules i).val.map sampleDegree = (splitNames i : Multiset ℕ) := by decide +kernel

theorem splitNames_sorted : ∀ i, (splitNames i).Pairwise (· ≤ ·) := by decide +kernel

theorem sum_mergeCost_splitNames :
    ∑ i, External.Huffman1952.mergeCost 10 (splitNames i) = 891 := by decide +kernel

/-- **Figure 2** (`fig2:module-monotone`): the description length for the movements within modules
can increase when a module is divided. For a particular refinement of the four modules of the sample
network into five, which divides the green module into two, this length, `848 / 286` bits per step
for the four modules, rises by at least `0.15` bits, whatever the prefix-free codebooks. The paper
states that this length decreases monotonically with the number `m` of modules, for the partitions
into `m` modules that it plots and does not specify. That it rises along them, from `16` to `17`
modules and from `20` to `21`, is an observation of the curve in the figure. -/
theorem figure2_module_length_lt {p : Fin 25 → ℝ} (hp : IsSteadyState (linkWalk sampleNetwork) p) :
    ∃ (parts : Fin 25 → Fin 5) (g : Fin 5 → Fin 4), g ∘ parts = sampleModules ∧
      ∀ book : (i : Fin 5) → ModuleName parts i → List Bool, (∀ i, IsPrefixCode (book i)) →
        848 / 286 + 0.15 ≤ ∑ α, p α * (book (parts α) (some ⟨α, rfl⟩)).length +
          ∑ i, exitRate (stepRate (linkWalk sampleNetwork) p) parts i * (book i none).length := by
  refine ⟨splitModules, ![0, 1, 2, 3, 2], by decide +kernel, fun book hbook => ?_⟩
  have hq (i : Fin 5) : exitRate (stepRate (linkWalk sampleNetwork) p) splitModules i =
      cut sampleWeight (module splitModules i) / 286 := by
    rw [← sample_exitRate hp]; field_simp
  have huffman (i : Fin 5) := mergeCost_le_bits (hbook i) (splitNames_sorted i)
    ((map_nameWeight sampleDegree (fun i => cut sampleWeight (module splitModules i)) splitModules
      i).trans (by rw [splitNames_eq])) 10
  have h := sum_le_sum fun i (_ : i ∈ univ) => huffman i
  rw [← sum_module_bits (fun α => (sampleDegree α : ℝ))
    (fun i => (cut sampleWeight (module splitModules i) : ℝ)) splitModules book, ← Nat.cast_sum,
    sum_mergeCost_splitNames] at h
  simp only [hq, sample_visit_eq hp, div_mul_eq_mul_div, ← sum_div, ← add_div]
  rw [le_div_iff₀ (by norm_num)]
  refine le_trans ?_ h
  norm_num

/-- The rates of a walk on two linked nodes. -/
theorem two_nodes : IsSteadyState (linkWalk fun α β : Fin 2 => if α = β then 0 else 1)
    fun _ => 1 / 2 := by
  refine ⟨fun _ => by norm_num, by norm_num, fun β => ?_⟩
  fin_cases β <;> norm_num [linkWalk]

/-- The term of the module codebooks in the map equation can increase too when a module is divided:
on two linked nodes it is `1` bit per step with one module, and `2` bits per step with one module
for each node, whose codebook describes the node and the exit. -/
theorem exists_module_term_lt : ∃ (w : Fin 2 → Fin 2 → ℝ) (p : Fin 2 → ℝ), (∀ α β, 0 ≤ w α β) ∧
    (∀ α β, w α β = w β α) ∧ IsSteadyState (linkWalk w) p ∧
    ∑ i, (moduleVisit p (fun _ => ()) i + exitRate (stepRate (linkWalk w) p) (fun _ => ()) i) *
      moduleEntropy p (exitRate (stepRate (linkWalk w) p) fun _ => ()) (fun _ => ()) i = 1 ∧
    ∑ i, (moduleVisit p id i + exitRate (stepRate (linkWalk w) p) id i) *
      moduleEntropy p (exitRate (stepRate (linkWalk w) p) id) id i = 2 := by
  have half : Real.logb 2 (1 / 2) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
  refine ⟨fun α β => if α = β then 0 else 1, fun _ => 1 / 2, fun α β => ?_, fun α β => ?_, two_nodes,
    ?_, ?_⟩
  · dsimp only; split_ifs <;> norm_num
  · simp only [eq_comm]
  · simp [moduleVisit, exitRate, moduleEntropy]
  · have exit (i : Fin 2) : exitRate (stepRate (linkWalk fun α β : Fin 2 => if α = β then 0 else 1)
        fun _ => 1 / 2) id i = 1 / 2 := by
      fin_cases i <;> norm_num [exitRate, stepRate, linkWalk, sum_filter]
    have one (i : Fin 2) : #{α | id α = i} = 1 := by revert i; decide +kernel
    have visit (i : Fin 2) : ∑ α with id α = i, (1 / 2 : ℝ) = 1 / 2 := by
      rw [sum_const, one, one_smul]
    have book (i : Fin 2) : ∑ α with id α = i, (1 / 2 : ℝ) / (1 / 2 + 1 / 2) *
        Real.logb 2 (1 / 2 / (1 / 2 + 1 / 2)) = -(1 / 2) := by
      rw [add_halves, div_one, half, sum_const, one, one_smul]
      norm_num
    simp only [moduleVisit, moduleEntropy, exit, visit, book]
    rw [add_halves, div_one, half]
    norm_num

/-- The weights of the network of `exists_codeword_longer`. -/
def longerWeight : Fin 4 → Fin 4 → ℕ := ![![0, 1, 0, 2], ![1, 0, 3, 5], ![0, 3, 0, 0], ![2, 5, 0, 0]]

/-- The degrees of its nodes. -/
def longerDegree : Fin 4 → ℕ := ![3, 9, 3, 7]

/-- A module of two nodes. -/
def longerModules : Fin 4 → Fin 2 := ![0, 0, 1, 1]

/-- The codewords locating a node in its module need not be shorter than those of a global code
(`sec2:shorter-huffman`): on some network, a codebook of least mean length for a module gives a node
a longer codeword than a single codebook of least mean length for all the nodes. The module codebook
also has a codeword for the exit, which can take the short codeword. The codewords of the lengths
`-log p` of the map equation are never longer (`moduleVisit_add_exitRate_le_one`), nor are those of
the network of Fig. 1 (`figure1`). -/
theorem exists_codeword_longer : ∃ (w : Fin 4 → Fin 4 → ℝ) (p : Fin 4 → ℝ), (∀ α β, 0 ≤ w α β) ∧
    (∀ α β, w α β = w β α) ∧ IsSteadyState (linkWalk w) p ∧
    ∃ (code : Fin 4 → List Bool) (book : ModuleName longerModules 0 → List Bool),
      (IsPrefixCode code ∧ ∀ code', IsPrefixCode code' →
        ∑ α, p α * (code α).length ≤ ∑ α, p α * (code' α).length) ∧
      (IsPrefixCode book ∧ ∀ book', IsPrefixCode book' →
        ∑ s, nameWeight p (exitRate (stepRate (linkWalk w) p) longerModules) longerModules 0 s *
            (book s).length ≤
          ∑ s, nameWeight p (exitRate (stepRate (linkWalk w) p) longerModules) longerModules 0 s *
            (book' s).length) ∧
      (code 1).length < (book (some ⟨1, rfl⟩)).length := by
  have hw : ∀ α β, longerWeight α β = longerWeight β α := by decide +kernel
  have deg (α : Fin 4) : ∑ β, (longerWeight α β : ℝ) = longerDegree α := by
    rw [← Nat.cast_sum]
    exact congrArg _ ((by decide +kernel : ∀ α, ∑ β, longerWeight α β = longerDegree α) α)
  have pos : ∀ α, longerDegree α ≠ 0 := by decide +kernel
  have step (α β : Fin 4) : (longerDegree α / 22 : ℝ) *
      linkWalk (fun α β => (longerWeight α β : ℝ)) α β = longerWeight α β / 22 := by
    have h : (longerDegree α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pos α)
    rw [linkWalk, deg]
    field_simp
  have exit : exitRate (stepRate (linkWalk fun α β => (longerWeight α β : ℝ))
      fun α => (longerDegree α : ℝ) / 22) longerModules 0 = 10 / 22 := by
    simp only [exitRate, stepRate, step, ← sum_div, ← Nat.cast_sum]
    rw [(by decide +kernel : ∑ α with longerModules α = 0, ∑ β with longerModules β ≠ 0,
      longerWeight α β = 10)]
    norm_num
  refine ⟨fun α β => longerWeight α β, fun α => longerDegree α / 22, fun α β => Nat.cast_nonneg _,
    fun α β => congrArg _ (hw α β), ⟨fun α => by positivity, ?_, fun β => ?_⟩,
    ![[true, false, false], [false], [true, false, true], [true, true]],
    fun s => s.elim [false] fun α => ![[true, false], [true, true], [], []] α.1, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    by decide +kernel⟩
  · rw [← sum_div, ← Nat.cast_sum, (by decide +kernel : ∑ α, longerDegree α = 22)]
    norm_num
  · simp only [step, ← sum_div]
    rw [sum_congr rfl fun α _ => congrArg Nat.cast (hw α β), deg]
  · unfold IsPrefixCode; decide +kernel
  · intro code' hcode'
    have h := mergeCost_le_bits (x := fun α => (longerDegree α : ℝ)) hcode' (l := [3, 3, 7, 9])
      (by decide) (by rw [← Function.comp_def, ← Multiset.map_map]; congr 1; decide +kernel) 4
    have e : External.Huffman1952.mergeCost 4 [3, 3, 7, 9] = 41 := by decide +kernel
    rw [e] at h
    simp only [div_mul_eq_mul_div, ← sum_div]
    refine div_le_div_of_nonneg_right (le_trans (le_of_eq ?_) h) (by norm_num)
    norm_num [Fin.sum_univ_succ, longerDegree]
  · unfold IsPrefixCode; decide +kernel
  · intro book' hbook'
    have h := mergeCost_le_bits (x := nameWeight (fun α => (longerDegree α : ℝ))
      (fun _ => ((10 : ℕ) : ℝ)) longerModules 0) hbook' (l := [3, 9, 10]) (by decide)
      (by rw [map_nameWeight]; congr 1; decide +kernel) 3
    have e : External.Huffman1952.mergeCost 3 [3, 9, 10] = 34 := by decide +kernel
    have scale (s : ModuleName longerModules 0) : nameWeight (fun α => (longerDegree α : ℝ) / 22)
        (exitRate (stepRate (linkWalk fun α β => (longerWeight α β : ℝ))
          fun α => (longerDegree α : ℝ) / 22) longerModules) longerModules 0 s =
        nameWeight (fun α => (longerDegree α : ℝ)) (fun _ => ((10 : ℕ) : ℝ)) longerModules 0 s / 22 := by
      cases s with
      | none => simp only [nameWeight, exit]; norm_num
      | some α => rfl
    rw [e] at h
    simp only [scale, div_mul_eq_mul_div, ← sum_div]
    refine div_le_div_of_nonneg_right (le_trans (le_of_eq ?_) h) (by norm_num)
    have sub : (univ : Finset {α // longerModules α = 0}) = {⟨0, rfl⟩, ⟨1, rfl⟩} := by decide +kernel
    rw [Fintype.sum_option, sub, sum_pair (by decide)]
    norm_num [nameWeight, longerDegree]

end Rosvall2009
