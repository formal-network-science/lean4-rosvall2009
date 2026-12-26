module

public import Rosvall2009.Comparison.DisjointLinks
public import Rosvall2009.Comparison.EntropyRate
public import Rosvall2009.Comparison.FlowBetween
public import Rosvall2009.Comparison.Modularity
public import Rosvall2009.Comparison.OneStep
public import Rosvall2009.MapEquation.PowerIteration
public import Rosvall2009.MapEquation.Trap
public import Rosvall2009.MapEquation.Undirected
public import Rosvall2009.MappingFlow.LongWalk
public import Rosvall2009.MappingFlow.SamplePairs
public import Rosvall2009.MappingFlow.Terms
public import Rosvall2009.Search.Improvement
public import Rosvall2009.Search.Submodules

/-! # Rosvall, Axelsson, Bergstrom 2009: the proofs of the statements of record

Each theorem of `Rosvall2009.Challenge`, word for word, with its proof from the library, whose entry
point this module is. The conventions are those of the Challenge. -/

public section

namespace Rosvall2009Challenge

open Finset Filter Topology MeasureTheory Rosvall2009

/-! ### Section 2: mapping flow -/

section MappingFlow

variable {V ι : Type*}

/-- Codewords of a prefix-free code, none of them empty, can be sent concatenated without
punctuation and still be unambiguously decoded. -/
theorem flatMap_injective {σ : Type*} {w : σ → List Bool} (hw : IsPrefixCode w)
    (ne : ∀ a, w a ≠ []) : Function.Injective fun l : List σ => l.flatMap w :=
  Rosvall2009.flatMap_injective hw ne

/-- The two-level description of a walk can be decoded, when the index codebook and each module
codebook are prefix-free. -/
theorem describe_injective [DecidableEq ι] {c : V → ι} {index : ι → List Bool}
    {book : (i : ι) → ModuleName c i → List Bool} (hindex : IsPrefixCode index)
    (hbook : ∀ i, IsPrefixCode (book i)) : Function.Injective (describe c index book) :=
  Rosvall2009.describe_injective hindex hbook

/-- The average number of bits per step of the two-level description of a long walk: almost surely,
the length of the description of `N` steps, divided by `N`, tends to the mean of the lengths of the
codewords, weighted by the rates of their use. The walk is irreducible: its steady state is unique,
and the empirical visit frequencies agree with it in the limit almost surely. -/
theorem tendsto_length_describe [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V) (irreducible : P.IsIrreducible)
    {p : V → ℝ} (hp : IsSteadyState P p) {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {X : ℕ → Ω → V} (hX : IsWalk ℙ P X) (c : V → ι)
    (index : ι → List Bool) (book : (i : ι) → ModuleName c i → List Bool) :
    ∀ᵐ ω ∂ℙ, Tendsto (fun N : ℕ => ((describe c index book (firstNodes X N ω)).length : ℝ) / N)
      atTop (𝓝 (bitsPerStep p (exitRate (stepRate P p) c) c index book)) :=
  Rosvall2009.tendsto_length_describe hP irreducible hp hX c index book

/-- The rate at which the walker enters a module is the rate at which it exits it. -/
theorem sum_enter_eq_exitRate [Fintype V] [DecidableEq ι] {P : Matrix V V ℝ}
    (hP : ∀ α, ∑ β, P α β = 1) {p : V → ℝ} (hp : IsSteadyState P p) (c : V → ι) (i : ι) :
    ∑ α with c α ≠ i, ∑ β with c β = i, stepRate P p α β = exitRate (stepRate P p) c i :=
  Rosvall2009.sum_enter_eq_exitRate hP hp c i

/-- The codewords for the locations in a region are not longer than those of a global code, for the
lengths of the map equation: the module codebook is used at a rate of at most `1`, so that the
length `-log (p_α / p_↻^i)` for a node of the module `i` is at most the length `-log p_α` in a
single codebook. For the Huffman codes of the sample network, `figure1` compares the codewords; on
other networks a Huffman codeword in a module can be longer than in a single codebook, since the
module codebook also has a codeword for the exit. -/
theorem moduleVisit_add_exitRate_le_one [Fintype V] [DecidableEq ι] {P : Matrix V V ℝ}
    (hP : ∀ α β, 0 ≤ P α β) (hP' : ∀ α, ∑ β, P α β = 1) {p : V → ℝ} (hp : IsSteadyState P p)
    (c : V → ι) (i : ι) : moduleVisit p c i + exitRate (stepRate P p) c i ≤ 1 :=
  Rosvall2009.moduleVisit_add_exitRate_le_one hP hP' hp c i

/-- In a uniform code for the `25` nodes each codeword is `⌈log 25⌉ = 5` bits long, the least
possible, and the walk of Fig. 1 takes `71 ⋅ 5 = 355` bits. -/
theorem uniform_code :
    ⌈Real.logb 2 25⌉ = 5 ∧
    (∀ (n : ℕ) (w : Fin 25 → List Bool), Function.Injective w → (∀ α, (w α).length = n) → 5 ≤ n) ∧
    (∃ w : Fin 25 → List Bool, IsPrefixCode w ∧ ∀ α, (w α).length = 5) ∧
    ∀ w : Fin 25 → List Bool, (∀ α, (w α).length = 5) → (sampleWalk.flatMap w).length = 355 :=
  Rosvall2009.uniform_code

/-- **Figure 1**: the walk visits `71` nodes along links, in `70` steps. The codebook of (b) is
prefix-free, and describes the walk with the `314` bits of (b). The codebooks of (c) describe it
with the `243` bits of (c), and give each node a shorter codeword. -/
theorem figure1 :
    sampleWalk.length = 71 ∧ sampleWalk.IsChain (fun α β => sampleNetwork α β ≠ 0) ∧
    IsPrefixCode (fun α => bits (oneLevelWords α)) ∧
    (sampleWalk.flatMap fun α => bits (oneLevelWords α)) = bits oneLevelBits ∧
    (bits oneLevelBits).length = 314 ∧
    describe sampleModules (fun i => bits (indexWords i)) (moduleBooks exitWords nodeWords)
      sampleWalk = bits twoLevelBits ∧
    (bits twoLevelBits).length = 243 ∧
    ∀ α, (bits (nodeWords α)).length < (bits (oneLevelWords α)).length := Rosvall2009.figure1

/-- The green and the blue module codebook of Fig. 1(c), as printed, are not prefix-free, and the
`243` bits also describe another sequence of nodes. -/
theorem figure1_ambiguous :
    ¬ IsPrefixCode (moduleBooks exitWords nodeWords 2) ∧
    ¬ IsPrefixCode (moduleBooks exitWords nodeWords 3) ∧
    ∃ walk ≠ sampleWalk, describe sampleModules (fun i => bits (indexWords i))
      (moduleBooks exitWords nodeWords) walk = bits twoLevelBits := Rosvall2009.figure1_ambiguous

/-- The codebooks of **Figure 2** are prefix-free, and their codewords have the lengths of those of
Fig. 1: the codebook of the top, for one module, those of Fig. 1(b), and the codebooks of the
bottom, for the four modules, those of Fig. 1(c). -/
theorem figure2_codebooks :
    IsPrefixCode (fun α => bits (oneLevelWords₂ α)) ∧
    (∀ α, (bits (oneLevelWords₂ α)).length = (bits (oneLevelWords α)).length) ∧
    IsPrefixCode (fun i => bits (indexWords i)) ∧
    (∀ i, IsPrefixCode (moduleBooks exitWords nodeWords₂ i)) ∧
    ∀ α, (bits (nodeWords₂ α)).length = (bits (nodeWords α)).length := Rosvall2009.figure2_codebooks

/-- **Figure 2** (top): with a single codebook for the nodes, without index and exit codewords, the
least mean length of a prefix-free code is `4.53` bits per step, and the codebook of Fig. 1(b)
attains it. -/
theorem figure2_one_module {p : Fin 25 → ℝ} (hp : IsSteadyState (linkWalk sampleNetwork) p) :
    ∑ α, p α * (bits (oneLevelWords α)).length = 1295 / 286 ∧
    |(1295 / 286 : ℝ) - 4.53| < 0.005 ∧
    ∀ w : Fin 25 → List Bool, IsPrefixCode w → 1295 / 286 ≤ ∑ α, p α * (w α).length :=
  Rosvall2009.figure2_one_module hp

/-- The paper states that the Huffman code for one location is optimal for a list of locations at
distant times. It is, among the codes that give each location its own codeword
(`figure2_one_module`). A code for blocks of locations can be shorter: for two independent positions
of the walker of Figs. 1 and 2, some prefix-free code for the pair takes less than twice the least
mean length `1295 / 286` for one position. -/
theorem exists_pair_code_lt {p : Fin 25 → ℝ} (hp : IsSteadyState (linkWalk sampleNetwork) p) :
    ∃ w : Fin 25 × Fin 25 → List Bool, IsPrefixCode w ∧
      ∑ a, p a.1 * p a.2 * (w a).length < 2 * (1295 / 286) := Rosvall2009.exists_pair_code_lt hp

/-- **Figure 2** (bottom): with the four modules, the index codebook takes `0.13` and the module
codebooks take `2.97` bits per step, together `3.09`, which is shorter by 32 % than `4.53`. -/
theorem figure2_four_modules {p : Fin 25 → ℝ} (hp : IsSteadyState (linkWalk sampleNetwork) p) :
    ∑ i, exitRate (stepRate (linkWalk sampleNetwork) p) sampleModules i *
      (bits (indexWords i)).length = 37 / 286 ∧
    bitsPerStep p (exitRate (stepRate (linkWalk sampleNetwork) p) sampleModules) sampleModules
      (fun i => bits (indexWords i)) (moduleBooks exitWords nodeWords₂) = 37 / 286 + 848 / 286 ∧
    |(37 / 286 : ℝ) - 0.13| < 0.005 ∧ |(848 / 286 : ℝ) - 2.97| < 0.005 ∧
    |(37 / 286 + 848 / 286 : ℝ) - 3.09| < 0.005 ∧
    |1 - (37 / 286 + 848 / 286) / (1295 / 286 : ℝ) - 0.32| < 0.005 :=
  Rosvall2009.figure2_four_modules hp

/-- The four-module partition of **Figure 2** is optimal: whatever the partition and the prefix-free
codebooks, a two-level description takes at least the `3.09 = 885 / 286` bits per step of the four
modules. -/
theorem figure2_optimal {p : Fin 25 → ℝ} (hp : IsSteadyState (linkWalk sampleNetwork) p)
    [Fintype ι] [DecidableEq ι] (c : Fin 25 → ι) {index : ι → List Bool}
    {book : (i : ι) → ModuleName c i → List Bool} (hindex : IsPrefixCode index)
    (hbook : ∀ i, IsPrefixCode (book i)) :
    885 / 286 ≤ bitsPerStep p (exitRate (stepRate (linkWalk sampleNetwork) p) c) c index book :=
  Rosvall2009.figure2_optimal hp c hindex hbook

/-- **Figure 2**, the partition with one module for each node: the least mean length is
`6.53 = 4.53 + 2.00` bits per step, `4.53` for the index codebook and `2.00` for the module
codebooks. -/
theorem figure2_singletons {p : Fin 25 → ℝ} (hp : IsSteadyState (linkWalk sampleNetwork) p) :
    IsLeast {L | ∃ (index : Fin 25 → List Bool) (book : (i : Fin 25) → ModuleName id i → List Bool),
      IsPrefixCode index ∧ (∀ i, IsPrefixCode (book i)) ∧
      L = bitsPerStep p (exitRate (stepRate (linkWalk sampleNetwork) p) id) id index book}
      (1295 / 286 + 2) ∧ |(1295 / 286 + 2 : ℝ) - 6.53| < 0.005 := Rosvall2009.figure2_singletons hp

/-- The four-module partition also minimizes the map equation of the network of Figs. 1 and 2. -/
theorem sampleModules_minimal {p : Fin 25 → ℝ} (hp : IsSteadyState (linkWalk sampleNetwork) p)
    [Fintype ι] [DecidableEq ι] (c : Fin 25 → ι) :
    codelength (linkWalk sampleNetwork) p sampleModules ≤ codelength (linkWalk sampleNetwork) p c :=
  Rosvall2009.sampleModules_minimal hp c

/-- The description length for module transitions increases with the number of modules: the term of
the index codebook in the map equation does not decrease when modules are divided, `g` giving the
module that contains a part. The paper states this for the partitions into `m` modules that it
plots, which need not divide one another. -/
theorem index_term_mono {κ : Type*} [Fintype V] [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {f : V → V → ℝ} (hf : ∀ α β, 0 ≤ f α β) (parts : V → κ) (g : κ → ι) :
    (∑ i, exitRate f (g ∘ parts) i) * indexEntropy (exitRate f (g ∘ parts)) ≤
      (∑ k, exitRate f parts k) * indexEntropy (exitRate f parts) :=
  Rosvall2009.index_term_mono hf parts g

/-- The description length for within-module movements can increase when a module is divided: for a
particular refinement of the four modules of the sample network into five, which divides the green
module into two, this length, `848 / 286 = 2.97` bits per step for the four modules, rises by at
least `0.15` bits, whatever the prefix-free codebooks. The paper states that this length decreases
monotonically with the number of modules, for the partitions that it plots and does not specify. -/
theorem figure2_module_length_lt {p : Fin 25 → ℝ} (hp : IsSteadyState (linkWalk sampleNetwork) p) :
    ∃ (parts : Fin 25 → Fin 5) (g : Fin 5 → Fin 4), g ∘ parts = sampleModules ∧
      ∀ book : (i : Fin 5) → ModuleName parts i → List Bool, (∀ i, IsPrefixCode (book i)) →
        848 / 286 + 0.15 ≤ ∑ α, p α * (book (parts α) (some ⟨α, rfl⟩)).length +
          ∑ i, exitRate (stepRate (linkWalk sampleNetwork) p) parts i * (book i none).length :=
  Rosvall2009.figure2_module_length_lt hp

end MappingFlow

/-! ### Section 3: the map equation -/

section MapEquation

variable {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]

/-- **Shannon's source coding theorem**, as the paper uses it: the average length of the codewords
that describe the states of a random variable is at least its entropy. -/
theorem entropy_le_sum_mul_length {σ : Type*} [Fintype σ] {p : σ → ℝ} (nonneg : ∀ s, 0 ≤ p s)
    (sum_eq : ∑ s, p s = 1) {w : σ → List Bool}
    (hw : Function.Injective fun l : List σ => l.flatMap w) :
    entropy p ≤ ∑ s, p s * (w s).length :=
  External.Shannon1948.entropy_le_sum_mul_length nonneg sum_eq hw

/-- The map equation is a lower bound of the mean length per step of every binary prefix-free
two-level code with the modules `c` and one codeword per symbol, and each of its two terms is a
lower bound of its part. -/
theorem mapEquation_le_bitsPerStep {p : V → ℝ} (hp : ∀ α, 0 ≤ p α) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i)
    {c : V → ι} {index : ι → List Bool} {book : (i : ι) → ModuleName c i → List Bool}
    (hindex : IsPrefixCode index) (hbook : ∀ i, IsPrefixCode (book i)) :
    (∑ i, q i) * indexEntropy q ≤ ∑ i, q i * (index i).length ∧
    ∑ i, (moduleVisit p c i + q i) * moduleEntropy p q c i ≤
      ∑ α, p α * (book (c α) (some ⟨α, rfl⟩)).length + ∑ i, q i * (book i none).length ∧
    mapEquation p q c ≤ bitsPerStep p q c index book :=
  Rosvall2009.mapEquation_le_bitsPerStep hp hq hindex hbook

/-- Some prefix-free codebooks exceed the bound by at most one bit per codeword on average. The
index codebook is used at the rate `∑ q_i`, and the module codebooks at the rate `∑ (p_i + q_i)`. -/
theorem exists_bitsPerStep_le {p : V → ℝ} (hp : ∀ α, 0 ≤ p α) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i)
    (c : V → ι) : ∃ (index : ι → List Bool) (book : (i : ι) → ModuleName c i → List Bool),
      IsPrefixCode index ∧ (∀ i, IsPrefixCode (book i)) ∧
      bitsPerStep p q c index book ≤
        mapEquation p q c + (∑ i, q i + ∑ i, (moduleVisit p c i + q i)) :=
  Rosvall2009.exists_bitsPerStep_le hp hq c

/-- **Equation (4)**, the expanded form of the map equation. -/
theorem equation4 {p : V → ℝ} (hp : ∀ α, 0 ≤ p α) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) (c : V → ι) :
    mapEquation p q c =
      (∑ i, q i) * Real.logb 2 (∑ i, q i) - 2 * ∑ i, q i * Real.logb 2 (q i)
        - ∑ α, p α * Real.logb 2 (p α)
        + ∑ i, (q i + ∑ α with c α = i, p α) * Real.logb 2 (q i + ∑ α with c α = i, p α) :=
  Rosvall2009.equation4 hp hq c

/-- On a nonempty connected undirected network with positive weighted degree at each node, the node
visit frequencies are the relative weights `w_α = ∑_β w_αβ / ∑ w` of the nodes. The hypothesis
`connected` asks for a path of positive length from each node to each node, itself included, and so
excludes a single node without a link to itself, from which the link walk has no step. -/
theorem isSteadyState_linkWalk_iff {w : V → V → ℝ} (nonneg : ∀ α β, 0 ≤ w α β)
    (undirected : ∀ α β, w α β = w β α)
    (connected : ∀ α β, Relation.TransGen (fun x y => 0 < w x y) α β) (nonempty : Nonempty V)
    (p : V → ℝ) : IsSteadyState (linkWalk w) p ↔ ∀ α, p α = ∑ β, relativeWeight w α β :=
  Rosvall2009.isSteadyState_linkWalk_iff nonneg undirected connected nonempty p

/-- **Equation (5)**: the map equation of an undirected network, with the relative weights `w_α` of
the nodes, `w_i` of the modules and `w_{i↷}` of the links that exit the modules. -/
theorem equation5 {w : V → V → ℝ} (nonneg : ∀ α β, 0 ≤ w α β) {rel : V → ℝ}
    (hrel : ∀ α, rel α = ∑ β, relativeWeight w α β) {exit : ι → ℝ} {c : V → ι}
    (hexit : ∀ i, exit i = ∑ α with c α = i, ∑ β with c β ≠ i, relativeWeight w α β) :
    codelength (linkWalk w) rel c =
      (∑ i, exit i) * Real.logb 2 (∑ i, exit i) - 2 * ∑ i, exit i * Real.logb 2 (exit i)
        - ∑ α, rel α * Real.logb 2 (rel α)
        + ∑ i, (exit i + ∑ α with c α = i, rel α) *
          Real.logb 2 (exit i + ∑ α with c α = i, rel α) := Rosvall2009.equation5 nonneg hrel hexit

/-- The random surfer with uniform teleportation is an irreducible and aperiodic Markov chain, some
power of its transition matrix being positive, and it has a unique steady state. -/
theorem surfer_isPrimitive [DecidableEq V] [Nonempty V] {w : V → V → ℝ} (nonneg : ∀ α β, 0 ≤ w α β)
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1) :
    surfer τ (uniform V) w ∈ Matrix.rowStochastic ℝ V ∧ (surfer τ (uniform V) w).IsPrimitive ∧
      ∃! p, IsSteadyState (surfer τ (uniform V) w) p := Rosvall2009.surfer_isPrimitive nonneg hτ hτ'

/-- The random surfer has a unique steady state for all teleportation weights `t`, also when some of
them are `0`. -/
theorem existsUnique_isSteadyState_surfer {w : V → V → ℝ} (nonneg : ∀ α β, 0 ≤ w α β) {τ : ℝ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1) {t : V → ℝ} (ht : ∀ α, 0 ≤ t α) (sum_t : ∑ α, t α = 1) :
    ∃! p, IsSteadyState (surfer τ t w) p :=
  Rosvall2009.existsUnique_isSteadyState_surfer nonneg hτ hτ' ht sum_t

/-- The power iteration from the uniform distribution converges to the steady state `p`, its
stopping rule is met for every threshold `ε`, and the distribution at which it stops is within
`ε (1 - τ) / τ` of `p`. -/
theorem powerStep_converges {w : V → V → ℝ} (nonneg : ∀ α β, 0 ≤ w α β) {τ : ℝ} (hτ : 0 < τ)
    (hτ' : τ ≤ 1) {p : V → ℝ} (hp : IsSteadyState (surfer τ (uniform V) w) p) :
    (∀ α, Tendsto (fun k => (powerStep τ w)^[k] (uniform V) α) atTop (𝓝 (p α))) ∧
    (∀ ε > 0, ∃ k, ∑ α, |(powerStep τ w)^[k + 1] (uniform V) α - (powerStep τ w)^[k] (uniform V) α|
      < ε) ∧
    ∀ ε k, ∑ α, |(powerStep τ w)^[k + 1] (uniform V) α - (powerStep τ w)^[k] (uniform V) α| < ε →
      ∑ α, |(powerStep τ w)^[k + 1] (uniform V) α - p α| ≤ ε * (1 - τ) / τ :=
  Rosvall2009.powerStep_converges nonneg hτ hτ' hp

/-- As `τ → 0`, the random surfer gets trapped in a cluster `C` that does not point back into the
bulk of the network: when every node leads to `C` along the links, no link leaves `C`, and every
node of `C` has a link, the visit frequencies of the nodes outside `C` tend to `0`. From a node of
`C` without a link the surfer would teleport back into the bulk. -/
theorem tendsto_trapped {w : V → V → ℝ} (nonneg : ∀ α β, 0 ≤ w α β) {C : Set V}
    (closed : ∀ α ∈ C, ∀ β ∉ C, w α β = 0) (outlink : ∀ α ∈ C, ∃ β, w α β ≠ 0)
    (reach : ∀ α, ∃ β ∈ C, Relation.ReflTransGen (fun x y => 0 < w x y) α β) {p : ℝ → V → ℝ}
    (hp : ∀ τ, 0 < τ → τ ≤ 1 → IsSteadyState (surfer τ (uniform V) w) (p τ)) {α : V} (hα : α ∉ C) :
    Tendsto (fun τ => p τ α) (𝓝[>] 0) (𝓝 0) :=
  Rosvall2009.tendsto_trapped nonneg closed outlink reach hp hα

omit [Fintype ι] in
/-- **Equation (6)**: the exit probability of a module with `n_i` of the `n` nodes, under uniform
teleportation. The link weights are those of `outlinks`: normalized, and uniform for a node without
outgoing links. -/
theorem equation6 (w : V → V → ℝ) (τ : ℝ) (p : V → ℝ) (c : V → ι) (i : ι) :
    exitRate (stepRate (surfer τ (uniform V) w) p) c i =
      τ * ((Fintype.card V - #{α | c α = i}) / Fintype.card V) * ∑ α with c α = i, p α +
        (1 - τ) * ∑ α with c α = i, ∑ β with c β ≠ i, p α * outlinks w (uniform V) α β :=
  Rosvall2009.equation6 w τ p c i

omit [Fintype ι] in
/-- **Equation (7)**: the exit probability of a module with the teleportation weights `t`, which are
also the link weights of a node without outgoing links. -/
theorem equation7 (w : V → V → ℝ) (τ : ℝ) {t : V → ℝ} (sum_t : ∑ α, t α = 1) (p : V → ℝ)
    (c : V → ι) (i : ι) :
    exitRate (stepRate (surfer τ t w) p) c i =
      τ * (1 - ∑ α with c α = i, t α) * ∑ α with c α = i, p α +
        (1 - τ) * ∑ α with c α = i, ∑ β with c β ≠ i, p α * outlinks w t α β :=
  Rosvall2009.equation7 w τ sum_t p c i

end MapEquation

/-! ### Section 4: the map equation compared with modularity -/

section Comparison

variable {V ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The two networks of **Figure 3** have `20` links, two of which point the other way in each of
the four modules, and no other difference. The modules have equal weights inside, and equal total
in- and out-weights. In the network of (c) and (d) no movement along the links is longer than one
step. -/
theorem figure3_networks :
    flowLinks.Nodup ∧ flowLinks.length = 20 ∧ sourceSinkLinks.Nodup ∧ sourceSinkLinks.length = 20 ∧
    (∀ i, #{e ∈ flowLinks.toFinset \ sourceSinkLinks.toFinset |
        fourModules e.1 = i ∧ fourModules e.2 = i ∧ e.swap ∈ sourceSinkLinks} = 2) ∧
    #(flowLinks.toFinset \ sourceSinkLinks.toFinset) = 8 ∧
    (∀ links ∈ [flowLinks, sourceSinkLinks], ∀ i,
      ∑ α with fourModules α = i, ∑ β with fourModules β = i, ofLinks links α β = 4 ∧
      ∑ α with fourModules α = i, ∑ β, ofLinks links α β = 5 ∧
      ∑ β with fourModules β = i, ∑ α, ofLinks links α β = 5) ∧
    IsSourceSink (ofLinks sourceSinkLinks) := Rosvall2009.figure3_networks

/-- The modularity in **Figure 3**: `0.55` for the four modules and `0` for one module, in both
networks, and no partition has a larger modularity than the four modules. -/
theorem figure3_modularity : ∀ links ∈ [flowLinks, sourceSinkLinks],
    modularity (ofLinks links) fourModules = 0.55 ∧
    modularity (ofLinks links) (fun _ => ()) = 0 ∧
    ∀ c : Fin 16 → ι, modularity (ofLinks links) c ≤ modularity (ofLinks links) fourModules :=
  Rosvall2009.figure3_modularity

/-- **Figure 3**(a) and (b), with `τ = 0.15`: `L = 3.33` bits for the four modules, `L = 3.94` bits
for one module, and the four modules minimize the map equation. -/
theorem figure3_flow {p : Fin 16 → ℝ}
    (hp : IsSteadyState (surfer 0.15 (uniform (Fin 16)) (ofLinks flowLinks)) p) :
    |codelength (surfer 0.15 (uniform (Fin 16)) (ofLinks flowLinks)) p fourModules - 3.33| < 0.005 ∧
    |codelength (surfer 0.15 (uniform (Fin 16)) (ofLinks flowLinks)) p (fun _ => ()) - 3.94|
      < 0.005 ∧
    ∀ c : Fin 16 → ι,
      codelength (surfer 0.15 (uniform (Fin 16)) (ofLinks flowLinks)) p fourModules ≤
        codelength (surfer 0.15 (uniform (Fin 16)) (ofLinks flowLinks)) p c :=
  Rosvall2009.figure3_flow hp

/-- **Figure 3**(c) and (d), with `τ = 0.15`: `L = 4.58` bits for the four modules, `L = 3.93` bits
for one module, and one module minimizes the map equation. -/
theorem figure3_sourceSink {p : Fin 16 → ℝ}
    (hp : IsSteadyState (surfer 0.15 (uniform (Fin 16)) (ofLinks sourceSinkLinks)) p) :
    |codelength (surfer 0.15 (uniform (Fin 16)) (ofLinks sourceSinkLinks)) p fourModules - 4.58|
      < 0.005 ∧
    |codelength (surfer 0.15 (uniform (Fin 16)) (ofLinks sourceSinkLinks)) p (fun _ => ()) - 3.93|
      < 0.005 ∧
    ∀ c : Fin 16 → ι,
      codelength (surfer 0.15 (uniform (Fin 16)) (ofLinks sourceSinkLinks)) p (fun _ => ()) ≤
        codelength (surfer 0.15 (uniform (Fin 16)) (ofLinks sourceSinkLinks)) p c :=
  Rosvall2009.figure3_sourceSink hp

/-- In the network "flow" the walker switches between the four modules on fewer than one step in
four; in the network "source-sink" it does so on more than one step in two, and the modules have a
high flow between them. The paper says this of any partition of the network "source-sink" into
several modules, without a precise meaning of "high". -/
theorem figure3_flow_between :
    (∀ p, IsSteadyState (surfer 0.15 (uniform (Fin 16)) (ofLinks flowLinks)) p →
      ∑ i, exitRate (stepRate (surfer 0.15 (uniform (Fin 16)) (ofLinks flowLinks)) p) fourModules i
        < 1 / 4) ∧
    ∀ p, IsSteadyState (surfer 0.15 (uniform (Fin 16)) (ofLinks sourceSinkLinks)) p →
      1 / 2 <
        ∑ i, exitRate (stepRate (surfer 0.15 (uniform (Fin 16)) (ofLinks sourceSinkLinks)) p)
          fourModules i := Rosvall2009.figure3_flow_between

/-- No partition brings the map equation below the entropy rate of the walk, the mean entropy of the
next position given the current one. -/
theorem entropyRate_le_codelength [Fintype V] {P : Matrix V V ℝ} (hP : ∀ α β, 0 ≤ P α β)
    (hP' : ∀ α, ∑ β, P α β = 1) {p : V → ℝ} (hp : IsSteadyState P p) (c : V → ι) :
    ∑ α, p α * entropy (P α) ≤ codelength P p c := Rosvall2009.entropyRate_le_codelength hP hP' hp c

/-- A network without a pattern of flow has its minimum at one single module: when the next position
of the walker does not depend on the current one, no partition has a shorter description. -/
theorem codelength_one_module_le [Fintype V] {P : Matrix V V ℝ} {p : V → ℝ} (hp : IsSteadyState P p)
    (independent : ∀ α β, P α β = p β) (c : V → ι) :
    codelength P p (fun _ => ()) ≤ codelength P p c :=
  Rosvall2009.codelength_one_module_le hp independent c

/-- That every node is a source or a sink does not suffice for this: some network of `96` nodes
whose links allow no movement longer than one step has a partition into `48` modules with a shorter
description than one single module. -/
theorem exists_sourceSink_codelength_lt :
    ∃ links : List (Fin 96 × Fin 96), IsSourceSink (ofLinks links) ∧
      ∃ c : Fin 96 → Fin 48, ∀ p, IsSteadyState (surfer 0.15 (uniform (Fin 96)) (ofLinks links)) p →
        codelength (surfer 0.15 (uniform (Fin 96)) (ofLinks links)) p c <
          codelength (surfer 0.15 (uniform (Fin 96)) (ofLinks links)) p (fun _ => ()) :=
  Rosvall2009.exists_sourceSink_codelength_lt

/-- Modularity is a one-step measure of movement: on an undirected network with positive total
weight, it is the probability that a walker at a node drawn from the relative weights `p` is in the
same module before and after a step, minus this probability for two independent positions. Isolated
nodes have `p α = 0`, so the walk takes place on the nodes of positive degree. Without any link `p`
is zero, not a probability vector, and the identity reads `0 = 0`. -/
theorem modularity_eq_one_step [Fintype V] {w : V → V → ℝ} (nonneg : ∀ α β, 0 ≤ w α β)
    (undirected : ∀ α β, w α β = w β α) {p : V → ℝ} (hp : ∀ α, p α = ∑ β, relativeWeight w α β)
    (c : V → ι) :
    modularity w c = ∑ i, (∑ α with c α = i, ∑ β with c β = i, stepRate (linkWalk w) p α β -
      moduleVisit p c i * moduleVisit p c i) :=
  Rosvall2009.modularity_eq_one_step nonneg undirected hp c

end Comparison

/-! ### Section 5: the search algorithm -/

section Search

variable {V ι : Type*} [Fintype V]

/-- What the search algorithm minimizes is the map equation of the walk. -/
theorem length_ofWalk [Fintype ι] [DecidableEq ι] (P : Matrix V V ℝ) (p : V → ℝ)
    (w : V → V → ℝ) (c : V → ι) : (Flow.ofWalk P p w).length c = codelength P p c :=
  Rosvall2009.Flow.length_ofWalk P p w c

/-- The turns of the nodes stop: for all orders there is a number of rounds after which no move
decreases the map equation, whichever of several equal decreases is chosen. -/
theorem localMoving_stops (F : Flow V) {orders : ℕ → List V} (h : ∀ t, IsOrder (orders t))
    (c₀ : V → V) :
    ∃ T, ∀ t ≥ T, ∀ c, Turns F ((List.range t).flatMap orders) c₀ c → IsLocalMin F c :=
  Rosvall2009.localMoving_stops F h c₀

open scoped Classical in
/-- The rebuilt network measures the changes of the map equation: between two partitions of its
nodes, the modules of `M`, the difference is that of the two partitions of the original nodes. -/
theorem length_rebuild_sub [Fintype ι] {F : Flow V} (visit : ∀ α, 0 ≤ F.visit α)
    (step : ∀ α β, 0 ≤ F.step α β) (M : Setoid V) (d d' : Quotient M → ι) :
    (F.rebuild M).length d' - (F.rebuild M).length d =
      F.length (fun α => d' ⟦α⟧) - F.length (fun α => d ⟦α⟧) :=
  Rosvall2009.length_rebuild_sub visit step M d d'

/-- Modules that merge are never separated again, and a level that changes the partition decreases
the map equation. -/
theorem level_cases {F : Flow V} (visit : ∀ α, 0 ≤ F.visit α) (step : ∀ α β, 0 ≤ F.step α β)
    {M M' : Setoid V} (h : Level F M M') :
    M ≤ M' ∧ (M' = M ∨ F.lengthOf M' < F.lengthOf M) := Rosvall2009.level_cases visit step h

/-- The hierarchical rebuilding stops: on a network of `n` nodes, nothing changes from the level
`n - 1` on, whatever the orders and the choices. -/
theorem levels_stop {F : Flow V} (visit : ∀ α, 0 ≤ F.visit α) (step : ∀ α β, 0 ≤ F.step α β)
    {H : ℕ → Setoid V} (hH : ∀ k, Level F (H k) (H (k + 1))) {k : ℕ} (hk : Fintype.card V ≤ k + 1) :
    H (k + 1) = H k := Rosvall2009.levels_stop visit step hH hk

/-- The core algorithm has a result on every network. -/
theorem exists_coreAlgorithm {F : Flow V} (visit : ∀ α, 0 ≤ F.visit α)
    (step : ∀ α β, 0 ≤ F.step α β) : ∃ M, CoreAlgorithm F M :=
  Rosvall2009.exists_coreAlgorithm visit step

/-- The submodule movements and the single-node movements can be carried out from every partition
`M`, for all submodules `S`, and they decrease the map equation or change nothing. -/
theorem movements_cases {F : Flow V} (visit : ∀ α, 0 ≤ F.visit α) (step : ∀ α β, 0 ≤ F.step α β)
    {S M : Setoid V} (hS : S ≤ M) : (∃ M', Movements F S M M') ∧
      ∀ M', Movements F S M M' → M' = M ∨ F.lengthOf M' < F.lengthOf M :=
  Rosvall2009.movements_cases visit step hS

/-- The extensions, repeated as long as the clustering is improved, stop: after some number of
repetitions nothing changes, whatever the submodules, the orders and the choices. -/
theorem movements_stop {F : Flow V} (visit : ∀ α, 0 ≤ F.visit α) (step : ∀ α β, 0 ≤ F.step α β)
    {H : ℕ → Setoid V} (hH : ∀ k, ∃ S, Movements F S (H k) (H (k + 1))) :
    ∃ T, ∀ t ≥ T, H t = H T := Rosvall2009.movements_stop visit step hH

/-- The single-node movements can improve on the core algorithm: on some undirected network, applied
to a result of the core algorithm, they decrease the map equation. -/
theorem exists_movements_lt : ∃ (w : Fin 8 → Fin 8 → ℝ) (p : Fin 8 → ℝ), (∀ α β, 0 ≤ w α β) ∧
    (∀ α β, w α β = w β α) ∧ IsSteadyState (linkWalk w) p ∧
    ∃ M M', CoreAlgorithm (Flow.ofWalk (linkWalk w) p w) M ∧
      Movements (Flow.ofWalk (linkWalk w) p w) ⊥ M M' ∧
      (Flow.ofWalk (linkWalk w) p w).lengthOf M' < (Flow.ofWalk (linkWalk w) p w).lengthOf M :=
  Rosvall2009.exists_movements_lt

/-- The submodule movements can improve on the core algorithm: on some undirected network, the
submodules `S` that the algorithm finds in the modules of a result `M` of the core algorithm can be
moved so that the map equation decreases. -/
theorem exists_submodule_movements_lt : ∃ (w : Fin 9 → Fin 9 → ℝ) (p : Fin 9 → ℝ),
    (∀ α β, 0 ≤ w α β) ∧ (∀ α β, w α β = w β α) ∧ IsSteadyState (linkWalk w) p ∧
    ∃ M S M', CoreAlgorithm (Flow.ofWalk (linkWalk w) p w) M ∧ IsSubmodules w M S ∧
      Movements (Flow.ofWalk (linkWalk w) p w) S M M' ∧
      (Flow.ofWalk (linkWalk w) p w).lengthOf M' < (Flow.ofWalk (linkWalk w) p w).lengthOf M :=
  Rosvall2009.exists_submodule_movements_lt

end Search

end Rosvall2009Challenge
