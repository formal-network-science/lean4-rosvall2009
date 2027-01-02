module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Logic.Relation
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Setoid.Basic

/-! # Rosvall, Axelsson, Bergstrom 2009: the statements of record

M. Rosvall, D. Axelsson, C. T. Bergstrom, *The map equation*, Eur. Phys. J. Special Topics 178
(2009), 13-23, <https://doi.org/10.1140/epjst/e2010-01179-1>.

## Conventions

- A network has finitely many nodes and a matrix `w` of real weights, `w α β` for the link from `α`
  to `β`. A partition into modules is a labelling `c` of the nodes. A label that no node has is an
  empty module, which contributes `0` to the map equation.
- Logarithms are in base 2, with `0 log 0 = 0`, and division by zero is zero.
- A codeword is a list of bits. A two-level code has an index codebook, with a codeword per module,
  and a codebook per module, with a codeword per node of the module and one for the exit. The index
  codeword of a module and its exit codeword are used at the rate `q_i`, which may be `0`.
- `p` is a steady state of the walk: `L(M)` is `codelength P p c`, with the exit probabilities
  `q_i` that `P` and `p` determine.
- The random surfer teleports from a node without outgoing links with probability `1`. In Eqs. (6)
  and (7) the link weights are normalized, and those of such a node are the teleportation weights
  (`outlinks`); with weights `0` the equations fail at such a node.
- The search algorithm is a relation: the paper leaves the order of the nodes and the choice between
  equal decreases free, and the theorems hold for all choices.

## The statements

- Section 2: a prefix-free code can be decoded from its concatenated codewords, and so can the
  two-level description of a walk, whose length per step tends almost surely to the mean codeword
  length, weighted by the rates of use, if the walk is irreducible. The figures: the walk of Fig. 1
  in `314` and in `243` bits, the codebooks of Figs. 1 and 2, the mean lengths `4.53`, `3.09` and
  `6.53`, and the minimality of the four modules, among all partitions, for the Huffman codes and
  for the map equation. Two codebooks printed in Fig. 1(c) are not prefix-free; those of Fig. 2 are.
  When a module is divided, the length for the transitions between modules does not decrease; the
  length for the movements within modules increases for a particular refinement of the four modules
  into five (`figure2_module_length_lt`). The paper states that it decreases with the number of
  modules, for the partitions that it plots and does not specify. A Huffman code is
  optimal among the codes with one codeword per location; for a list of distant locations, a code for
  pairs can be shorter (`exists_pair_code_lt`).
- Section 3: Shannon's bound, the map equation as a lower bound of the mean length of every binary
  prefix-free two-level code with one codeword per symbol, codebooks that take at most one more bit
  per codeword on average, Eqs. (4), (5), (6), (7), the visit rates of an undirected network, the
  unique steady state of the random surfer, the power iteration, and the trapping of the surfer as
  `τ → 0`.
- Section 4: the values and the optimal partitions of Fig. 3, for the map equation and for the
  modularity. The paper states that a network whose links induce no pattern of flow always has its
  minimum at one single module. This fails for a source-sink network of disjoint links
  (`exists_sourceSink_codelength_lt`). It holds when successive positions of the walker are
  independent (`codelength_one_module_le`); in general no partition goes below the entropy rate of
  the walk (`entropyRate_le_codelength`).
- Section 5: the search algorithm stops, whatever the orders and the choices; the rebuilt network
  measures the same changes of the map equation; modules that are joined stay joined; each level and
  each of the two extensions decreases the map equation or changes nothing, the repetition of the
  extensions stops, and each of the two can improve on the core algorithm. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS

namespace Rosvall2009

open Finset

/-! ### The map equation -/

section MapEquation

variable {V ι σ : Type*} [Fintype V] [Fintype ι] [DecidableEq ι] [Fintype σ]

/-- The entropy `H(X) = -∑ p_i log p_i` of a random variable whose states occur with the frequencies
`p`, in bits: the logarithm is in base 2, and `0 log 0 = 0`. -/
noncomputable def entropy (p : σ → ℝ) : ℝ := -∑ s, p s * Real.logb 2 (p s)

/-- `∑_{α ∈ i} p_α`: the fraction of time that the walker spends in the module `i` of the partition
that puts each node `α` in the module `c α`, when it visits `α` at the rate `p α`. -/
def moduleVisit (p : V → ℝ) (c : V → ι) (i : ι) : ℝ := ∑ α with c α = i, p α

/-- `q_{i↷}`: the probability per step to exit the module `i`, when the walker steps from `α` to `β`
at the rate `f α β`. -/
def exitRate (f : V → V → ℝ) (c : V → ι) (i : ι) : ℝ := ∑ α with c α = i, ∑ β with c β ≠ i, f α β

/-- `H(𝒬)`, Eq. (2): the entropy of the index codebook, whose names are used at the rates `q`. -/
noncomputable def indexEntropy (q : ι → ℝ) : ℝ :=
  -∑ i, q i / (∑ j, q j) * Real.logb 2 (q i / ∑ j, q j)

/-- `H(𝒫^i)`, Eq. (3): the entropy of the codebook of the module `i`, whose names are the nodes of
the module, used at the rates `p`, and the exit, used at the rate `q i`. -/
noncomputable def moduleEntropy (p : V → ℝ) (q : ι → ℝ) (c : V → ι) (i : ι) : ℝ :=
  -(q i / (q i + ∑ β with c β = i, p β) * Real.logb 2 (q i / (q i + ∑ β with c β = i, p β))) -
    ∑ α with c α = i, p α / (q i + ∑ β with c β = i, p β) *
      Real.logb 2 (p α / (q i + ∑ β with c β = i, p β))

/-- The map equation, Eq. (1): `L(M) = q_↷ H(𝒬) + ∑_i p_↻^i H(𝒫^i)`, for the visit rates `p`, the
exit probabilities `q` and the partition `c`. The index codebook is used at the rate
`q_↷ = ∑_i q_{i↷}`, and that of the module `i` at the rate `p_↻^i = ∑_{α ∈ i} p_α + q_{i↷}`. -/
noncomputable def mapEquation (p : V → ℝ) (q : ι → ℝ) (c : V → ι) : ℝ :=
  (∑ i, q i) * indexEntropy q + ∑ i, (moduleVisit p c i + q i) * moduleEntropy p q c i

/-- The rate `p_α P_αβ` at which a walker with transition probabilities `P` that visits the nodes at
the rates `p` steps from `α` to `β`. -/
def stepRate (P : Matrix V V ℝ) (p : V → ℝ) (α β : V) : ℝ := p α * P α β

/-- `L(M)` for a walker with transition probabilities `P` and visit rates `p`. -/
noncomputable def codelength (P : Matrix V V ℝ) (p : V → ℝ) (c : V → ι) : ℝ :=
  mapEquation p (exitRate (stepRate P p) c) c

/-- `p` is a steady state of the walk with transition probabilities `P`: a probability vector that a
step of the walk leaves unchanged. -/
def IsSteadyState (P : Matrix V V ℝ) (p : V → ℝ) : Prop :=
  (∀ α, 0 ≤ p α) ∧ ∑ α, p α = 1 ∧ ∀ β, ∑ α, p α * P α β = p β

end MapEquation

/-! ### Describing a walk with codebooks -/

section Codes

variable {V ι σ Ω : Type*}

/-- `w` gives each name its codeword, and the code is prefix-free: the codeword of a name is not a
prefix of the codeword of another name. -/
def IsPrefixCode (w : σ → List Bool) : Prop := ∀ a b, w a <+: w b → a = b

/-- The names of the codebook of the module `i`: its nodes, and the exit (`none`). Each module has
an exit codeword, used at the rate `q_i`, also when the walker never exits it. -/
abbrev ModuleName (c : V → ι) (i : ι) : Type _ := Option {α // c α = i}

variable [DecidableEq ι]

/-- The part of the two-level description of a walk that follows a visit to `α`. For each further
node, if the walker has left its module, the exit codeword of that module and the codeword of the
new module in the index codebook come first; then comes the codeword of the node in the codebook of
its module. -/
def describeFrom (c : V → ι) (index : ι → List Bool)
    (book : (i : ι) → ModuleName c i → List Bool) : V → List V → List Bool
  | _, [] => []
  | α, β :: walk =>
    (if c β = c α then [] else book (c α) none ++ index (c β)) ++ book (c β) (some ⟨β, rfl⟩) ++
      describeFrom c index book β walk

/-- The two-level description of a walk: the codeword of the first module in the index codebook, the
codeword of the first node in the codebook of that module, and then `describeFrom`. -/
def describe (c : V → ι) (index : ι → List Bool)
    (book : (i : ι) → ModuleName c i → List Bool) : List V → List Bool
  | [] => []
  | α :: walk => index (c α) ++ book (c α) (some ⟨α, rfl⟩) ++ describeFrom c index book α walk

/-- `X` is a random walk with transition probabilities `P` on a probability space `(Ω, ℙ)`: for some
starting distribution `μ`, the walk follows the nodes `x 0, …, x N` with probability
`μ (x 0) P (x 0) (x 1) ⋯ P (x (N - 1)) (x N)`. -/
def IsWalk [Fintype V] [MeasurableSpace Ω] (ℙ : MeasureTheory.Measure Ω) (P : Matrix V V ℝ)
    (X : ℕ → Ω → V) : Prop :=
  (∀ k α, MeasurableSet {ω | X k ω = α}) ∧ ∃ μ : V → ℝ, (∀ α, 0 ≤ μ α) ∧ ∑ α, μ α = 1 ∧
    ∀ (N : ℕ) (x : Fin (N + 1) → V), ℙ {ω | ∀ k : Fin (N + 1), X k ω = x k} =
      ENNReal.ofReal (μ (x 0) * ∏ k : Fin N, P (x k.castSucc) (x k.succ))

/-- The first `N + 1` nodes of a walk. -/
def firstNodes (X : ℕ → Ω → V) (N : ℕ) (ω : Ω) : List V := (List.range (N + 1)).map fun k => X k ω

/-- The mean number of bits per step of a two-level description: the lengths of the codewords
weighted by the rates of their use, `q i` for the codeword of the module `i` in the index codebook
and for the exit from `i`, and `p α` for the node `α`. -/
def bitsPerStep [Fintype V] [Fintype ι] (p : V → ℝ) (q : ι → ℝ) (c : V → ι) (index : ι → List Bool)
    (book : (i : ι) → ModuleName c i → List Bool) : ℝ :=
  ∑ i, q i * (index i).length + (∑ α, p α * (book (c α) (some ⟨α, rfl⟩)).length +
    ∑ i, q i * (book i none).length)

end Codes

/-! ### Networks and their random walks -/

section Networks

variable {V ι : Type*} [Fintype V]

/-- The links of a network drawn at random from a node in proportion to their weights: `w_αβ`
divided by the total weight of the links that leave `α`. From a node without outgoing links the
walker teleports, so its row is the distribution `t` of the teleportation: with weights `0` there,
Eqs. (6) and (7) would fail at such a node. Each row has sum one. -/
noncomputable def outlinks (w : V → V → ℝ) (t : V → ℝ) (α β : V) : ℝ :=
  open scoped Classical in if ∑ γ, w α γ = 0 then t β else w α β / ∑ γ, w α γ

/-- The random surfer with teleportation probability `τ` and teleportation weights `t`: with
probability `1 - τ` it follows a link from the node it occupies, drawn in proportion to the weights;
with the remaining probability `τ`, or with probability `1` if the node has no outgoing link, it
teleports to a node drawn from `t`. -/
noncomputable def surfer (τ : ℝ) (t : V → ℝ) (w : V → V → ℝ) : Matrix V V ℝ := fun α β =>
  open scoped Classical in if ∑ γ, w α γ = 0 then t β else
    (1 - τ) * (w α β / ∑ γ, w α γ) + τ * t β

/-- The uniform distribution on the nodes. -/
noncomputable def uniform (V : Type*) [Fintype V] (_ : V) : ℝ := 1 / Fintype.card V

/-- One iteration of the power method of the paper: a fraction `1 - τ` of the probability `x α` at
each node with outgoing links is distributed to its neighbours in proportion to the weights, and the
remaining probability uniformly to all the nodes. -/
noncomputable def powerStep (τ : ℝ) (w : V → V → ℝ) (x : V → ℝ) (β : V) : ℝ :=
  let moved (α β : V) : ℝ := (1 - τ) * x α * (w α β / ∑ γ, w α γ)
  ∑ α, moved α β + (1 - ∑ α, ∑ γ, moved α γ) / Fintype.card V

/-- The random walk on an undirected network, with symmetric weights `w`: from `α` the walker
follows a link drawn in proportion to the weights. -/
noncomputable def linkWalk (w : V → V → ℝ) : Matrix V V ℝ := fun α β => w α β / ∑ γ, w α γ

/-- The relative weight `w_αβ / ∑ w` of the link end of `α` towards `β`. In an undirected network
each link is counted from both of its ends, so the total is twice the total weight of the links; a
self-loop has both of its ends at its node. -/
noncomputable def relativeWeight (w : V → V → ℝ) (α β : V) : ℝ := w α β / ∑ γ, ∑ δ, w γ δ

/-- The modularity of a partition of a weighted and directed network, Eq. (8):
`Q = ∑_i (w_ii / w - w_i^in w_i^out / w²)`. -/
noncomputable def modularity [Fintype ι] [DecidableEq ι] (w : V → V → ℝ) (c : V → ι) : ℝ :=
  ∑ i, ((∑ α with c α = i, ∑ β with c β = i, w α β) / (∑ α, ∑ β, w α β) -
    (∑ β with c β = i, ∑ α, w α β) * (∑ α with c α = i, ∑ β, w α β) / (∑ α, ∑ β, w α β) ^ 2)

/-- No movement along the links of the network is longer than one step: a node that a link enters
has no outgoing link. -/
def IsSourceSink (w : V → V → ℝ) : Prop := ∀ α β γ, w α β ≠ 0 → w β γ = 0

end Networks

/-! ### The search algorithm -/

section Search

variable {V ι : Type*}

/-- What the search algorithm knows of a network: the visit rates of the nodes, the rates of the
steps from node to node, and which nodes a link joins. -/
@[ext]
structure Flow (V : Type*) where
  /-- `p_α`, the visit rate of `α`. -/
  visit : V → ℝ
  /-- The rate of the steps from `α` to `β`. -/
  step : V → V → ℝ
  /-- A link joins `α` and `β`. -/
  Linked : V → V → Prop

/-- The network of a walker with transition probabilities `P` and visit rates `p` along the links of
weights `w`. -/
def Flow.ofWalk (P : Matrix V V ℝ) (p : V → ℝ) (w : V → V → ℝ) : Flow V where
  visit := p
  step := stepRate P p
  Linked α β := w α β ≠ 0 ∨ w β α ≠ 0

/-- The map equation for the partition `c` of the nodes of `F`. -/
noncomputable def Flow.length [Fintype V] [Fintype ι] (F : Flow V) (c : V → ι) : ℝ :=
  open scoped Classical in mapEquation F.visit (exitRate F.step c) c

/-- The network rebuilt with the modules of the partition `M` as its nodes. -/
noncomputable def Flow.rebuild [Fintype V] (F : Flow V) (M : Setoid V) : Flow (Quotient M) :=
  open scoped Classical in
  { visit := fun A => ∑ α with (⟦α⟧ : Quotient M) = A, F.visit α
    step := fun A B => ∑ α with (⟦α⟧ : Quotient M) = A, ∑ β with (⟦β⟧ : Quotient M) = B, F.step α β
    Linked := fun A B => ∃ α β, (⟦α⟧ : Quotient M) = A ∧ (⟦β⟧ : Quotient M) = B ∧ F.Linked α β }

variable [Fintype V]

open scoped Classical in
/-- The partition `c` after the node `α` is moved to the module of the node `β`. -/
noncomputable def moveTo (c : V → V) (α β : V) : V → V := Function.update c α (c β)

/-- A turn of the node `α`: it is moved to the neighbouring module that gives the largest decrease
of the map equation; if no move gives a decrease, it stays in its module. -/
inductive Turn (F : Flow V) (c : V → V) (α : V) : (V → V) → Prop
  | move (β : V) (linked : F.Linked α β) (decrease : F.length (moveTo c α β) < F.length c)
      (largest : ∀ γ, F.Linked α γ → F.length (moveTo c α β) ≤ F.length (moveTo c α γ)) :
      Turn F c α (moveTo c α β)
  | stay (none : ∀ β, F.Linked α β → F.length c ≤ F.length (moveTo c α β)) : Turn F c α c

/-- The turns of the nodes of a list, one after the other, from the partition `c` to `c'`. -/
inductive Turns (F : Flow V) : List V → (V → V) → (V → V) → Prop
  | nil (c : V → V) : Turns F [] c c
  | cons {α : V} {l : List V} {c c' c'' : V → V} (head : Turn F c α c') (tail : Turns F l c' c'') :
      Turns F (α :: l) c c''

/-- A sequential order of the nodes: a list of all of them, each once. -/
def IsOrder (σ : List V) : Prop := σ.Nodup ∧ ∀ α, α ∈ σ

/-- No move of a node to a neighbouring module decreases the map equation. -/
def IsLocalMin (F : Flow V) (c : V → V) : Prop :=
  ∀ α β, F.Linked α β → F.length c ≤ F.length (moveTo c α β)

/-- From the partition `c`, all the nodes have their turns, again and again, each time in a new
order, until no move decreases the map equation; the partition is then `c'`. -/
def LocalMoving (F : Flow V) (c c' : V → V) : Prop :=
  ∃ orders : List (List V), (∀ σ ∈ orders, IsOrder σ) ∧ Turns F orders.flatten c c' ∧
    IsLocalMin F c'

open scoped Classical in
/-- One level of the algorithm, from the partition `M` to `M'`: the modules of `M` become the nodes
of a rebuilt network, each in a module of its own, and are joined into modules by `LocalMoving`. -/
def Level (F : Flow V) (M M' : Setoid V) : Prop :=
  ∃ c : Quotient M → Quotient M, LocalMoving (F.rebuild M) id c ∧ M' = Setoid.ker fun α => c ⟦α⟧

/-- The hierarchical rebuilding is repeated from the partition `M` until the last level, at `M'`,
changes nothing. -/
def Rebuilding (F : Flow V) (M M' : Setoid V) : Prop :=
  Relation.ReflTransGen (Level F) M M' ∧ Level F M' M'

/-- The core algorithm: `Rebuilding` from the partition into single nodes. -/
def CoreAlgorithm (F : Flow V) (M : Setoid V) : Prop := Rebuilding F ⊥ M

open scoped Classical in
/-- On an undirected network with the weights `w`, the partition `S` gives the submodules of the
modules of `M`: each module is treated as a network on its own, with the links between its nodes,
and the core algorithm is applied to this network. -/
def IsSubmodules (w : V → V → ℝ) (M S : Setoid V) : Prop :=
  S ≤ M ∧ ∀ A : Quotient M,
    let u : {α // (⟦α⟧ : Quotient M) = A} → {α // (⟦α⟧ : Quotient M) = A} → ℝ := fun α β => w α β
    CoreAlgorithm (Flow.ofWalk (linkWalk u) (fun α => ∑ β, relativeWeight u α β) u)
      (S.comap Subtype.val)

open scoped Classical in
/-- The two extensions of the core algorithm, from the partition `M` to `M'`. The partition `S`
divides the modules of `M` into submodules; in the single-node movements they are the nodes. The
submodules are moved back to their modules, so that they form the partition `M`, and the algorithm
is applied again with the submodules freely movable between the modules. Any `S` that divides the
modules is allowed: the submodules that the algorithm finds in each module (`IsSubmodules`), and
those that it finds recursively, with subsubmodules. -/
def Movements (F : Flow V) (S M M' : Setoid V) : Prop :=
  S ≤ M ∧ ∃ c c' : Quotient S → Quotient S, (Setoid.ker fun α => c ⟦α⟧) = M ∧
    LocalMoving (F.rebuild S) c c' ∧ Rebuilding F (Setoid.ker fun α => c' ⟦α⟧) M'

/-- The map equation for a partition given as an equivalence relation. -/
noncomputable def Flow.lengthOf (F : Flow V) (M : Setoid V) : ℝ :=
  open scoped Classical in F.length (Quotient.mk M)

end Search

/-! ### The networks of the figures -/

section Figures

/-- The weights of a directed network on `n` nodes whose links, of weight `1`, are listed. -/
def ofLinks {n : ℕ} (links : List (Fin n × Fin n)) (α β : Fin n) : ℝ :=
  if (α, β) ∈ links then 1 else 0

/-- The network of Fig. 3(a) and (b), labelled "flow". The nodes `0`-`3`, `4`-`7`, `8`-`11`,
`12`-`15` are the green, the red, the orange and the blue ones; in each set the nodes are the top,
the left, the bottom and the right one. -/
def flowLinks : List (Fin 16 × Fin 16) :=
  [(0, 1), (1, 2), (2, 3), (3, 0), (4, 5), (5, 6), (6, 7), (7, 4), (8, 9), (9, 10), (10, 11),
   (11, 8), (12, 13), (13, 14), (14, 15), (15, 12), (3, 5), (6, 8), (9, 15), (12, 2)]

/-- The network of Fig. 3(c) and (d), labelled "source-sink", with the nodes numbered as in
`flowLinks`. -/
def sourceSinkLinks : List (Fin 16 × Fin 16) :=
  [(1, 0), (1, 2), (3, 2), (3, 0), (4, 5), (6, 5), (6, 7), (4, 7), (9, 8), (9, 10), (11, 10),
   (11, 8), (12, 13), (14, 13), (14, 15), (12, 15), (3, 5), (6, 8), (9, 15), (12, 2)]

/-- The four modules of Fig. 3(a) and (c). -/
def fourModules : Fin 16 → Fin 4 := ![0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3]

/-- The links of the network of Figs. 1 and 2, with their weights. The nodes are numbered from the
top of the figure to the bottom. The text does not give the weights: the figure draws the links with
widths in the proportions `1 : 3 : 5 : 7 : 9`, for the weights `1`, `2`, `3`, `4`, `5`. -/
def sampleLinks : List (Fin 25 × Fin 25 × ℕ) :=
  [(0, 1, 4), (0, 4, 4), (1, 2, 3), (1, 4, 5), (1, 7, 4), (2, 3, 3), (2, 6, 5), (2, 9, 4),
   (3, 6, 4), (3, 10, 3), (4, 5, 2), (4, 7, 4), (4, 8, 5), (6, 9, 5), (6, 10, 3), (6, 11, 2),
   (7, 8, 3), (9, 12, 4), (9, 14, 3), (10, 11, 2), (10, 14, 3), (11, 14, 2), (12, 13, 5),
   (12, 15, 3), (12, 16, 5), (13, 16, 4), (14, 18, 2), (15, 16, 2), (15, 20, 2), (16, 17, 4),
   (16, 19, 2), (16, 20, 4), (16, 22, 2), (18, 21, 4), (18, 23, 4), (19, 20, 2), (19, 22, 4),
   (20, 21, 1), (20, 22, 4), (21, 23, 5), (21, 24, 4), (23, 24, 3)]

/-- The symmetric weights of the network of Figs. 1 and 2. -/
def sampleNetwork (α β : Fin 25) : ℝ :=
  ((sampleLinks.map fun e =>
    if (e.1, e.2.1) = (α, β) ∨ (e.1, e.2.1) = (β, α) then e.2.2 else 0).sum : ℕ)

/-- The four modules of Fig. 1(c) and Fig. 2: red `0`, orange `1`, green `2` and blue `3`. -/
def sampleModules : Fin 25 → Fin 4 :=
  ![0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 2, 2, 1, 2, 2, 2, 3, 2, 2, 3, 2, 3, 3]

/-- The codewords of the codebook of Fig. 1(b), as strings of the digits `0` and `1`. -/
def oneLevelWords : Fin 25 → String :=
  !["01011", "0110", "0011", "10111", "1100", "1111100", "1001", "11011", "10000", "0100",
    "11010", "111111", "0111", "10001", "10110", "00010", "1110", "1111101", "10101", "01010",
    "0000", "0010", "10100", "11110", "00011"]

/-- The codewords of the codebook of Fig. 2 (top). They differ from those of Fig. 1(b) at the nodes
`5`, `11`, `15`, `17`, `21` and `24`. -/
def oneLevelWords₂ : Fin 25 → String :=
  !["01011", "0110", "0011", "10111", "1100", "1111110", "1001", "11011", "10000", "0100",
    "11010", "111110", "0111", "10001", "10110", "00101", "1110", "1111111", "10101", "01010",
    "0000", "0001", "10100", "11110", "00100"]

/-- The codewords of the index codebook of Figs. 1(c) and 2. -/
def indexWords : Fin 4 → String := !["111", "0", "10", "110"]

/-- The codewords of the exits from the modules, in Figs. 1(c) and 2. -/
def exitWords : Fin 4 → String := !["0001", "1011", "0001", "000"]

/-- The codewords of the nodes in the module codebooks of Fig. 1(c). -/
def nodeWords : Fin 25 → String :=
  !["001", "01", "110", "011", "11", "0000", "00", "101", "100", "111", "100", "1010", "111",
    "000", "010", "1100", "10", "0010", "00", "1101", "011", "11", "010", "10", "011"]

/-- The codewords of the nodes in the module codebooks of Fig. 2. They differ from those of Fig.
1(c) at the green nodes `13` and `17` and the blue nodes `18` and `24`. -/
def nodeWords₂ : Fin 25 → String :=
  !["001", "01", "110", "011", "11", "0000", "00", "101", "100", "111", "100", "1010", "111",
    "001", "010", "1100", "10", "0000", "01", "1101", "011", "11", "010", "10", "001"]

/-- The bits of a string of the digits `0` and `1`. -/
def bits (s : String) : List Bool := s.toList.map (· == '1')

/-- The module codebooks with the codewords `node` for the nodes and `exit` for the exits. -/
def moduleBooks (exit : Fin 4 → String) (node : Fin 25 → String) (i : Fin 4) :
    ModuleName sampleModules i → List Bool
  | none => bits (exit i)
  | some α => bits (node α)

/-- The nodes that the random walker of Fig. 1(a) visits. -/
def sampleWalk : List (Fin 25) :=
  [5, 4, 1, 7, 8, 7, 1, 2, 3, 6, 2, 6, 9, 12, 13, 16, 12, 13, 12, 16, 20, 16, 13, 12, 16, 12, 16,
   17, 16, 20, 22, 20, 16, 13, 12, 9, 14, 10, 3, 6, 9, 6, 3, 6, 9, 6, 9, 2, 9, 2, 1, 7, 1, 2, 9,
   6, 3, 2, 9, 12, 13, 16, 13, 12, 9, 14, 11, 14, 18, 23, 24]

/-- The bits under the network of Fig. 1(b). -/
def oneLevelBits : String :=
  "1111100110001101101110000110110110001110111100100111001010001111000111100111100010111111\
   0000011101000101111110011111101111101111000001010000001110100010111010010110110101011110\
   0101001001101111001010010010100001101000011011011011011000110100100110111001101000111100\
   01111010001011101001011011111110110101011111000011"

/-- The bits under the network of Fig. 1(c). -/
def twoLevelBits : String :=
  "1110000110110110010101000101100110011000111101110111000101110001111001110000111101111000\
   1010011010011100001110001011101010001100111000110011100111110111110101111101101010001011\
   0111000111101111011101110001000011100010111010101001010111100010011"

end Figures

end Rosvall2009

-- END SHARED DEFINITIONS

namespace Rosvall2009Challenge

open Finset Filter Topology MeasureTheory Rosvall2009

/-! ### Section 2: mapping flow -/

section MappingFlow

variable {V ι : Type*}

/-- Codewords of a prefix-free code, none of them empty, can be sent concatenated without
punctuation and still be unambiguously decoded. -/
theorem flatMap_injective {σ : Type*} {w : σ → List Bool} (hw : IsPrefixCode w)
    (ne : ∀ a, w a ≠ []) : Function.Injective fun l : List σ => l.flatMap w := sorry

/-- The two-level description of a walk can be decoded, when the index codebook and each module
codebook are prefix-free. -/
theorem describe_injective [DecidableEq ι] {c : V → ι} {index : ι → List Bool}
    {book : (i : ι) → ModuleName c i → List Bool} (hindex : IsPrefixCode index)
    (hbook : ∀ i, IsPrefixCode (book i)) : Function.Injective (describe c index book) := sorry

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
      atTop (𝓝 (bitsPerStep p (exitRate (stepRate P p) c) c index book)) := sorry

/-- The rate at which the walker enters a module is the rate at which it exits it. -/
theorem sum_enter_eq_exitRate [Fintype V] [DecidableEq ι] {P : Matrix V V ℝ}
    (hP : ∀ α, ∑ β, P α β = 1) {p : V → ℝ} (hp : IsSteadyState P p) (c : V → ι) (i : ι) :
    ∑ α with c α ≠ i, ∑ β with c β = i, stepRate P p α β = exitRate (stepRate P p) c i := sorry

/-- The codewords for the locations in a region are not longer than those of a global code, for the
lengths of the map equation: the module codebook is used at a rate of at most `1`, so that the
length `-log (p_α / p_↻^i)` for a node of the module `i` is at most the length `-log p_α` in a
single codebook. For the Huffman codes of the sample network, `figure1` compares the codewords; on
other networks a Huffman codeword in a module can be longer than in a single codebook, since the
module codebook also has a codeword for the exit. -/
theorem moduleVisit_add_exitRate_le_one [Fintype V] [DecidableEq ι] {P : Matrix V V ℝ}
    (hP : ∀ α β, 0 ≤ P α β) (hP' : ∀ α, ∑ β, P α β = 1) {p : V → ℝ} (hp : IsSteadyState P p)
    (c : V → ι) (i : ι) : moduleVisit p c i + exitRate (stepRate P p) c i ≤ 1 := sorry

/-- In a uniform code for the `25` nodes each codeword is `⌈log 25⌉ = 5` bits long, the least
possible, and the walk of Fig. 1 takes `71 ⋅ 5 = 355` bits. -/
theorem uniform_code :
    ⌈Real.logb 2 25⌉ = 5 ∧
    (∀ (n : ℕ) (w : Fin 25 → List Bool), Function.Injective w → (∀ α, (w α).length = n) → 5 ≤ n) ∧
    (∃ w : Fin 25 → List Bool, IsPrefixCode w ∧ ∀ α, (w α).length = 5) ∧
    ∀ w : Fin 25 → List Bool, (∀ α, (w α).length = 5) → (sampleWalk.flatMap w).length = 355 := sorry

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
    ∀ α, (bits (nodeWords α)).length < (bits (oneLevelWords α)).length := sorry

/-- The green and the blue module codebook of Fig. 1(c), as printed, are not prefix-free, and the
`243` bits also describe another sequence of nodes. -/
theorem figure1_ambiguous :
    ¬ IsPrefixCode (moduleBooks exitWords nodeWords 2) ∧
    ¬ IsPrefixCode (moduleBooks exitWords nodeWords 3) ∧
    ∃ walk ≠ sampleWalk, describe sampleModules (fun i => bits (indexWords i))
      (moduleBooks exitWords nodeWords) walk = bits twoLevelBits := sorry

/-- The codebooks of **Figure 2** are prefix-free, and their codewords have the lengths of those of
Fig. 1: the codebook of the top, for one module, those of Fig. 1(b), and the codebooks of the
bottom, for the four modules, those of Fig. 1(c). -/
theorem figure2_codebooks :
    IsPrefixCode (fun α => bits (oneLevelWords₂ α)) ∧
    (∀ α, (bits (oneLevelWords₂ α)).length = (bits (oneLevelWords α)).length) ∧
    IsPrefixCode (fun i => bits (indexWords i)) ∧
    (∀ i, IsPrefixCode (moduleBooks exitWords nodeWords₂ i)) ∧
    ∀ α, (bits (nodeWords₂ α)).length = (bits (nodeWords α)).length := sorry

/-- **Figure 2** (top): with a single codebook for the nodes, without index and exit codewords, the
least mean length of a prefix-free code is `4.53` bits per step, and the codebook of Fig. 1(b)
attains it. -/
theorem figure2_one_module {p : Fin 25 → ℝ} (hp : IsSteadyState (linkWalk sampleNetwork) p) :
    ∑ α, p α * (bits (oneLevelWords α)).length = 1295 / 286 ∧
    |(1295 / 286 : ℝ) - 4.53| < 0.005 ∧
    ∀ w : Fin 25 → List Bool, IsPrefixCode w → 1295 / 286 ≤ ∑ α, p α * (w α).length := sorry

/-- The paper states that the Huffman code for one location is optimal for a list of locations at
distant times. It is, among the codes that give each location its own codeword
(`figure2_one_module`). A code for blocks of locations can be shorter: for two independent positions
of the walker of Figs. 1 and 2, some prefix-free code for the pair takes less than twice the least
mean length `1295 / 286` for one position. -/
theorem exists_pair_code_lt {p : Fin 25 → ℝ} (hp : IsSteadyState (linkWalk sampleNetwork) p) :
    ∃ w : Fin 25 × Fin 25 → List Bool, IsPrefixCode w ∧
      ∑ a, p a.1 * p a.2 * (w a).length < 2 * (1295 / 286) := sorry

/-- **Figure 2** (bottom): with the four modules, the index codebook takes `0.13` and the module
codebooks take `2.97` bits per step, together `3.09`, which is shorter by 32 % than `4.53`. -/
theorem figure2_four_modules {p : Fin 25 → ℝ} (hp : IsSteadyState (linkWalk sampleNetwork) p) :
    ∑ i, exitRate (stepRate (linkWalk sampleNetwork) p) sampleModules i *
      (bits (indexWords i)).length = 37 / 286 ∧
    bitsPerStep p (exitRate (stepRate (linkWalk sampleNetwork) p) sampleModules) sampleModules
      (fun i => bits (indexWords i)) (moduleBooks exitWords nodeWords₂) = 37 / 286 + 848 / 286 ∧
    |(37 / 286 : ℝ) - 0.13| < 0.005 ∧ |(848 / 286 : ℝ) - 2.97| < 0.005 ∧
    |(37 / 286 + 848 / 286 : ℝ) - 3.09| < 0.005 ∧
    |1 - (37 / 286 + 848 / 286) / (1295 / 286 : ℝ) - 0.32| < 0.005 := sorry

/-- The four-module partition of **Figure 2** is optimal: whatever the partition and the prefix-free
codebooks, a two-level description takes at least the `3.09 = 885 / 286` bits per step of the four
modules. -/
theorem figure2_optimal {p : Fin 25 → ℝ} (hp : IsSteadyState (linkWalk sampleNetwork) p)
    [Fintype ι] [DecidableEq ι] (c : Fin 25 → ι) {index : ι → List Bool}
    {book : (i : ι) → ModuleName c i → List Bool} (hindex : IsPrefixCode index)
    (hbook : ∀ i, IsPrefixCode (book i)) :
    885 / 286 ≤ bitsPerStep p (exitRate (stepRate (linkWalk sampleNetwork) p) c) c index book :=
  sorry

/-- **Figure 2**, the partition with one module for each node: the least mean length is
`6.53 = 4.53 + 2.00` bits per step, `4.53` for the index codebook and `2.00` for the module
codebooks. -/
theorem figure2_singletons {p : Fin 25 → ℝ} (hp : IsSteadyState (linkWalk sampleNetwork) p) :
    IsLeast {L | ∃ (index : Fin 25 → List Bool) (book : (i : Fin 25) → ModuleName id i → List Bool),
      IsPrefixCode index ∧ (∀ i, IsPrefixCode (book i)) ∧
      L = bitsPerStep p (exitRate (stepRate (linkWalk sampleNetwork) p) id) id index book}
      (1295 / 286 + 2) ∧ |(1295 / 286 + 2 : ℝ) - 6.53| < 0.005 := sorry

/-- The four-module partition also minimizes the map equation of the network of Figs. 1 and 2. -/
theorem sampleModules_minimal {p : Fin 25 → ℝ} (hp : IsSteadyState (linkWalk sampleNetwork) p)
    [Fintype ι] [DecidableEq ι] (c : Fin 25 → ι) :
    codelength (linkWalk sampleNetwork) p sampleModules ≤ codelength (linkWalk sampleNetwork) p c :=
  sorry

/-- The description length for module transitions increases with the number of modules: the term of
the index codebook in the map equation does not decrease when modules are divided, `g` giving the
module that contains a part. The paper states this for the partitions into `m` modules that it
plots, which need not divide one another. -/
theorem index_term_mono {κ : Type*} [Fintype V] [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {f : V → V → ℝ} (hf : ∀ α β, 0 ≤ f α β) (parts : V → κ) (g : κ → ι) :
    (∑ i, exitRate f (g ∘ parts) i) * indexEntropy (exitRate f (g ∘ parts)) ≤
      (∑ k, exitRate f parts k) * indexEntropy (exitRate f parts) := sorry

/-- The description length for within-module movements can increase when a module is divided: for a
particular refinement of the four modules of the sample network into five, which divides the green
module into two, this length, `848 / 286 = 2.97` bits per step for the four modules, rises by at
least `0.15` bits, whatever the prefix-free codebooks. The paper states that this length decreases
monotonically with the number of modules, for the partitions that it plots and does not specify. -/
theorem figure2_module_length_lt {p : Fin 25 → ℝ} (hp : IsSteadyState (linkWalk sampleNetwork) p) :
    ∃ (parts : Fin 25 → Fin 5) (g : Fin 5 → Fin 4), g ∘ parts = sampleModules ∧
      ∀ book : (i : Fin 5) → ModuleName parts i → List Bool, (∀ i, IsPrefixCode (book i)) →
        848 / 286 + 0.15 ≤ ∑ α, p α * (book (parts α) (some ⟨α, rfl⟩)).length +
          ∑ i, exitRate (stepRate (linkWalk sampleNetwork) p) parts i * (book i none).length := sorry

end MappingFlow

/-! ### Section 3: the map equation -/

section MapEquation

variable {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]

/-- **Shannon's source coding theorem**, as the paper uses it: the average length of the codewords
that describe the states of a random variable is at least its entropy. -/
theorem entropy_le_sum_mul_length {σ : Type*} [Fintype σ] {p : σ → ℝ} (nonneg : ∀ s, 0 ≤ p s)
    (sum_eq : ∑ s, p s = 1) {w : σ → List Bool}
    (hw : Function.Injective fun l : List σ => l.flatMap w) :
    entropy p ≤ ∑ s, p s * (w s).length := sorry

/-- The map equation is a lower bound of the mean length per step of every binary prefix-free
two-level code with the modules `c` and one codeword per symbol, and each of its two terms is a
lower bound of its part. -/
theorem mapEquation_le_bitsPerStep {p : V → ℝ} (hp : ∀ α, 0 ≤ p α) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i)
    {c : V → ι} {index : ι → List Bool} {book : (i : ι) → ModuleName c i → List Bool}
    (hindex : IsPrefixCode index) (hbook : ∀ i, IsPrefixCode (book i)) :
    (∑ i, q i) * indexEntropy q ≤ ∑ i, q i * (index i).length ∧
    ∑ i, (moduleVisit p c i + q i) * moduleEntropy p q c i ≤
      ∑ α, p α * (book (c α) (some ⟨α, rfl⟩)).length + ∑ i, q i * (book i none).length ∧
    mapEquation p q c ≤ bitsPerStep p q c index book := sorry

/-- Some prefix-free codebooks exceed the bound by at most one bit per codeword on average. The
index codebook is used at the rate `∑ q_i`, and the module codebooks at the rate `∑ (p_i + q_i)`. -/
theorem exists_bitsPerStep_le {p : V → ℝ} (hp : ∀ α, 0 ≤ p α) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i)
    (c : V → ι) : ∃ (index : ι → List Bool) (book : (i : ι) → ModuleName c i → List Bool),
      IsPrefixCode index ∧ (∀ i, IsPrefixCode (book i)) ∧
      bitsPerStep p q c index book ≤
        mapEquation p q c + (∑ i, q i + ∑ i, (moduleVisit p c i + q i)) := sorry

/-- **Equation (4)**, the expanded form of the map equation. -/
theorem equation4 {p : V → ℝ} (hp : ∀ α, 0 ≤ p α) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) (c : V → ι) :
    mapEquation p q c =
      (∑ i, q i) * Real.logb 2 (∑ i, q i) - 2 * ∑ i, q i * Real.logb 2 (q i)
        - ∑ α, p α * Real.logb 2 (p α)
        + ∑ i, (q i + ∑ α with c α = i, p α) * Real.logb 2 (q i + ∑ α with c α = i, p α) := sorry

/-- On a nonempty connected undirected network with positive weighted degree at each node, the node
visit frequencies are the relative weights `w_α = ∑_β w_αβ / ∑ w` of the nodes. The hypothesis
`connected` asks for a path of positive length from each node to each node, itself included, and so
excludes a single node without a link to itself, from which the link walk has no step. -/
theorem isSteadyState_linkWalk_iff {w : V → V → ℝ} (nonneg : ∀ α β, 0 ≤ w α β)
    (undirected : ∀ α β, w α β = w β α)
    (connected : ∀ α β, Relation.TransGen (fun x y => 0 < w x y) α β) (nonempty : Nonempty V)
    (p : V → ℝ) : IsSteadyState (linkWalk w) p ↔ ∀ α, p α = ∑ β, relativeWeight w α β := sorry

/-- **Equation (5)**: the map equation of an undirected network, with the relative weights `w_α` of
the nodes, `w_i` of the modules and `w_{i↷}` of the links that exit the modules. -/
theorem equation5 {w : V → V → ℝ} (nonneg : ∀ α β, 0 ≤ w α β) {rel : V → ℝ}
    (hrel : ∀ α, rel α = ∑ β, relativeWeight w α β) {exit : ι → ℝ} {c : V → ι}
    (hexit : ∀ i, exit i = ∑ α with c α = i, ∑ β with c β ≠ i, relativeWeight w α β) :
    codelength (linkWalk w) rel c =
      (∑ i, exit i) * Real.logb 2 (∑ i, exit i) - 2 * ∑ i, exit i * Real.logb 2 (exit i)
        - ∑ α, rel α * Real.logb 2 (rel α)
        + ∑ i, (exit i + ∑ α with c α = i, rel α) *
          Real.logb 2 (exit i + ∑ α with c α = i, rel α) := sorry

/-- The random surfer with uniform teleportation is an irreducible and aperiodic Markov chain, some
power of its transition matrix being positive, and it has a unique steady state. -/
theorem surfer_isPrimitive [DecidableEq V] [Nonempty V] {w : V → V → ℝ} (nonneg : ∀ α β, 0 ≤ w α β)
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1) :
    surfer τ (uniform V) w ∈ Matrix.rowStochastic ℝ V ∧ (surfer τ (uniform V) w).IsPrimitive ∧
      ∃! p, IsSteadyState (surfer τ (uniform V) w) p := sorry

/-- The random surfer has a unique steady state for all teleportation weights `t`, also when some of
them are `0`. -/
theorem existsUnique_isSteadyState_surfer {w : V → V → ℝ} (nonneg : ∀ α β, 0 ≤ w α β) {τ : ℝ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1) {t : V → ℝ} (ht : ∀ α, 0 ≤ t α) (sum_t : ∑ α, t α = 1) :
    ∃! p, IsSteadyState (surfer τ t w) p := sorry

/-- The power iteration from the uniform distribution converges to the steady state `p`, its
stopping rule is met for every threshold `ε`, and the distribution at which it stops is within
`ε (1 - τ) / τ` of `p`. -/
theorem powerStep_converges {w : V → V → ℝ} (nonneg : ∀ α β, 0 ≤ w α β) {τ : ℝ} (hτ : 0 < τ)
    (hτ' : τ ≤ 1) {p : V → ℝ} (hp : IsSteadyState (surfer τ (uniform V) w) p) :
    (∀ α, Tendsto (fun k => (powerStep τ w)^[k] (uniform V) α) atTop (𝓝 (p α))) ∧
    (∀ ε > 0, ∃ k, ∑ α, |(powerStep τ w)^[k + 1] (uniform V) α - (powerStep τ w)^[k] (uniform V) α|
      < ε) ∧
    ∀ ε k, ∑ α, |(powerStep τ w)^[k + 1] (uniform V) α - (powerStep τ w)^[k] (uniform V) α| < ε →
      ∑ α, |(powerStep τ w)^[k + 1] (uniform V) α - p α| ≤ ε * (1 - τ) / τ := sorry

/-- As `τ → 0`, the random surfer gets trapped in a cluster `C` that does not point back into the
bulk of the network: when every node leads to `C` along the links, no link leaves `C`, and every
node of `C` has a link, the visit frequencies of the nodes outside `C` tend to `0`. From a node of
`C` without a link the surfer would teleport back into the bulk. -/
theorem tendsto_trapped {w : V → V → ℝ} (nonneg : ∀ α β, 0 ≤ w α β) {C : Set V}
    (closed : ∀ α ∈ C, ∀ β ∉ C, w α β = 0) (outlink : ∀ α ∈ C, ∃ β, w α β ≠ 0)
    (reach : ∀ α, ∃ β ∈ C, Relation.ReflTransGen (fun x y => 0 < w x y) α β) {p : ℝ → V → ℝ}
    (hp : ∀ τ, 0 < τ → τ ≤ 1 → IsSteadyState (surfer τ (uniform V) w) (p τ)) {α : V} (hα : α ∉ C) :
    Tendsto (fun τ => p τ α) (𝓝[>] 0) (𝓝 0) := sorry

omit [Fintype ι] in
/-- **Equation (6)**: the exit probability of a module with `n_i` of the `n` nodes, under uniform
teleportation. The link weights are those of `outlinks`: normalized, and uniform for a node without
outgoing links. -/
theorem equation6 (w : V → V → ℝ) (τ : ℝ) (p : V → ℝ) (c : V → ι) (i : ι) :
    exitRate (stepRate (surfer τ (uniform V) w) p) c i =
      τ * ((Fintype.card V - #{α | c α = i}) / Fintype.card V) * ∑ α with c α = i, p α +
        (1 - τ) * ∑ α with c α = i, ∑ β with c β ≠ i, p α * outlinks w (uniform V) α β := sorry

omit [Fintype ι] in
/-- **Equation (7)**: the exit probability of a module with the teleportation weights `t`, which are
also the link weights of a node without outgoing links. -/
theorem equation7 (w : V → V → ℝ) (τ : ℝ) {t : V → ℝ} (sum_t : ∑ α, t α = 1) (p : V → ℝ)
    (c : V → ι) (i : ι) :
    exitRate (stepRate (surfer τ t w) p) c i =
      τ * (1 - ∑ α with c α = i, t α) * ∑ α with c α = i, p α +
        (1 - τ) * ∑ α with c α = i, ∑ β with c β ≠ i, p α * outlinks w t α β := sorry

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
    IsSourceSink (ofLinks sourceSinkLinks) := sorry

/-- The modularity in **Figure 3**: `0.55` for the four modules and `0` for one module, in both
networks, and no partition has a larger modularity than the four modules. -/
theorem figure3_modularity : ∀ links ∈ [flowLinks, sourceSinkLinks],
    modularity (ofLinks links) fourModules = 0.55 ∧
    modularity (ofLinks links) (fun _ => ()) = 0 ∧
    ∀ c : Fin 16 → ι, modularity (ofLinks links) c ≤ modularity (ofLinks links) fourModules := sorry

/-- **Figure 3**(a) and (b), with `τ = 0.15`: `L = 3.33` bits for the four modules, `L = 3.94` bits
for one module, and the four modules minimize the map equation. -/
theorem figure3_flow {p : Fin 16 → ℝ}
    (hp : IsSteadyState (surfer 0.15 (uniform (Fin 16)) (ofLinks flowLinks)) p) :
    |codelength (surfer 0.15 (uniform (Fin 16)) (ofLinks flowLinks)) p fourModules - 3.33| < 0.005 ∧
    |codelength (surfer 0.15 (uniform (Fin 16)) (ofLinks flowLinks)) p (fun _ => ()) - 3.94|
      < 0.005 ∧
    ∀ c : Fin 16 → ι,
      codelength (surfer 0.15 (uniform (Fin 16)) (ofLinks flowLinks)) p fourModules ≤
        codelength (surfer 0.15 (uniform (Fin 16)) (ofLinks flowLinks)) p c := sorry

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
        codelength (surfer 0.15 (uniform (Fin 16)) (ofLinks sourceSinkLinks)) p c := sorry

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
          fourModules i := sorry

/-- No partition brings the map equation below the entropy rate of the walk, the mean entropy of the
next position given the current one. -/
theorem entropyRate_le_codelength [Fintype V] {P : Matrix V V ℝ} (hP : ∀ α β, 0 ≤ P α β)
    (hP' : ∀ α, ∑ β, P α β = 1) {p : V → ℝ} (hp : IsSteadyState P p) (c : V → ι) :
    ∑ α, p α * entropy (P α) ≤ codelength P p c := sorry

/-- A network without a pattern of flow has its minimum at one single module: when the next position
of the walker does not depend on the current one, no partition has a shorter description. -/
theorem codelength_one_module_le [Fintype V] {P : Matrix V V ℝ} {p : V → ℝ} (hp : IsSteadyState P p)
    (independent : ∀ α β, P α β = p β) (c : V → ι) :
    codelength P p (fun _ => ()) ≤ codelength P p c := sorry

/-- That every node is a source or a sink does not suffice for this: some network of `96` nodes
whose links allow no movement longer than one step has a partition into `48` modules with a shorter
description than one single module. -/
theorem exists_sourceSink_codelength_lt :
    ∃ links : List (Fin 96 × Fin 96), IsSourceSink (ofLinks links) ∧
      ∃ c : Fin 96 → Fin 48, ∀ p, IsSteadyState (surfer 0.15 (uniform (Fin 96)) (ofLinks links)) p →
        codelength (surfer 0.15 (uniform (Fin 96)) (ofLinks links)) p c <
          codelength (surfer 0.15 (uniform (Fin 96)) (ofLinks links)) p (fun _ => ()) := sorry

/-- Modularity is a one-step measure of movement: on an undirected network with positive total
weight, it is the probability that a walker at a node drawn from the relative weights `p` is in the
same module before and after a step, minus this probability for two independent positions. Isolated
nodes have `p α = 0`, so the walk takes place on the nodes of positive degree. Without any link `p`
is zero, not a probability vector, and the identity reads `0 = 0`. -/
theorem modularity_eq_one_step [Fintype V] {w : V → V → ℝ} (nonneg : ∀ α β, 0 ≤ w α β)
    (undirected : ∀ α β, w α β = w β α) {p : V → ℝ} (hp : ∀ α, p α = ∑ β, relativeWeight w α β)
    (c : V → ι) :
    modularity w c = ∑ i, (∑ α with c α = i, ∑ β with c β = i, stepRate (linkWalk w) p α β -
      moduleVisit p c i * moduleVisit p c i) := sorry

end Comparison

/-! ### Section 5: the search algorithm -/

section Search

variable {V ι : Type*} [Fintype V]

/-- What the search algorithm minimizes is the map equation of the walk. -/
theorem length_ofWalk [Fintype ι] [DecidableEq ι] (P : Matrix V V ℝ) (p : V → ℝ)
    (w : V → V → ℝ) (c : V → ι) : (Flow.ofWalk P p w).length c = codelength P p c := sorry

/-- The turns of the nodes stop: for all orders there is a number of rounds after which no move
decreases the map equation, whichever of several equal decreases is chosen. -/
theorem localMoving_stops (F : Flow V) {orders : ℕ → List V} (h : ∀ t, IsOrder (orders t))
    (c₀ : V → V) :
    ∃ T, ∀ t ≥ T, ∀ c, Turns F ((List.range t).flatMap orders) c₀ c → IsLocalMin F c := sorry

open scoped Classical in
/-- The rebuilt network measures the changes of the map equation: between two partitions of its
nodes, the modules of `M`, the difference is that of the two partitions of the original nodes. -/
theorem length_rebuild_sub [Fintype ι] {F : Flow V} (visit : ∀ α, 0 ≤ F.visit α)
    (step : ∀ α β, 0 ≤ F.step α β) (M : Setoid V) (d d' : Quotient M → ι) :
    (F.rebuild M).length d' - (F.rebuild M).length d =
      F.length (fun α => d' ⟦α⟧) - F.length (fun α => d ⟦α⟧) := sorry

/-- Modules that merge are never separated again, and a level that changes the partition decreases
the map equation. -/
theorem level_cases {F : Flow V} (visit : ∀ α, 0 ≤ F.visit α) (step : ∀ α β, 0 ≤ F.step α β)
    {M M' : Setoid V} (h : Level F M M') :
    M ≤ M' ∧ (M' = M ∨ F.lengthOf M' < F.lengthOf M) := sorry

/-- The hierarchical rebuilding stops: on a network of `n` nodes, nothing changes from the level
`n - 1` on, whatever the orders and the choices. -/
theorem levels_stop {F : Flow V} (visit : ∀ α, 0 ≤ F.visit α) (step : ∀ α β, 0 ≤ F.step α β)
    {H : ℕ → Setoid V} (hH : ∀ k, Level F (H k) (H (k + 1))) {k : ℕ} (hk : Fintype.card V ≤ k + 1) :
    H (k + 1) = H k := sorry

/-- The core algorithm has a result on every network. -/
theorem exists_coreAlgorithm {F : Flow V} (visit : ∀ α, 0 ≤ F.visit α)
    (step : ∀ α β, 0 ≤ F.step α β) : ∃ M, CoreAlgorithm F M := sorry

/-- The submodule movements and the single-node movements can be carried out from every partition
`M`, for all submodules `S`, and they decrease the map equation or change nothing. -/
theorem movements_cases {F : Flow V} (visit : ∀ α, 0 ≤ F.visit α) (step : ∀ α β, 0 ≤ F.step α β)
    {S M : Setoid V} (hS : S ≤ M) : (∃ M', Movements F S M M') ∧
      ∀ M', Movements F S M M' → M' = M ∨ F.lengthOf M' < F.lengthOf M := sorry

/-- The extensions, repeated as long as the clustering is improved, stop: after some number of
repetitions nothing changes, whatever the submodules, the orders and the choices. -/
theorem movements_stop {F : Flow V} (visit : ∀ α, 0 ≤ F.visit α) (step : ∀ α β, 0 ≤ F.step α β)
    {H : ℕ → Setoid V} (hH : ∀ k, ∃ S, Movements F S (H k) (H (k + 1))) :
    ∃ T, ∀ t ≥ T, H t = H T := sorry

/-- The single-node movements can improve on the core algorithm: on some undirected network, applied
to a result of the core algorithm, they decrease the map equation. -/
theorem exists_movements_lt : ∃ (w : Fin 8 → Fin 8 → ℝ) (p : Fin 8 → ℝ), (∀ α β, 0 ≤ w α β) ∧
    (∀ α β, w α β = w β α) ∧ IsSteadyState (linkWalk w) p ∧
    ∃ M M', CoreAlgorithm (Flow.ofWalk (linkWalk w) p w) M ∧
      Movements (Flow.ofWalk (linkWalk w) p w) ⊥ M M' ∧
      (Flow.ofWalk (linkWalk w) p w).lengthOf M' < (Flow.ofWalk (linkWalk w) p w).lengthOf M :=
  sorry

/-- The submodule movements can improve on the core algorithm: on some undirected network, the
submodules `S` that the algorithm finds in the modules of a result `M` of the core algorithm can be
moved so that the map equation decreases. -/
theorem exists_submodule_movements_lt : ∃ (w : Fin 9 → Fin 9 → ℝ) (p : Fin 9 → ℝ),
    (∀ α β, 0 ≤ w α β) ∧ (∀ α β, w α β = w β α) ∧ IsSteadyState (linkWalk w) p ∧
    ∃ M S M', CoreAlgorithm (Flow.ofWalk (linkWalk w) p w) M ∧ IsSubmodules w M S ∧
      Movements (Flow.ofWalk (linkWalk w) p w) S M M' ∧
      (Flow.ofWalk (linkWalk w) p w).lengthOf M' < (Flow.ofWalk (linkWalk w) p w).lengthOf M :=
  sorry

end Search

end Rosvall2009Challenge
