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

/-! # The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/Rosvall2009/Challenge.lean`.

This module imports exactly what the Challenge imports: Lean, Mathlib, and nothing from this
project, from `NetworkScience` or from any other repository of the collection. -/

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
