# Audit of the paper and the formalization

Paper: M. Rosvall, D. Axelsson, C. T. Bergstrom, *The map equation*, Eur. Phys. J. Special Topics 178
(2009), 13-23, <https://doi.org/10.1140/epjst/e2010-01179-1>. The audit was made against the LaTeX
source of [arXiv:0906.1405v2](https://arxiv.org/abs/0906.1405v2), whose text is that of the published
version. The paper numbers its equations and figures only, so the other claims have labels of their
own, listed in [`paper_routes.tsv`](paper_routes.tsv).

Status of the formalization:

- The mathematical claims of the paper are stated and proved, except those of Section 9. A claim that is
  false as printed, or that needs a condition, is proved in the closest correct form. Section 3 gives the
  counterexamples; those of E1, E2, E7 and E8 are proved in Lean. The claim of E3 is about partitions that
  the paper does not specify: Lean proves an increase for a particular refinement of the sample network's
  modules, and the increases along the plotted curve are observed in the figure.
- The results that the paper takes from Shannon, Huffman, and Delvenne, Yaliraki and Barahona are proved
  in [`Rosvall2009/External/`](../../Rosvall2009/External); the facts on Markov chains come from the package
  [MarkovChains](https://github.com/vltanh/lean4-markov-chains) (Section 2).
- `lake build` succeeds, with `sorry` only in the Challenge, whose theorems the Solution proves. No
  declaration uses an axiom beyond [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound):
  [`scripts/Audit.lean`](../../scripts/Audit.lean) checks this for every declaration of the library and of the packages it uses.
- Comparator accepts the Solution of [`palomar/Rosvall2009/`](../../palomar/Rosvall2009).
- The proofs follow the arguments that the paper gives, with the differences of Section 7.

## 1. Summary

| Kind | Findings |
| --- | --- |
| False as printed | E3: the length for the movements within modules rises in places along the curve of Fig. 2, by observation of the figure; Lean proves an increase for a particular refinement from four to five modules. E7: a network whose links induce no pattern of flow need not have its minimum at one single module. E8: for a list of distant locations, a Huffman code for the nodes is not optimal |
| Errors in a figure or a formula | E1: two codebooks of Fig. 1(c) are not prefix-free, and its message is ambiguous. E5: Eqs. (6) and (7) need nonzero link weights at the nodes without outgoing links |
| Claims that hold with a restriction | E2: codewords in a module can be longer than in the global Huffman code |
| Missing hypotheses | E4: the network has to be nonempty and connected, with positive weighted degree at each node, for the visit frequencies to be the relative weights. E6: a cluster traps the surfer if each of its nodes has an outgoing link and every node of the network leads to it. The modularity is a one-step measure for undirected networks with positive total weight (Section 4) |
| Typos | E9 |
| Redundant hypotheses | none in the paper's statements |
| Use of cited results | correct, with the restrictions of E6, E8 and Section 4 (Section 2) |

None of these changes the definition of the map equation, a printed value or an optimal partition of the
figures.

## 2. Results from prior work and how the paper uses them

### Proved in `External/`, or in a package

| Result | Where the paper uses it | Source | Theorem | Argument |
| --- | --- | --- | --- | --- |
| The mean length of a code is at least the entropy | Section 3, for the lower bound `L(M)` | Shannon 1948 | [`External.Shannon1948.entropy_le_sum_mul_length`](../../Rosvall2009/External/Shannon1948/SourceCoding.lean#L48), [`External.Shannon1948.mul_logb_sub_le_sum_mul_length`](../../Rosvall2009/External/Shannon1948/SourceCoding.lean#L27) | Kraft's and Gibbs' inequalities, the textbook argument for symbol codes |
| Some code is within one bit of the entropy | Section 3: `L(M)` is the limit | Shannon 1948 | [`External.Shannon1948.exists_sum_mul_length_le`](../../Rosvall2009/External/Shannon1948/SourceCoding.lean#L60) | lengths `⌈log (S / p)⌉` and Kraft's converse |
| Huffman codes have the least mean length | Section 2, for the codebooks of the figures | Huffman 1952 | [`External.Huffman1952.huffman_optimal`](../../Rosvall2009/External/Huffman1952/Algorithm.lean#L129) | the standard exchange and merging argument, carried out for lengths instead of trees |
| Modularity is a one-step measure | Section 4 | Delvenne, Yaliraki, Barahona 2010 (arXiv 2008) | [`External.Delvenne2010.autocovariance_one_eq`](../../Rosvall2009/External/Delvenne2010/OneStep.lean#L34) | from the definitions, as the source says |
| An irreducible and aperiodic chain has a unique steady state (Perron and Frobenius) | Section 3.2 | cited by name | [`MarkovChain.exists_isStationary`](https://github.com/vltanh/lean4-markov-chains/blob/0b2fef5ed2b7a675eba63ae77f493dd18f78d25d/MarkovChains/Stationary/Basic.lean#L43) and [`surfer_isPrimitive`](../../Rosvall2009/MapEquation/Directed.lean#L79) | the package's: existence, and uniqueness for an irreducible chain. For nonuniform teleportation ([`existsUnique_isSteadyState_surfer`](../../Rosvall2009/MapEquation/Directed.lean#L109)), uniqueness by the contraction of the teleportation |
| Convergence of the powers of the transition matrix | Section 3.2, the power iteration | used without citation | [`MarkovChain.tendsto_vecMul_pow`](https://github.com/vltanh/lean4-markov-chains/blob/0b2fef5ed2b7a675eba63ae77f493dd18f78d25d/MarkovChains/Convergence/Basic.lean#L32) | the package's |
| The surfer is trapped as `τ → 0` | Section 3.2 | Boldi, Santini, Vigna 2009 | [`tendsto_trapped`](../../Rosvall2009/MapEquation/Trap.lean#L23) | the formalization's own: flow balance along the paths that lead to the cluster |

The two forms of Shannon's bound differ in the weights: the codebooks of the map equation are used at
rates that do not sum to one.

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| The visit frequencies of a long walk tend almost surely to the steady state | Section 2 ("the average node visit frequencies of an infinite-length random walk") | [`MarkovChain.ae_tendsto_transitionCount`](https://github.com/vltanh/lean4-markov-chains/blob/0b2fef5ed2b7a675eba63ae77f493dd18f78d25d/MarkovChains/LargeNumbers/TransitionCount.lean#L179), the strong law for the transitions of an irreducible chain |
| Kraft's inequality for uniquely decodable codes | with Shannon's theorem | Mathlib's Kraft-McMillan inequality, for lists of bits in [`Rosvall2009/Basic/Coding.lean`](../../Rosvall2009/Basic/Coding.lean) |
| The convexity of `x log x` | with the entropy | [`Rosvall2009/Basic/MulLogb.lean`](../../Rosvall2009/Basic/MulLogb.lean), from Mathlib |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| Shannon's source coding theorem | Section 3 | correct for codes that give each name a codeword, which is the use made of it |
| Huffman's codes | Section 2 | correct among the codes with one codeword per node; the sentence on lists of locations goes further (E8) |
| The Perron-Frobenius theorem | Section 3.2 | correct: with uniform teleportation every transition has positive probability |
| Boldi, Santini, Vigna | Section 3.2 | correct with the reading of E6 |
| Delvenne, Yaliraki, Barahona | Section 4 | correct for undirected networks, the setting of the source; the paper does not repeat the restriction (Section 4) |

The other citations give context: the methods of community detection, the minimum description length
principle, the software, and the origin of the map equation (Rosvall and Bergstrom 2008), whose
definitions the paper gives in full.

## 3. Errors and gaps in the paper

### E1. Fig. 1(c): two of the codebooks are not prefix-free

Section 2 bases the decoding of a message on prefix-free codebooks. As printed in Fig. 1(c), the green
codebook has the codewords `000` (a node) and `0001` (the exit), and the blue one has `00` (a node) and
`000` (the exit). The message of `243` bits printed under the figure can be decoded in three ways, as
walks of `71`, `71` and `76` nodes. Only the walk drawn in Fig. 1(a) follows links at every step.

Fig. 2 prints other codewords for the same modules, with the same lengths and prefix-free. The count of
`243` bits, the mean of `3.09` bits per step and the 32 % are not affected.
Lean: [`figure1_ambiguous`](../../Rosvall2009/MappingFlow/SampleCodes.lean#L52), [`figure2_codebooks`](../../Rosvall2009/MappingFlow/SampleCodes.lean#L68).

### E2. Section 2: the codewords in a region can be longer than the global ones

> the codewords used to name the locations in any single region will be shorter than those in the global
> Huffman code example above, because there are fewer locations to be specified

This is true of the sample network ([`figure1`](../../Rosvall2009/MappingFlow/SampleCodes.lean#L28)). In general the codebook of a region also has a codeword
for the exit, which can lengthen the others: with four nodes and links of weights `1` (nodes 0 and 1),
`2` (0 and 3), `3` (1 and 2) and `5` (1 and 3), node 1 has a codeword of one bit in every global Huffman
code, and in the codebook of the module `{0, 1}` every Huffman code gives it two bits
([`exists_codeword_longer`](../../Rosvall2009/MappingFlow/Terms.lean#L142)). For the lengths of the map equation, `-log` of the rate of use, the claim
holds as "not longer" ([`moduleVisit_add_exitRate_le_one`](../../Rosvall2009/MapEquation/Flow.lean#L56)): a module codebook is used at a rate of at most
one, because the walker enters a module as often as it exits it.

### E3. Fig. 2: the length for the movements within modules is not monotone

> the description length for within-module movements decreases monotonically with the number of modules

The claim is about the partitions that the figure plots, one for each number `m` of modules, and the paper
does not say which partitions they are.

Observed in the figure: the curve drawn for this length increases, by about `0.01` bits each time, from 16 to
17 modules and from 20 to 21. This contradicts the claim for the plotted sequence. It is read from the
drawing, and is not a theorem.

Proved in Lean, for partitions that are specified:

- On the sample network, taking the nodes 12, 17, 19 and 20 (numbered from 0, from the top of the figure) off the
  green module refines the four modules into five, and raises the length for the movements within modules from
  `2.97` to `3.12` bits per step, with Huffman codes for both ([`figure2_module_length_lt`](../../Rosvall2009/MappingFlow/Terms.lean#L70)).
- On two linked nodes the term of the map equation is `1` bit per step with one module, and `2` bits with
  two ([`exists_module_term_lt`](../../Rosvall2009/MappingFlow/Terms.lean#L100)): the exits are named in the module codebooks too.

So dividing a module can increase this length. The theorems are not about the partitions that the figure plots.

For the other half of the sentence, the length for the transitions between modules does not decrease when
modules are divided, on every network ([`index_term_mono`](../../Rosvall2009/MapEquation/Flow.lean#L95)); the curve drawn for it increases throughout. The conclusion that the paper draws, a
minimum of the sum at four modules, holds for the sample network ([`figure2_optimal`](../../Rosvall2009/MappingFlow/SampleOptimal.lean#L206)).

### E4. Section 3.1: the network has to be connected, with positive degrees

> For undirected networks, the node visit frequency of node α simply corresponds to the relative weight

On a network with several components the visit frequencies of a walk depend on its first node: a walk on
two separate links visits only two of the four nodes, each half of the time, and the relative weights are
`1/4`. A single node without a link to itself is connected in the usual sense, but its weighted degree is
`0`: the walk has no step from it, and the row of the node in the matrix of the walk is zero. The claim is
proved for nonempty connected networks with positive weighted degree at each node
([`isSteadyState_linkWalk_iff`](../../Rosvall2009/MapEquation/Undirected.lean#L62)); the Lean hypothesis is a path of positive length, along links of
positive weight, from each node to each node, itself included. Eq. (5) needs no such
hypothesis, since it is about the relative weights ([`equation5`](../../Rosvall2009/MapEquation/Undirected.lean#L88)).

### E5. Eqs. (6) and (7): the nodes without outgoing links

The paper sets `∑_β w_αβ = 1`, and lets the surfer teleport with probability `1` from a node without
outgoing links. Such a node cannot satisfy the normalization with its own links, whose weights are all `0`.
With these zeros, Eq. (6) lets the node leave its module with probability `τ (n - n_i) / n` instead of
`(n - n_i) / n`.

The difference matters in the paper's own example. Half of the nodes of Fig. 3(c) and (d) have no
outgoing link. With the zeros in Eq. (6) the four modules would have `L = 2.93` bits, below the `3.93`
bits of the single module, and the conclusion of the figure would be reversed. The printed value `4.58`
is that of the surfer as described. Eq. (6) holds when a node without outgoing links has a link of weight
`1/n` to each node, and Eq. (7) when it has a link of weight `τ_β` to each node `β`: the rows then have sum one,
as the paper asks. This is the definition [`outlinks`](../../palomar/Rosvall2009/Challenge.lean#L189), with which both equations are proved ([`equation6`](../../Rosvall2009/MapEquation/Directed.lean#L146),
[`equation7`](../../Rosvall2009/MapEquation/Directed.lean#L160)).

### E6. Section 3.2: which clusters trap the surfer

> the random walker can get trapped in small clusters that do not point back into the bulk of the network

This holds under two conditions. Each node of the cluster has an outgoing link: from a node without one the surfer
teleports with probability `1`, back into the bulk. With the single link `0 → 1`, the node 1 does not point
back, and the frequency of the node 0 tends to `1/3`, not to `0`. And every node of the network leads to the
cluster along the links. Without this, the frequencies outside one cluster need not tend to `0`: of two
separate directed cycles of the same length, each keeps the frequency `1/2` for every `τ`. (With several
clusters, their union can be taken as the cluster.) With both conditions, the frequencies outside the cluster tend to `0` ([`tendsto_trapped`](../../Rosvall2009/MapEquation/Trap.lean#L23)).

### E7. Section 4: networks without a pattern of flow

> For networks with links that do not induce a pattern of flow, the map equation will always be minimized
> by one single module.

The paper describes the absence of flow by the sources and the sinks: "Every node is either a source or a
sink, and no movement along the links on the network can exceed more than one step in length". This does
not imply the claim. In a network of `48` separate links, `0 → 1`, `2 → 3` and so on, with `τ = 0.15`, the
single module gives `6.52` bits per step and a module for each link gives `6.42`
([`exists_sourceSink_codelength_lt`](../../Rosvall2009/Comparison/DisjointLinks.lean#L97)): the one step along a link is enough structure when the network is
large. By computation, up to `2000` separate links, the module for each link is better from `36` links on.
For every `τ < 1` it is better when the number `m` of links is large: its length minus that of the single
module is `-(1 - Q) log m + O(1)`, where `Q → 2 / (3 - τ)` is the rate of switching between the modules.

The paper of 2008 that introduced the map equation makes the same claim, for another network of sources and
sinks (Section 10).

What holds:

- the claim for the network of Fig. 3(c) and (d), over all partitions ([`figure3_sourceSink`](../../Rosvall2009/Comparison/Flow.lean#L231));
- the claim for every walk whose successive positions are independent ([`codelength_one_module_le`](../../Rosvall2009/Comparison/EntropyRate.lean#L215)), such
  as a surfer that only teleports;
- for every walk and every partition, the lower bound of the map equation by the entropy rate of the walk
  ([`entropyRate_le_codelength`](../../Rosvall2009/Comparison/EntropyRate.lean#L50)).

### E8. Section 2: Huffman codes for a list of locations

> This Huffman code is optimal for sending a one-time transmission describing the location of a random
> walker at one particular instant in time. Moreover, it is optimal for describing a list of locations of the
> random walker at arbitrary (and sufficiently distant) times.

The first sentence holds ([`External.Huffman1952.huffman_optimal`](../../Rosvall2009/External/Huffman1952/Algorithm.lean#L129), [`figure2_one_module`](../../Rosvall2009/MappingFlow/SampleCodes.lean#L101)). The second holds
among the codes that give each location a codeword of its own. For independent locations, a code for blocks
of locations can be shorter: on the sample network a Huffman code for the nodes takes `4.528` bits per
location, a Huffman code for the pairs of nodes takes `4.517`, and the entropy is `4.502`. In Lean, some
prefix-free code for two independent positions takes less than twice the least mean length for one
([`exists_pair_code_lt`](../../Rosvall2009/MappingFlow/SamplePairs.lean#L36)).

### E9. Typos

- Section 2: the "71-step walk" visits `71` nodes, in `70` steps; the product `71 ⋅ 5 = 355` and the `314`
  bits count the nodes.
- Section 3.2: "Perron-Frobineous" for "Perron-Frobenius".
- Abstract: "the the sort of information". Section 2: "èxit command", with an accent for a quotation mark.
  Caption of Fig. 1: "under the the network".
- Eq. (8): the sum is over both terms, and lacks its parentheses.
- References: "E. Mech" for "E. Lefebvre" (Blondel et al.), and "arXiv:cs/07020480", with a digit too many.

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| Section 3.1, visit frequencies | the network is nonempty and connected, with positive weighted degree at each node | two separate links; a single node without a link (E4) | `connected` in [`isSteadyState_linkWalk_iff`](../../Rosvall2009/MapEquation/Undirected.lean#L62) |
| Eqs. (6), (7) | the weights of a node without outgoing links are the teleportation weights | Fig. 3(c) (E5) | the definition [`outlinks`](../../palomar/Rosvall2009/Challenge.lean#L189) |
| Section 3.2, trapping | each node of the cluster has an outgoing link, and every node leads to the cluster | one link; two separate cycles (E6) | `outlink` and `reach` in [`tendsto_trapped`](../../Rosvall2009/MapEquation/Trap.lean#L23) |
| Section 4, no pattern of flow | successive positions are independent | `48` separate links (E7) | `independent` in [`codelength_one_module_le`](../../Rosvall2009/Comparison/EntropyRate.lean#L215) |
| Section 4, modularity as a one-step measure | the network is undirected, with positive total weight | Eq. (8) is the modularity of a directed network, whose in- and out-weights are not in general the visit frequencies of the walk | `undirected` in [`modularity_eq_one_step`](../../Rosvall2009/Comparison/OneStep.lean#L25) |

The identity [`modularity_eq_one_step`](../../Rosvall2009/Comparison/OneStep.lean#L25) holds for all symmetric nonnegative weights. Its two sides are a
difference of probabilities when the total weight is positive. The relative weights are then a probability
vector, which is `0` at the isolated nodes, and the walk takes place on the nodes of positive degree. When all
the weights are `0`, the relative weights are `0` too, since division by zero is zero, and the identity
reads `0 = 0`.

## 5. Redundant hypotheses

The paper states no hypothesis that the proofs do not use. Some Lean statements are more general than the
paper's use of them:

- Eqs. (1) to (4) and the lower bound hold for all nonnegative visit rates and exit probabilities,
  whether or not they come from a walk ([`equation4`](../../Rosvall2009/MapEquation/Expanded.lean#L75), [`mapEquation_le_bitsPerStep`](../../Rosvall2009/MapEquation/LowerBound.lean#L88)).
- Eqs. (6) and (7) hold for every vector `p`, stationary or not, and for every `τ`.
- The theorems on the search algorithm hold for nonnegative visit rates and step rates, whether or not
  the visit rates are stationary.

## 6. How the formalization reads the paper

- A partition into modules is a labelling of the nodes by a finite type. In Section 5, where modules become
  nodes, a partition is an equivalence relation.
- A label that no node has is an empty module. It contributes nothing to the map equation, which adding unused
  labels leaves unchanged. The mean length that binary prefix-free codes achieve can depend on the set of
  labels, because the index codebook has a codeword for every label, used or not. With two modules entered
  equally often and no other label, both index codewords can have one bit; with a third label, unused, at least
  one of the two has two bits or more.
- Logarithms are in base 2, with `0 log 0 = 0`.
- A codeword is a list of bits, and a code is a function from names to codewords. The two-level
  description ([`describe`](../../palomar/Rosvall2009/Challenge.lean#L152)) starts with the codeword of the first module, as in Fig. 1(c), and each later
  change of module uses an exit codeword and an index codeword.
- "The average length" of the description of a step has two readings, both formalized: the sum of the
  codeword lengths weighted by the rates of use ([`bitsPerStep`](../../palomar/Rosvall2009/Challenge.lean#L172)), and the limit of the number of bits per
  step along almost every walk ([`tendsto_length_describe`](../../Rosvall2009/MappingFlow/LongWalk.lean#L129)).
- "Theoretical limit": `L(M)` is a lower bound on the mean length of the binary prefix-free two-level codes
  with one codeword per name. Codeword lengths are integers, so the least mean length of such codes can be
  strictly larger. Some of them exceed `L(M)` by at most one bit per codeword on average. Codes for blocks of
  steps, which the paper does not consider, can go below it, down to the entropy rate of the walk.
- The weights of the links of Fig. 1 are not in the text. The drawing has five widths, in the proportions
  `1 : 3 : 5 : 7 : 9`, read as the weights `1` to `5`. With these weights every printed value is found:
  `4.53`, `3.09`, `6.53`, their parts, and the codeword lengths. With the widths themselves as weights the
  values are not.
- Fig. 2 (top) prints another codebook than Fig. 1(b) for the single module. It has the same codeword
  lengths, and is prefix-free ([`figure2_codebooks`](../../Rosvall2009/MappingFlow/SampleCodes.lean#L68)).
- The printed values are rounded: `4.53 = 1295/286`, `0.13 = 37/286`, `2.97 = 848/286`, and their sum
  `885/286 = 3.094` is printed as `3.09`.
- The optimality of the four modules in Fig. 2 is proved for the Huffman codes of the figure and for the
  map equation, over all partitions of the `25` nodes.
- The exit probabilities in Fig. 3 count teleportation steps, as Eq. (6) does, with `τ = 0.15`.
- "Any partition into multiple modules will lead to a high flow between the modules" (Section 4) has no
  precise meaning of "high". It is formalized for the four modules of Fig. 3(c), where the walker switches
  modules on `0.58` of the steps, against `0.25` in Fig. 3(a) ([`figure3_flow_between`](../../Rosvall2009/Comparison/FlowBetween.lean#L21)). A module of a single
  node of small weight has less flow with the rest. What the paper concludes, that no partition is better than
  one single module, is proved for all partitions ([`figure3_sourceSink`](../../Rosvall2009/Comparison/Flow.lean#L231)).
- "Neighbouring module" is the module of a node that a link joins to the moving node, in either
  direction. Ties between equal decreases may be broken in any way, and the order of the nodes is
  arbitrary in each round, so the theorems hold for every outcome of the random choices.
- "Until the map equation cannot be reduced further" is the first level that changes nothing.
- The submodule movements are formalized for every division of the modules into submodules. This covers
  the submodules that the algorithm finds on an undirected network ([`IsSubmodules`](../../palomar/Rosvall2009/Challenge.lean#L317)), with or without the recursion, and the single
  nodes. For a directed network the paper does not say how the walk is restricted to a module. That each of the two extensions can improve on the core algorithm is shown by an example
  ([`exists_submodule_movements_lt`](../../Rosvall2009/Search/Submodules.lean#L251), [`exists_movements_lt`](../../Rosvall2009/Search/Improvement.lean#L82)).
- The Challenge has the claims of the paper, except these, which are in the library: that the index codebook is
  used at the rate at which the walker switches modules ([`sum_exitRate`](../../Rosvall2009/MapEquation/Flow.lean#L68), [`tendsto_switch`](../../Rosvall2009/MappingFlow/LongWalk.lean#L154)), and that the
  changes of the map equation depend only on the exit probabilities and the visit rates of the modules
  ([`mapEquation_sub`](../../Rosvall2009/MapEquation/Expanded.lean#L86)).

The corrections to statements are those of E2 to E8.

## 7. Departures from the paper's proofs

The paper argues in running text. For the optimal partitions of its figures it gives no argument, or, in
Fig. 3, an informal reason (long persistence times, and the part of the teleportation). Where it gives an argument for another claim, the proof follows it. The differences, also recorded in
[`route_differences.tsv`](route_differences.tsv):

| Result | The paper's argument | The formalization's | Why it is necessary | E-item |
| --- | --- | --- | --- | --- |
| Section 2, codewords in a module are not longer ([`moduleVisit_add_exitRate_le_one`](../../Rosvall2009/MapEquation/Flow.lean#L56)) | there are fewer locations to specify | the module codebook is used at a rate of at most one, since the walker enters a module as often as it exits it | the argument leaves out the exit codeword, and the claim fails for Huffman codes | E2 |
| The four modules of Fig. 2 are optimal ([`figure2_optimal`](../../Rosvall2009/MappingFlow/SampleOptimal.lean#L206)) | none | a search over sets of nodes, pruned with the entropy bound, and Huffman's algorithm for the sets that remain | the paper gives no argument | |
| Eq. (5) ([`equation5`](../../Rosvall2009/MapEquation/Undirected.lean#L88)) | the relative weights are the visit frequencies | Eq. (4) for the relative weights, whether or not they are the visit frequencies | the identification needs a nonempty connected network with positive weighted degree at each node, Eq. (5) does not | E4 |

The optimality over all partitions for the map equation, in Figs. 2 and 3, is proved in the same way,
by a branch and bound search whose certificate Lean's kernel checks. The modules
`SampleCertificate.lean`, `FlowCertificate.lean` and `SourceSinkCertificate.lean` are generated by
[`certificates.py`](numerics/certificates.py), which explains the bound. For the modularity in Fig. 3
the search uses one linear inequality ([`figure3_modularity`](../../Rosvall2009/Comparison/Modularity.lean#L164)). The numbers of Section 3 that need
computation, except those read from the curve of Fig. 2, are recomputed by [`findings.py`](numerics/findings.py).

## 8. What each result depends on

From [`scripts/Audit.lean`](../../scripts/Audit.lean). A result that is not listed uses Mathlib only.

| Result | Lean | Results from prior work used |
| --- | --- | --- |
| Section 2, the length per step of a long walk | [`tendsto_length_describe`](../../Rosvall2009/MappingFlow/LongWalk.lean#L129) | the strong law for transitions (MarkovChains) |
| Section 2, longer codewords in a module | [`exists_codeword_longer`](../../Rosvall2009/MappingFlow/Terms.lean#L142) | Huffman |
| Section 2, a code for pairs of locations | [`exists_pair_code_lt`](../../Rosvall2009/MappingFlow/SamplePairs.lean#L36) | uniqueness of the steady state (MarkovChains) |
| Fig. 2, one module and one module per node | [`figure2_one_module`](../../Rosvall2009/MappingFlow/SampleCodes.lean#L101), [`figure2_singletons`](../../Rosvall2009/MappingFlow/SampleCodes.lean#L156) | Huffman; uniqueness of the steady state (MarkovChains) |
| Fig. 2, the values of the four modules, and their optimality for the map equation | [`figure2_four_modules`](../../Rosvall2009/MappingFlow/SampleCodes.lean#L128), [`sampleModules_minimal`](../../Rosvall2009/MappingFlow/SampleOptimal.lean#L102) | uniqueness of the steady state (MarkovChains) |
| Fig. 2, the four modules are optimal for all prefix-free codebooks | [`figure2_optimal`](../../Rosvall2009/MappingFlow/SampleOptimal.lean#L206) | Shannon, Huffman; uniqueness of the steady state (MarkovChains) |
| Fig. 2, the length within modules increases for a refinement of the four modules into five | [`figure2_module_length_lt`](../../Rosvall2009/MappingFlow/Terms.lean#L70) | Huffman; uniqueness of the steady state (MarkovChains) |
| Section 3, the lower bound, and the two limits in the caption of Fig. 2 | [`mapEquation_le_bitsPerStep`](../../Rosvall2009/MapEquation/LowerBound.lean#L88), [`index_le_bits`](../../Rosvall2009/MapEquation/LowerBound.lean#L67), [`module_le_bits`](../../Rosvall2009/MapEquation/LowerBound.lean#L77) | Shannon |
| Section 3, the bound is approached | [`exists_bitsPerStep_le`](../../Rosvall2009/MapEquation/LowerBound.lean#L104) | Shannon |
| Section 3, the rate of switching modules | [`tendsto_switch`](../../Rosvall2009/MappingFlow/LongWalk.lean#L154) | the strong law for transitions (MarkovChains) |
| Section 3.1, the visit frequencies | [`isSteadyState_linkWalk_iff`](../../Rosvall2009/MapEquation/Undirected.lean#L62) | uniqueness of the steady state (MarkovChains) |
| Section 3.2, the unique steady state | [`surfer_isPrimitive`](../../Rosvall2009/MapEquation/Directed.lean#L79) | existence and uniqueness of the steady state (MarkovChains) |
| Section 3.2, nonuniform teleportation | [`existsUnique_isSteadyState_surfer`](../../Rosvall2009/MapEquation/Directed.lean#L109) | existence of a steady state, contraction (MarkovChains) |
| Section 3.2, the power iteration | [`powerStep_converges`](../../Rosvall2009/MapEquation/PowerIteration.lean#L61) | existence and uniqueness of the steady state, convergence of the powers, contraction (MarkovChains) |
| Fig. 3 | [`figure3_flow`](../../Rosvall2009/Comparison/Flow.lean#L129), [`figure3_sourceSink`](../../Rosvall2009/Comparison/Flow.lean#L231), [`figure3_flow_between`](../../Rosvall2009/Comparison/FlowBetween.lean#L21) | existence and uniqueness of the steady state (MarkovChains) |
| Section 4, one single module is not always optimal | [`exists_sourceSink_codelength_lt`](../../Rosvall2009/Comparison/DisjointLinks.lean#L97) | existence and uniqueness of the steady state (MarkovChains) |
| Section 4, modularity as a one-step measure | [`modularity_eq_one_step`](../../Rosvall2009/Comparison/OneStep.lean#L25) | Delvenne, Yaliraki, Barahona |

[`scripts/route_check.py`](../../scripts/route_check.py) compares, for each result, the results that the paper's argument uses with those
that the Lean proof uses. They agree, except for the differences of Section 7.

## 9. Not formalized

- Empirical statements: the running times, the accuracy of the search compared with earlier algorithms,
  "relatively robust" results for the choice of `τ`, and "will change slightly" for the visit frequencies
  under nonuniform teleportation.
- Advice: restarting the algorithm, the stopping threshold `10⁻¹⁵` (the convergence is proved for every
  threshold, [`powerStep_converges`](../../Rosvall2009/MapEquation/PowerIteration.lean#L61)), and the choice between flow-based and other methods.
- The interactive visualization and the software.
- The citations that only give context (Section 2).

## 10. The paper in the literature

Searched on 2026-12-23: arXiv (listings and abstracts), Crossref, and the web, for the map equation, its
search algorithm, its limits, the complexity of its minimization, errata of the paper, and
formalizations. The abstracts of the works below were read, and the relevant sections of Kawamoto and
Rosvall (2015), Lambiotte and Rosvall (2012), Kawamoto (2023) and the tutorial of Smiljanić et al. (2026).
The works kept are those on the map equation itself: its foundations, its limits and its search
algorithm. Applications are left out. No erratum was found, and no work that corrects E1 to E8.

### Before the paper

- M. Rosvall, C. T. Bergstrom, *Maps of random walks on complex networks reveal community structure*, PNAS
  105 (2008), 1118-1123, [arXiv:0707.0609](https://arxiv.org/abs/0707.0609), introduced the map equation.
  It compares it with the modularity on a network with flow and on a network of sources and sinks, and
  claims that the second kind always has its minimum at one single module (E7). The paper here explains the
  map equation in detail, repeats the comparison on the networks of Fig. 3, and adds the undirected form,
  Eq. (5), nonuniform teleportation, Eq. (7), and the search algorithm of Section 5.
- V. D. Blondel, J.-L. Guillaume, R. Lambiotte, E. Lefebvre, *Fast unfolding of communities in large
  networks*, J. Stat. Mech. (2008) P10008, [arXiv:0803.0476](https://arxiv.org/abs/0803.0476): the
  algorithm that the core algorithm of Section 5 follows, there for the modularity.
- J.-C. Delvenne, S. N. Yaliraki, M. Barahona, *Stability of graph communities across time scales*, PNAS
  107 (2010), 12755-12760, first posted in December 2008 as
  [arXiv:0812.1811](https://arxiv.org/abs/0812.1811), measures a partition by the autocovariance of a
  random walk at all times. The paper cites it for the modularity as a measure of one step. It is another
  use of random walks for the same question, without codes.

### Since the paper

- M. Rosvall, C. T. Bergstrom, *Multilevel compression of random walks on networks reveals hierarchical
  organization in large integrated systems*, PLoS ONE 6 (2011) e18209,
  [arXiv:1010.0431](https://arxiv.org/abs/1010.0431), extend the map equation to nested modules on several
  levels.
- M. T. Schaub, R. Lambiotte, M. Barahona, *Encoding dynamics for multiscale community detection: Markov
  time sweeping for the map equation*, Phys. Rev. E 86 (2012) 026112,
  [arXiv:1109.6642](https://arxiv.org/abs/1109.6642), show that the coding scheme, which is block-averaged
  and one-step, has an upper scale (a "field-of-view" limit) and overpartitions communities that are far
  from cliques; a large gap between the map equation and its ideal limit reveals this. The lower bound
  [`entropyRate_le_codelength`](../../Rosvall2009/Comparison/EntropyRate.lean#L50) is by the entropy rate of the walk, the ideal limit of a description.
- R. Lambiotte, M. Rosvall, *Ranking and clustering of nodes in networks with smart teleportation*, Phys.
  Rev. E 85 (2012) 056107,
  [arXiv:1112.5252](https://arxiv.org/abs/1112.5252), propose teleportation to links and unrecorded
  teleportation, which reduce the effect of the teleportation on the clustering.
- T. Kawamoto, M. Rosvall, *Estimating the resolution limit of the map equation in community detection*,
  Phys. Rev. E 91 (2015) 012809,
  [arXiv:1402.4385](https://arxiv.org/abs/1402.4385), estimate the resolution limit of the map equation: it
  is set by the number of links between modules, not by the number of links of the network.
- D. Edler, L. Bohlin, M. Rosvall, *Mapping higher-order network flows in memory and multilayer networks with
  Infomap*, Algorithms 10 (2017) 112,
  [arXiv:1706.04792](https://arxiv.org/abs/1706.04792), derive the map equation for networks with memory
  and layers, and describe the search algorithm Infomap.
- P. Sun, J. Li, *Hyperbolic multiplex network embedding with maps of random walk*, a preprint of 2019,
  [arXiv:1912.08927](https://arxiv.org/abs/1912.08927), claims that the number of modules that minimizes the
  map equation of a network with `L` links is of the order `L / ln L`. The derivation is for a ring of modules,
  each with two links to others.
- J. Smiljanić, D. Edler, M. Rosvall, *Mapping flows on sparse networks with missing links*, Phys. Rev. E 102
  (2020) 012302, [arXiv:1912.05377](https://arxiv.org/abs/1912.05377), show that with too few observed links
  the map equation finds spurious communities, and give a Bayesian estimate of it.
- J. Smiljanić, C. Blöcker, D. Edler, M. Rosvall, *Mapping flows on weighted and directed networks with
  incomplete observations*, J. Complex Netw. 9 (2021) cnab044,
  [arXiv:2106.14798](https://arxiv.org/abs/2106.14798), extend this estimate to
  weighted and directed networks.
- T. Kawamoto, *Single-trajectory map equation*, Sci. Rep. 13 (2023) 6597, [arXiv:2203.04044](https://arxiv.org/abs/2203.04044), returns to
  the length of the code of a single trajectory, whose limit for long walks is the map equation.
  [`tendsto_length_describe`](../../Rosvall2009/MappingFlow/LongWalk.lean#L129) is a limit theorem of this kind, for fixed codebooks.
- T. P. Peixoto, A. Kirkley, *Implicit models, latent compression, intrinsic biases, and cheap lunches in
  community detection*, Phys. Rev. E 108 (2023) 024309,
  [arXiv:2210.09186](https://arxiv.org/abs/2210.09186), associate with an objective of community
  detection, the map equation among them, the generative model of networks that it implies. In their
  experiments the number of modules that Infomap finds grows linearly with the number of nodes, which they
  read as overfitting.
- J. Smiljanić, C. Blöcker, A. Holmgren, D. Edler, M. Neuman, M. Rosvall, *Community detection with the map
  equation and Infomap: theory and applications*, ACM Computing Surveys 58(7) (2026), 1-34,
  [arXiv:2311.04036](https://arxiv.org/abs/2311.04036), a tutorial on the map equation and Infomap. It notes
  that Infomap cannot guarantee the global minimum, and calls community detection an NP-hard problem,
  without a proof for the map equation.

### Formalizations

The search found no formalization of the map equation or of its search algorithm. Related ones:

- [lean4-louvain](https://github.com/formal-network-science/lean4-louvain), of the same collection:
  the algorithm of Blondel et al. for the modularity. The proofs here do not use it.
- [lean4-shannon1948](https://github.com/vltanh/lean4-shannon1948), by the same maintainer: Shannon's
  theorems for sources and channels. The proofs here do not use it.
- Huffman's algorithm: L. Théry in Coq ([coq-huffman](https://rocq-prover.org/p/coq-huffman)),
  J. C. Blanchette in Isabelle ([AFP](https://isa-afp.org/browser_info/current/AFP/Huffman/Huffman.html)),
  and in Lean 4 [LeanHuffmanCoding](https://github.com/AnirudhG07/LeanHuffmanCoding) and
  [leoleo58/Huffman](https://github.com/leoleo58/Huffman), on other releases of Lean and without the module
  system, so that they could not be required. None was used.

## 11. What's next

### Open directions

- **When is one single module optimal?** [`codelength_one_module_le`](../../Rosvall2009/Comparison/EntropyRate.lean#L215) requires independent steps, and E7 shows that
  the criterion of sources and sinks does not suffice. A useful criterion would say how much a step may depend
  on the present position before some partition is better than one single module. By E7 the dependence that is
  allowed has to decrease with the number of nodes.
- **The complexity of the minimization.** No proof was found that minimizing the map equation is NP-hard.
  Some papers say that it is, without a proof (for example [arXiv:2409.10263](https://arxiv.org/abs/2409.10263),
  which cites the tutorial of 2026). For the modularity it is a theorem (U. Brandes et al., *On modularity clustering*, IEEE Trans. Knowl. Data Eng. 20
  (2008), 172-188, [arXiv:physics/0608255](https://arxiv.org/abs/physics/0608255)), by a reduction from
  3-Partition, which uses that the objective is a sum over the modules with the square of the degree of each.
  The map equation has logarithms in place of the squares, and its index term couples all the modules.
- **A guarantee for the search algorithm.** The theorems of Section 5 say that it stops at a partition that
  no move of its last level improves, and [`exists_movements_lt`](../../Rosvall2009/Search/Improvement.lean#L82) and [`exists_submodule_movements_lt`](../../Rosvall2009/Search/Submodules.lean#L251) that this
  partition need not be optimal.
  How far above the minimum a result can be, as a function of the number of nodes, is not known from this
  work.

### Simpler proofs

- Eq. (6) is the case of Eq. (7) with the teleportation weights `1/n`. The paper derives each on its own; the
  Lean proofs derive both from [`exitRate_surfer`](../../Rosvall2009/MapEquation/Directed.lean#L132).

### The formalization

- The multilevel map equation (Rosvall and Bergstrom 2011) and the later forms of teleportation
  (Lambiotte and Rosvall 2012) can be stated with the definitions of [`Rosvall2009/Defs.lean`](../../Rosvall2009/Defs.lean).
- The definitions of the search algorithm ([`Turn`](../../palomar/Rosvall2009/Challenge.lean#L274), [`LocalMoving`](../../palomar/Rosvall2009/Challenge.lean#L295), [`Level`](../../palomar/Rosvall2009/Challenge.lean#L302)) differ from those of
  lean4-louvain in the objective, in the order of the nodes, which is drawn anew in each round here, and in the
  data of a network. That local moving stops, for an arbitrary objective and an arbitrary order in each
  round, is in the library of the hub ([`NetSciCommunityDetection.IsLocalMoving.opt_of_card_le`](https://github.com/formal-network-science/lean4-netsci-community-detection/blob/20c5372e5ba7ef71f2d73924b7198f3b1c8b997d/NetSciCommunityDetection/LocalMoving.lean#L78)), which
  serves both and other algorithms of this kind.
- [`Rosvall2009/Basic/`](../../Rosvall2009/Basic) holds inequalities for `x log₂ x`, the converse of Kraft's inequality, and the
  decoding of prefix-free codes given as functions (Mathlib has it for sets of words). They belong in Mathlib,
  under `Analysis/SpecialFunctions/Log` and `InformationTheory/Coding`. They depend on Mathlib only.
- [`Rosvall2009/External/Huffman1952/`](../../Rosvall2009/External/Huffman1952) proves the optimality of Huffman's algorithm for real weights, with
  every way of breaking ties, and can serve other work on symbol codes.
- [`Rosvall2009/Certificate/`](../../Rosvall2009/Certificate) checks in the kernel that a partition minimizes the map equation of a given
  network, for rational visit rates and step rates, and applies to other small networks.
