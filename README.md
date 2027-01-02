# Rosvall, Axelsson, Bergstrom 2009 (the map equation), in Lean

[![CI](https://github.com/formal-network-science/lean4-rosvall2009/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-network-science/lean4-rosvall2009/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of Martin Rosvall, Daniel Axelsson and Carl T. Bergstrom (2009), "The map
equation", European Physical Journal Special Topics 178, 13-23,
<https://doi.org/10.1140/epjst/e2010-01179-1> (arXiv:0906.1405). It belongs to the hub
[lean4-netsci-community-detection](https://github.com/formal-network-science/lean4-netsci-community-detection)
(Community detection), in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

The map equation measures a partition of a network into modules by the description of a random walk on
the network, when each module has a codebook for its nodes and an index codebook names the modules. It is
a lower bound on the mean number of bits per step of the binary prefix-free two-level codes of this form
with one codeword per symbol (a node, an exit or a module). The least mean length of such codes can be
strictly larger, since codeword lengths are integers; some of them incur at most one extra bit per
emitted codeword on average. Partitions with a small value show where the walker stays for long. The
paper explains the equation with examples, derives its forms for undirected and directed networks,
compares it with the modularity, and gives a search algorithm, the origin of Infomap.

The mathematical claims of the paper are stated and proved, with the results that it takes from Shannon,
Huffman, and Delvenne, Yaliraki and Barahona. The claims on networks without flow and on lists of distant
locations are false as printed, and are proved in a corrected form, beside a counterexample. The claim
that the length within modules decreases along the partitions that Fig. 2 plots, which the paper does not
specify, is contradicted by the curve in the figure (E3 below). The running times, the comparisons of
accuracy and the statements without precise content are not formalized
([`REPORT.md`](docs/Rosvall2009/REPORT.md), Section 9).

## Status

| Part of the paper | Formalization |
| --- | --- |
| Section 2: prefix-free codes, the two-level description, Figs. 1 and 2 | proved; the length within modules increases for a particular refinement from four to five modules (E3), and Huffman codes are optimal among the codes with one codeword per node (E8) |
| Section 3: Shannon's bound, Eqs. (1) to (4) | proved |
| Section 3.1: undirected networks, Eq. (5) | proved, for the visit frequencies on nonempty connected networks with positive weighted degree at each node (E4) |
| Section 3.2: the random surfer, the power iteration, Eqs. (6) and (7) | proved, with the link weights of nodes without outgoing links specified (E5) |
| Section 4: the modularity, Fig. 3 | proved; the claim on networks without flow holds in a corrected form (E7) |
| Section 5: the search algorithm and its two extensions | proved, for every order of the nodes and every choice between equal decreases |
| Running times, accuracy, advice | not formalized (empirical) |

## Main results

The theorems are in the Challenge, [`palomar/Rosvall2009/Challenge.lean`](palomar/Rosvall2009/Challenge.lean),
with their definitions, among them [`mapEquation`](palomar/Rosvall2009/Challenge.lean#L105), [`codelength`](palomar/Rosvall2009/Challenge.lean#L113), [`describe`](palomar/Rosvall2009/Challenge.lean#L152), [`surfer`](palomar/Rosvall2009/Challenge.lean#L196), [`modularity`](palomar/Rosvall2009/Challenge.lean#L221),
[`CoreAlgorithm`](palomar/Rosvall2009/Challenge.lean#L311) and [`Movements`](palomar/Rosvall2009/Challenge.lean#L330).

| Paper | Lean | Statement |
| --- | --- | --- |
| Section 2 | [`describe_injective`](Rosvall2009/MappingFlow/Codes.lean#L39), [`tendsto_length_describe`](Rosvall2009/MappingFlow/LongWalk.lean#L129) | the two-level description of a walk can be decoded, and for an irreducible walk its length per step tends almost surely to the mean codeword length, weighted by the rates of use |
| Fig. 1 | [`figure1`](Rosvall2009/MappingFlow/SampleCodes.lean#L28) | the walk of the figure takes `314` bits with one codebook and `243` bits with the four modules |
| Fig. 2 | [`figure2_four_modules`](Rosvall2009/MappingFlow/SampleCodes.lean#L128), [`figure2_optimal`](Rosvall2009/MappingFlow/SampleOptimal.lean#L206) | the four modules take `3.09` bits per step, and no partition with any prefix-free codebooks takes less |
| Section 3 | [`mapEquation_le_bitsPerStep`](Rosvall2009/MapEquation/LowerBound.lean#L88), [`exists_bitsPerStep_le`](Rosvall2009/MapEquation/LowerBound.lean#L104) | the map equation is a lower bound on the mean length of binary prefix-free two-level codes with one codeword per symbol; some such codebooks incur at most one extra bit per emitted codeword on average |
| Eqs. (4), (5) | [`equation4`](Rosvall2009/MapEquation/Expanded.lean#L75), [`equation5`](Rosvall2009/MapEquation/Undirected.lean#L88) | the expanded form, and the form for undirected networks |
| Section 3.2 | [`surfer_isPrimitive`](Rosvall2009/MapEquation/Directed.lean#L79), [`powerStep_converges`](Rosvall2009/MapEquation/PowerIteration.lean#L61) | the random surfer has a unique steady state, and the power iteration converges to it |
| Eqs. (6), (7) | [`equation6`](Rosvall2009/MapEquation/Directed.lean#L146), [`equation7`](Rosvall2009/MapEquation/Directed.lean#L160) | the exit probabilities with uniform and nonuniform teleportation |
| Fig. 3 | [`figure3_flow`](Rosvall2009/Comparison/Flow.lean#L129), [`figure3_sourceSink`](Rosvall2009/Comparison/Flow.lean#L231), [`figure3_modularity`](Rosvall2009/Comparison/Modularity.lean#L164) | the printed values, and the partitions that are optimal among all, for the map equation and for the modularity |
| Section 4 | [`codelength_one_module_le`](Rosvall2009/Comparison/EntropyRate.lean#L215), [`exists_sourceSink_codelength_lt`](Rosvall2009/Comparison/DisjointLinks.lean#L97) | one single module is optimal when the steps are independent, but not on every network of sources and sinks |
| Section 4 | [`entropyRate_le_codelength`](Rosvall2009/Comparison/EntropyRate.lean#L50) | no partition goes below the entropy rate of the walk |
| Section 5 | [`localMoving_stops`](Rosvall2009/Search/LocalMoving.lean#L66), [`level_cases`](Rosvall2009/Search/Levels.lean#L49), [`levels_stop`](Rosvall2009/Search/Levels.lean#L88) | the algorithm stops, and each level decreases the map equation or changes nothing |
| Section 5 | [`exists_movements_lt`](Rosvall2009/Search/Improvement.lean#L82), [`exists_submodule_movements_lt`](Rosvall2009/Search/Submodules.lean#L251) | single-node and submodule movements can improve the result of the core algorithm |

## What the audit found

| | Finding |
| --- | --- |
| E3 | the length for the movements within modules increases for a particular refinement of the sample network's four modules into five (proved in Lean); along the partitions that Fig. 2 plots, it rises from `16` to `17` modules and from `20` to `21` (observed in the figure) |
| E7 | a network where no movement along links is longer than one step need not have its minimum at one single module: with `48` separate links, a module for each link is shorter |
| E8 | for a list of distant locations of the walker, a code for pairs of nodes is shorter than the Huffman code for the nodes |
| E5 | with the weights `0` at the nodes without outgoing links, Eq. (6) would give `2.93` bits in Fig. 3(c) instead of the printed `4.58`, and reverse its conclusion |
| E1 | two codebooks printed in Fig. 1(c) are not prefix-free, and the message of the figure can be decoded in three ways |
| E2, E4, E6 | conditions that claims need: on codeword lengths, on the connectedness and the degrees of undirected networks, and on the clusters that trap the surfer |

The full list, with the evidence, is in [`REPORT.md`](docs/Rosvall2009/REPORT.md), Sections 3 to 5. The
proofs follow the arguments that the paper gives; the differences are in its Section 7.

## Trust

- `lake build` succeeds, with `sorry` only in the Challenge, whose statements the Solution proves. There
  is no axiom beyond Lean's [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound): [`scripts/Audit.lean`](scripts/Audit.lean) checks
  every declaration of the library and of the packages it uses.
- The optimality of the partitions of Figs. 2 and 3 for the map equation rests on certificates that Lean's
  kernel checks. The script that generates them, [`certificates.py`](docs/Rosvall2009/numerics/certificates.py), is not
  trusted.
- [`scripts/route_check.py`](scripts/route_check.py) compares the results that each proof uses with those that the paper's argument
  uses.
- Agents independent of the writer checked the statements, the proofs and the report against the paper.
  No person has reviewed the proofs.

## Dependencies

- [Mathlib](https://github.com/leanprover-community/mathlib4).
- [MarkovChains](https://github.com/vltanh/lean4-markov-chains): stationary laws of finite Markov chains,
  the convergence to them, and the law of large numbers for transitions.
- [NetworkScience](https://github.com/formal-network-science/lean4-netsci) and
  [NetSciCommunityDetection](https://github.com/formal-network-science/lean4-netsci-community-detection),
  the libraries of the collection above this paper: the irreducible matrices and the sequences that
  stop changing, and local moving, in which rounds of strictly improving moves stop at a local
  optimum.

## Building

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain), [`lake-manifest.json`](lake-manifest.json)).

## Palomar

The submission is in [`palomar/Rosvall2009/`](palomar/Rosvall2009): the Challenge, the Solution, the
configuration of Comparator and the metadata. To replay the proofs with Comparator (it needs bubblewrap):

```sh
lake env lake comparator --config=palomar/Rosvall2009/comparator.json
```

## Layout

| Directory | Content |
| --- | --- |
| [`Rosvall2009/`](Rosvall2009) | the library: `Defs.lean`, then `MappingFlow/` (Section 2), `MapEquation/` (Section 3), `Comparison/` (Section 4), `Search/` (Section 5), and `Certificate/`, which checks optimal partitions |
| [`Rosvall2009/Basic/`](Rosvall2009/Basic) | general mathematics: inequalities for `x log x`, symbol codes |
| [`Rosvall2009/External/`](Rosvall2009/External) | the results the paper cites, one directory per source |
| [`palomar/Rosvall2009/`](palomar/Rosvall2009) | the Challenge, the Solution and the metadata |
| [`docs/Rosvall2009/`](docs/Rosvall2009) | the audit report, the credits, the routes of the paper's proofs, the numerics |
| [`scripts/`](scripts) | the audit and the checks that CI runs |

## Related work and credits

- The map equation is due to Rosvall and Bergstrom (2008). The report's Section 10 places the paper in the
  literature: its extensions, its limits, and other formalizations.
- [lean4-louvain](https://github.com/formal-network-science/lean4-louvain) formalizes the algorithm of
  Blondel et al. (2008), which the core algorithm of Section 5 follows.
- Maintainer: The-Anh Vu-Le, who asked for the formalization. Claude Code with the model Claude Opus 5.6
  wrote it in December 2026, with the
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill:
  [`CREDITS.md`](docs/Rosvall2009/CREDITS.md).

## License

Apache-2.0: [LICENSE](LICENSE).
