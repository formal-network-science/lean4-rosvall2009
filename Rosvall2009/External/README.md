# The results the paper cites

One directory per source, with declarations in the namespace `External.<Source>` and a `README.md` that
gives the source, the statement, the argument that proves it, and the use that the paper makes of it.
Each result is stated in its source's terms and proved. These modules import Mathlib and
`Rosvall2009/Basic/`, never the paper's library.

| Source | Result |
| --- | --- |
| [`Shannon1948/`](Shannon1948) | the mean length of a code is at least the entropy, and some code is within one bit of it |
| [`Huffman1952/`](Huffman1952) | Huffman's codes have the least mean length |
| [`Delvenne2010/`](Delvenne2010) | modularity is the autocovariance of the random walk after one step |

Two more citations support claims of the paper, and their results are elsewhere:

- The Perron-Frobenius theorem, for the steady state of the random surfer, and the convergence of the
  power iteration come from the package
  [MarkovChains](https://github.com/vltanh/lean4-markov-chains), as does the law of large numbers for
  the steps of a long walk.
- That the random surfer is trapped as `τ → 0`, for which the paper cites Boldi, Santini and Vigna, is
  about the paper's random surfer, and is stated for it in
  [`MapEquation/Trap.lean`](../MapEquation/Trap.lean).
