# General mathematics

Lemmas that say nothing about the paper or about network science, named as Mathlib would name them, so
that they can be contributed to Mathlib. They import only Mathlib.

- `MulLogb`: inequalities for `x log₂ x`, with `0 log₂ 0 = 0`: the tangent, the convexity, Gibbs'
  inequality and the log sum inequality, for sums over finite sets.
- `Coding`: symbol codes on the binary alphabet, as functions to `List Bool`. A prefix-free code can be
  decoded; Kraft's inequality for uniquely decodable codes, from Mathlib's Kraft-McMillan inequality;
  and Kraft's converse, a prefix-free code with given lengths.

Before adding one, search Mathlib and lean4-netsci (`NetworkScience/ForMathlib/`): a lemma that a
second repository of the collection needs moves up the tree, to the lowest hub above both
(lean4-netsci, docs/CONVENTIONS.md, Section 4).
