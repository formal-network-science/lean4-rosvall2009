# Huffman: codes of least mean length

## Source

D. A. Huffman, *A method for the construction of minimum-redundancy codes*, Proceedings of the IRE 40
(1952), 1098-1101, <https://doi.org/10.1109/JRPROC.1952.273898>. The paper names its nodes with Huffman
codes, which are "optimally efficient for symbol-by-symbol encoding".

## Statements

- `External.Huffman1952.huffman_optimal`: a code that the algorithm gives is prefix-free, and no uniquely
  decodable code has a smaller mean length. `External.Huffman1952.IsHuffmanCode` describes the algorithm
  as a relation: at each step two trees of least weight are joined, and ties are broken in any way.
- `External.Huffman1952.exists_isHuffmanCode`: the algorithm gives a code for every nonempty finite set of
  names.
- `External.Huffman1952.mergeCost_le_cost`: for natural weights, the sum of the weights of the merges,
  which the kernel computes, is a lower bound of the mean length of all codes.

## Proof

Induction on the number of names. The two least weights can be given the greatest length by exchanges
that do not increase the mean length; there is room for both at that length, since the Kraft sum of the
others is a multiple of the least power of two; and joining them shortens the mean length by their sum.
The argument is carried out for lengths that satisfy Kraft's inequality, not for trees, and is this
formalization's own arrangement of the standard one.

## Use in the paper

Section 2: the mean lengths of the codebooks of Fig. 2, and the optimality of its four modules among all
partitions (`Rosvall2009.figure2_one_module`, `Rosvall2009.figure2_singletons`,
`Rosvall2009.figure2_optimal`).
