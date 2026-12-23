# Shannon: the source coding theorem

## Source

C. E. Shannon, *A mathematical theory of communication*, Bell System Technical Journal 27 (1948),
379-423, <https://doi.org/10.1002/j.1538-7305.1948.tb01338.x>. The paper uses it for symbol codes: "when
you use `n` codewords to describe the `n` states of a random variable `X` that occur with frequencies
`p_i`, the average length of a codeword can be no less than the entropy of the random variable `X`
itself".

## Statements

- `External.Shannon1948.entropy_le_sum_mul_length`: for every uniquely decodable binary code of the
  states, the mean length of the codewords is at least the entropy in bits.
- `External.Shannon1948.mul_logb_sub_le_sum_mul_length`: the same bound for weights of any sum and lengths
  that satisfy Kraft's inequality. The codebooks of the map equation are used at rates below one, so
  this is the form that the proofs use.
- `External.Shannon1948.exists_sum_mul_length_le`: some prefix-free code exceeds the bound by at most one
  bit per codeword.

## Proof

Kraft's inequality and Gibbs' inequality for the lower bound, and the lengths `⌈log₂ (S / p)⌉` with
Kraft's converse for the code within one bit: the standard textbook argument for symbol codes. Shannon's
Theorem 9 is about the rate at which long messages are sent over a noiseless channel, and he proves its
converse by comparing the entropies of the source and of the channel input. That form is formalized in
[lean4-shannon1948](https://github.com/vltanh/lean4-shannon1948); it does not give the bound for one
codebook with weights of any sum.

## Use in the paper

Section 3: the map equation is a lower bound of the length per step of every two-level description
(`Rosvall2009.mapEquation_le_bitsPerStep`), and the bound is approached
(`Rosvall2009.exists_bitsPerStep_le`).
