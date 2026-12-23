module

public import Rosvall2009.MappingFlow.SampleNetwork
public import Rosvall2009.Basic.Coding

/-! # Coding the locations in pairs

For a list of independent locations, a Huffman code has the least mean length among the codes that
give each location a codeword. A code for the pairs of locations can be shorter: on the network of
Figs. 1 and 2, whose best code for one location takes `1295 / 286` bits (`figure2_one_module`), some
prefix-free code for two takes less than twice this. -/

@[expose] public section

namespace Rosvall2009

open Finset InformationTheory

/-- The length of the codeword of a pair of nodes whose degrees have the product `x`. -/
def pairLength (x : ℕ) : ℕ :=
  if 529 ≤ x then 7 else if 230 ≤ x then 8 else if 117 ≤ x then 9 else if 60 ≤ x then 10
  else if 30 ≤ x then 11 else if 12 ≤ x then 12 else if 8 ≤ x then 13 else 14

theorem sum_pairLength_kraft :
    ∑ a : Fin 25 × Fin 25, 2 ^ (14 - pairLength (sampleDegree a.1 * sampleDegree a.2)) ≤ 2 ^ 14 := by
  decide +kernel

theorem sum_pairLength : ∑ a : Fin 25 × Fin 25, sampleDegree a.1 * sampleDegree a.2 *
    pairLength (sampleDegree a.1 * sampleDegree a.2) = 739065 := by decide +kernel

theorem pairLength_le (x : ℕ) : pairLength x ≤ 14 := by unfold pairLength; split_ifs <;> decide

/-- The Huffman code for one location is not optimal for a list of locations at distant times
(`sec2:huffman-distant`): for two independent positions of the walker of Figs. 1 and 2, some
prefix-free code for the pair takes less than twice the least mean length `1295 / 286` for one. -/
theorem exists_pair_code_lt {p : Fin 25 → ℝ} (hp : IsSteadyState (linkWalk sampleNetwork) p) :
    ∃ w : Fin 25 × Fin 25 → List Bool, IsPrefixCode w ∧
      ∑ a, p a.1 * p a.2 * (w a).length < 2 * (1295 / 286) := by
  obtain ⟨w, hw, hpre⟩ := exists_prefixFree_of_sum_le_one
    (fun a : Fin 25 × Fin 25 => pairLength (sampleDegree a.1 * sampleDegree a.2)) (by
      have h : ((∑ a : Fin 25 × Fin 25,
          2 ^ (14 - pairLength (sampleDegree a.1 * sampleDegree a.2)) : ℕ) : ℝ) ≤ (2 ^ 14 : ℕ) :=
        Nat.cast_le.2 sum_pairLength_kraft
      have e (n : ℕ) (hn : n ≤ 14) : (1 / 2 : ℝ) ^ n = ((2 ^ (14 - n) : ℕ) : ℝ) / (2 ^ 14 : ℕ) := by
        have : (2 : ℝ) ^ 14 = 2 ^ (14 - n) * 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel hn]
        rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, this, one_div, inv_pow]
        field_simp
      rw [sum_congr rfl fun a _ => e _ (pairLength_le _), ← sum_div, ← Nat.cast_sum]
      exact (div_le_one (by positivity)).2 h)
  refine ⟨w, hpre, ?_⟩
  have h := congrArg (Nat.cast : ℕ → ℝ) sum_pairLength
  push_cast at h
  have e : ∑ a, p a.1 * p a.2 * (w a).length = 739065 / 286 ^ 2 := by
    rw [← h, sum_div]
    refine sum_congr rfl fun a _ => ?_
    rw [hw, sample_visit_eq hp, sample_visit_eq hp]
    ring
  rw [e]
  norm_num

end Rosvall2009
