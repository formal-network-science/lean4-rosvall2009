module

public import MarkovChains.LargeNumbers.TransitionCount
public import Rosvall2009.MapEquation.Flow

/-! # The rates of a long walk

The ergodic rates of the paper are averages over an infinitely long walk. For an irreducible walk
with steady state `p`, almost surely the average over the first `N` steps of any function of a step
tends to its mean under the rates `p_α P_αβ` (`ae_tendsto_sum_steps`), by the strong law of large
numbers for transitions of the package `MarkovChains`. So the length per step of the two-level
description tends to `bitsPerStep` (`tendsto_length_describe`), and the frequency of the steps that
switch modules to `q_↷` (`tendsto_switch`). -/

@[expose] public section

namespace Rosvall2009

open Finset Filter Topology MeasureTheory

variable {V ι : Type*} [Fintype V] [DecidableEq V]

theorem sum_steps_eq (x : ℕ → V) (N : ℕ) (G : V → V → ℝ) :
    ∑ k ∈ range N, G (x k) (x (k + 1)) =
      ∑ α, ∑ β, (MarkovChain.transitionCount (fun k : Fin (N + 1) => x k) α β : ℝ) * G α β := by
  simp only [MarkovChain.transitionCount, card_filter, Nat.cast_sum, sum_mul]
  rw [← Fin.sum_univ_eq_sum_range (fun k => G (x k) (x (k + 1))) N]
  have h (k : Fin N) : G (x k) (x (k + 1)) = ∑ α, ∑ β,
      ((if x (k.castSucc : Fin (N + 1)) = α ∧ x (k.succ : Fin (N + 1)) = β then 1 else 0 : ℕ) : ℝ) *
        G α β := by
    rw [sum_eq_single (x k) (fun α _ hα => sum_eq_zero fun β _ => by simp [hα.symm]) (by simp),
      sum_eq_single (x (k + 1)) (fun β _ hβ => by simp [hβ.symm]) (by simp)]
    simp
  rw [sum_congr rfl fun k _ => h k, sum_comm]
  exact sum_congr rfl fun α _ => sum_comm

/-- Almost surely, the average of `G` over the first `N` steps tends to its mean under the rates of
the steps. -/
theorem ae_tendsto_sum_steps {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V)
    (irreducible : P.IsIrreducible) {p : V → ℝ} (hp : IsSteadyState P p) {Ω : Type*}
    [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {X : ℕ → Ω → V}
    (hX : IsWalk ℙ P X) (G : V → V → ℝ) :
    ∀ᵐ ω ∂ℙ, Tendsto (fun N : ℕ => (∑ k ∈ range N, G (X k ω) (X (k + 1) ω)) / N) atTop
      (𝓝 (∑ α, ∑ β, stepRate P p α β * G α β)) := by
  let : MeasurableSpace V := ⊤
  have : DiscreteMeasurableSpace V := ⟨fun _ => trivial⟩
  obtain ⟨meas, μ, -, -, law⟩ := hX
  have hX : MarkovChain.IsMarkovChain ℙ μ P X :=
    ⟨fun k => measurable_to_countable' fun α => meas k α, law⟩
  have h : ∀ᵐ ω ∂ℙ, ∀ α β, Tendsto (fun N : ℕ => (MarkovChain.transitionCount
      (fun k : Fin (N + 1) => X k ω) α β : ℝ) / N) atTop (𝓝 (p α * P α β)) :=
    ae_all_iff.2 fun α => ae_all_iff.2 fun β => MarkovChain.ae_tendsto_transitionCount hP irreducible
      (isSteadyState_iff_isStationary.1 hp) hX α β
  filter_upwards [h] with ω hω
  simp only [sum_steps_eq (fun k => X k ω), sum_div]
  refine tendsto_finsetSum _ fun α _ => tendsto_finsetSum _ fun β _ => ?_
  exact ((hω α β).mul_const (G α β)).congr fun N => by ring

variable [DecidableEq ι]

/-- The bits that the step from `α` to `β` takes in the two-level description. -/
def stepBits (c : V → ι) (index : ι → List Bool) (book : (i : ι) → ModuleName c i → List Bool)
    (α β : V) : ℕ :=
  (if c β = c α then 0 else (book (c α) none).length + (index (c β)).length) +
    (book (c β) (some ⟨β, rfl⟩)).length

omit [Fintype V] [DecidableEq V] in
theorem length_describeFrom (c : V → ι) (index : ι → List Bool)
    (book : (i : ι) → ModuleName c i → List Bool) (N : ℕ) : ∀ x : ℕ → V,
    (describeFrom c index book (x 0) ((List.range N).map fun k => x (k + 1))).length =
      ∑ k ∈ range N, stepBits c index book (x k) (x (k + 1)) := by
  induction N with
  | zero => intro x; simp [describeFrom]
  | succ N ih =>
    intro x
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, sum_range_succ', describeFrom,
      List.length_append, List.length_append]
    have := ih fun k => x (k + 1)
    simp only [Function.comp_def, Nat.succ_eq_add_one] at this ⊢
    rw [this, add_comm, stepBits]
    congr 2
    split_ifs <;> simp

omit [DecidableEq V] in
/-- The mean of the bits of a step under the rates of the steps. -/
theorem sum_stepRate_mul_stepBits [Fintype ι] {P : Matrix V V ℝ} (hP : ∀ α, ∑ β, P α β = 1)
    {p : V → ℝ} (hp : IsSteadyState P p) (c : V → ι) (index : ι → List Bool)
    (book : (i : ι) → ModuleName c i → List Bool) :
    ∑ α, ∑ β, stepRate P p α β * stepBits c index book α β =
      bitsPerStep p (exitRate (stepRate P p) c) c index book := by
  have h1 : ∑ α, ∑ β, stepRate P p α β * (book (c β) (some ⟨β, rfl⟩)).length =
      ∑ β, p β * (book (c β) (some ⟨β, rfl⟩)).length := by
    rw [sum_comm]
    refine sum_congr rfl fun β _ => ?_
    rw [← sum_mul]
    exact congrArg (· * _) (hp.2.2 β)
  have h2 : ∑ α, ∑ β, (if c β = c α then 0 else stepRate P p α β * (book (c α) none).length) =
      ∑ i, exitRate (stepRate P p) c i * (book i none).length := by
    rw [← sum_module c]
    refine sum_congr rfl fun i _ => ?_
    rw [exitRate, sum_mul]
    refine sum_congr rfl fun α hα => ?_
    rw [(mem_filter.1 hα).2, sum_mul, sum_filter]
    exact sum_congr rfl fun β _ => by split_ifs <;> simp_all
  have h3 : ∑ α, ∑ β, (if c β = c α then 0 else stepRate P p α β * (index (c β)).length) =
      ∑ i, exitRate (stepRate P p) c i * (index i).length := by
    rw [sum_comm, ← sum_module c]
    refine sum_congr rfl fun i _ => ?_
    have comm : ∑ α with c α ≠ i, ∑ β with c β = i, stepRate P p α β =
        ∑ β with c β = i, ∑ α with c α ≠ i, stepRate P p α β := sum_comm
    rw [← sum_enter_eq_exitRate hP hp, comm, sum_mul]
    refine sum_congr rfl fun β hβ => ?_
    rw [(mem_filter.1 hβ).2, sum_mul, sum_filter]
    refine sum_congr rfl fun α _ => ?_
    by_cases h : c α = i
    · simp [h]
    · simp [h, Ne.symm h]
  rw [bitsPerStep, ← h1, ← h2, ← h3]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun α _ => sum_congr rfl fun β _ => ?_
  rw [stepBits]
  split_ifs <;> push_cast <;> ring

/-- **Section 2** (`sec2:mean-length`): the average number of bits per step of the two-level
description of a long walk. Almost surely, the length of the description of `N` steps, divided by `N`,
tends to the mean of the lengths of the codewords, weighted by the rates of their use. The walk is
irreducible: its steady state is unique, and the empirical visit frequencies agree with it in the
limit almost surely. -/
theorem tendsto_length_describe [Fintype ι] {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V)
    (irreducible : P.IsIrreducible) {p : V → ℝ} (hp : IsSteadyState P p) {Ω : Type*}
    [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {X : ℕ → Ω → V}
    (hX : IsWalk ℙ P X) (c : V → ι) (index : ι → List Bool)
    (book : (i : ι) → ModuleName c i → List Bool) :
    ∀ᵐ ω ∂ℙ, Tendsto (fun N : ℕ => ((describe c index book (firstNodes X N ω)).length : ℝ) / N)
      atTop (𝓝 (bitsPerStep p (exitRate (stepRate P p) c) c index book)) := by
  filter_upwards [ae_tendsto_sum_steps hP irreducible hp hX fun α β => stepBits c index book α β]
    with ω hω
  rw [sum_stepRate_mul_stepBits (fun α => Matrix.sum_row_of_mem_rowStochastic hP α) hp] at hω
  have h0 := tendsto_const_div_atTop_nhds_zero_nat
    ((index (c (X 0 ω))).length + (book (c (X 0 ω)) (some ⟨X 0 ω, rfl⟩)).length : ℝ)
  have h := h0.add hω
  rw [zero_add] at h
  refine h.congr fun N => ?_
  have e : firstNodes X N ω = X 0 ω :: (List.range N).map fun k => X (k + 1) ω := by
    rw [firstNodes, List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl
  rw [e, describe, List.length_append, List.length_append,
    length_describeFrom c index book N fun k => X k ω, ← add_div]
  push_cast
  ring

/-- **Section 3** (`sec3:switch`): `q_↷ = ∑_i q_{i↷}` is the probability that the walker switches
modules on a step: almost surely, it is the limit of the frequency of such steps. -/
theorem tendsto_switch [Fintype ι] {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V)
    (irreducible : P.IsIrreducible) {p : V → ℝ} (hp : IsSteadyState P p) {Ω : Type*}
    [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {X : ℕ → Ω → V}
    (hX : IsWalk ℙ P X) (c : V → ι) :
    ∀ᵐ ω ∂ℙ, Tendsto (fun N : ℕ => (#{k ∈ range N | c (X (k + 1) ω) ≠ c (X k ω)} : ℝ) / N) atTop
      (𝓝 (∑ i, exitRate (stepRate P p) c i)) := by
  filter_upwards [ae_tendsto_sum_steps hP irreducible hp hX fun α β => if c β ≠ c α then 1 else 0]
    with ω hω
  have e : ∑ α, ∑ β, stepRate P p α β * (if c β ≠ c α then 1 else 0) =
      ∑ i, exitRate (stepRate P p) c i := by
    rw [sum_exitRate]
    exact sum_congr rfl fun α _ => by rw [sum_filter]; exact sum_congr rfl fun β _ => by simp
  rw [e] at hω
  refine hω.congr fun N => ?_
  rw [card_filter]
  push_cast
  rfl

end Rosvall2009
