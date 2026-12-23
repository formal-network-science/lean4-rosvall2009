module

public import MarkovChains.Convergence.Contraction
public import MarkovChains.Stationary.Basic
public import Rosvall2009.MapEquation.Flow

/-! # Directed weighted networks: the random surfer

Section 3.2: the random surfer is an irreducible and aperiodic Markov chain with a unique steady
state (`surfer_isPrimitive`, `existsUnique_isSteadyState_surfer`), and the exit probabilities of the
modules are those of Eqs. (6) and (7). -/

@[expose] public section

namespace Rosvall2009

open Finset

variable {V ι : Type*} [Fintype V] {w : V → V → ℝ} {τ : ℝ} {t : V → ℝ}

theorem surfer_eq (τ : ℝ) (t : V → ℝ) (w : V → V → ℝ) (α β : V) :
    surfer τ t w α β = (1 - τ) * outlinks w t α β + τ * t β := by
  rw [surfer, outlinks]
  split_ifs <;> ring

theorem outlinks_nonneg (nonneg : ∀ α β, 0 ≤ w α β) (ht : ∀ α, 0 ≤ t α) (α β : V) :
    0 ≤ outlinks w t α β := by
  rw [outlinks]
  split_ifs
  · exact ht β
  · exact div_nonneg (nonneg α β) (sum_nonneg fun γ _ => nonneg α γ)

theorem sum_outlinks (w : V → V → ℝ) (sum_t : ∑ α, t α = 1) (α : V) :
    ∑ β, outlinks w t α β = 1 := by
  simp only [outlinks]
  split_ifs with h
  · exact sum_t
  · rw [← sum_div, div_self h]

/-- When the link weights are normalized, `∑_β w_αβ = 1`, as the paper sets them, `outlinks` are the
weights themselves. -/
theorem outlinks_of_sum_eq_one (hw : ∀ α, ∑ β, w α β = 1) (t : V → ℝ) : outlinks w t = w := by
  funext α β
  simp [outlinks, hw]

theorem surfer_nonneg (nonneg : ∀ α β, 0 ≤ w α β) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) (ht : ∀ α, 0 ≤ t α)
    (α β : V) : 0 ≤ surfer τ t w α β := by
  rw [surfer_eq]
  exact add_nonneg (mul_nonneg (by linarith) (outlinks_nonneg nonneg ht α β)) (mul_nonneg hτ (ht β))

theorem sum_surfer (w : V → V → ℝ) (τ : ℝ) (sum_t : ∑ α, t α = 1) (α : V) :
    ∑ β, surfer τ t w α β = 1 := by
  simp only [surfer_eq, sum_add_distrib, ← mul_sum, sum_outlinks w sum_t, sum_t]
  ring

theorem uniform_pos [Nonempty V] (α : V) : 0 < uniform V α := by
  rw [uniform]; positivity

theorem uniform_nonneg (α : V) : 0 ≤ uniform V α := by rw [uniform]; positivity

theorem sum_uniform [Nonempty V] : ∑ α, uniform V α = 1 := by
  simp [uniform]

theorem surfer_mem_rowStochastic [DecidableEq V] (nonneg : ∀ α β, 0 ≤ w α β) (hτ : 0 ≤ τ)
    (hτ' : τ ≤ 1) (ht : ∀ α, 0 ≤ t α) (sum_t : ∑ α, t α = 1) :
    surfer τ t w ∈ Matrix.rowStochastic ℝ V :=
  Matrix.mem_rowStochastic_iff_sum.2 ⟨surfer_nonneg nonneg hτ hτ' ht, sum_surfer w τ sum_t⟩

/-- Teleportation links every node to every other node with positive probability. -/
theorem surfer_pos (nonneg : ∀ α β, 0 ≤ w α β) (hτ : 0 < τ) (hτ' : τ ≤ 1) (ht : ∀ α, 0 < t α)
    (α β : V) : 0 < surfer τ t w α β := by
  rw [surfer_eq]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith)
    (outlinks_nonneg nonneg (fun γ => (ht γ).le) α β)) (mul_pos hτ (ht β))

/-- **Section 3.2** (`sec3.2:unique`): the random surfer with uniform teleportation is an
irreducible and aperiodic Markov chain, some power of its transition matrix being positive, and it
has a unique steady state, by the Perron–Frobenius theorem. -/
theorem surfer_isPrimitive [DecidableEq V] [Nonempty V] (nonneg : ∀ α β, 0 ≤ w α β) (hτ : 0 < τ)
    (hτ' : τ ≤ 1) :
    surfer τ (uniform V) w ∈ Matrix.rowStochastic ℝ V ∧ (surfer τ (uniform V) w).IsPrimitive ∧
      ∃! p, IsSteadyState (surfer τ (uniform V) w) p := by
  have stochastic := surfer_mem_rowStochastic nonneg hτ.le hτ' uniform_nonneg sum_uniform
  have h : (surfer τ (uniform V) w).IsPrimitive :=
    ⟨surfer_nonneg nonneg hτ.le hτ' uniform_nonneg, 1, one_pos, by
      simpa using surfer_pos nonneg hτ hτ' uniform_pos⟩
  refine ⟨stochastic, h, ?_⟩
  obtain ⟨p, hp⟩ := MarkovChain.exists_isStationary stochastic
  exact ⟨p, isSteadyState_iff_isStationary.2 hp, fun q hq =>
    (isSteadyState_iff_isStationary.1 hq).eq_of_isIrreducible h.isIrreducible hp⟩

/-- A step of the surfer multiplies the total of the absolute values of a row vector of sum zero by
at most `1 - τ`: only the links act on it. -/
theorem sum_abs_vecMul_surfer_le (nonneg : ∀ α β, 0 ≤ w α β) (hτ' : τ ≤ 1) (ht : ∀ α, 0 ≤ t α)
    (sum_t : ∑ α, t α = 1) {z : V → ℝ} (hz : ∑ α, z α = 0) :
    ∑ β, |∑ α, z α * surfer τ t w α β| ≤ (1 - τ) * ∑ α, |z α| := by
  have e (β : V) : ∑ α, z α * surfer τ t w α β =
      Matrix.vecMul z (fun α β => (1 - τ) * outlinks w t α β) β := by
    simp only [surfer_eq, mul_add, sum_add_distrib, ← sum_mul, hz, zero_mul, add_zero,
      Matrix.vecMul, dotProduct]
  simp only [e]
  exact MarkovChain.sum_abs_vecMul_le
    (fun α β => mul_nonneg (by linarith) (outlinks_nonneg nonneg ht α β))
    (fun α => by rw [← mul_sum, sum_outlinks w sum_t, mul_one]) z

/-- **Section 3.2** (`sec3.2:unique-nonuniform`): the random surfer has a unique steady state for
all teleportation weights `t`. Some of them may be zero; the proof is the contraction of
`sum_abs_vecMul_surfer_le`. -/
theorem existsUnique_isSteadyState_surfer (nonneg : ∀ α β, 0 ≤ w α β) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (ht : ∀ α, 0 ≤ t α) (sum_t : ∑ α, t α = 1) : ∃! p, IsSteadyState (surfer τ t w) p := by
  classical
  have : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at sum_t
  obtain ⟨p, hp⟩ := MarkovChain.exists_isStationary
    (surfer_mem_rowStochastic nonneg hτ.le hτ' ht sum_t)
  rw [← isSteadyState_iff_isStationary] at hp
  refine ⟨p, hp, fun q hq => ?_⟩
  have h := sum_abs_vecMul_surfer_le (τ := τ) nonneg hτ' ht sum_t (z := fun α => q α - p α)
    (by rw [sum_sub_distrib, hp.2.1, hq.2.1, sub_self])
  simp only [sub_mul, sum_sub_distrib, hp.2.2, hq.2.2] at h
  have h0 : 0 ≤ ∑ α, |q α - p α| := sum_nonneg fun _ _ => abs_nonneg _
  have h1 : ∑ α, |q α - p α| = 0 := by nlinarith
  funext α
  exact sub_eq_zero.1 (abs_eq_zero.1
    ((sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 h1 α (mem_univ α)))

/-- The exit probability of a module of the random surfer: each node `α` teleports the fraction
`τ ∑_{β ∉ i} t_β` of its weight `p_α` to the nodes outside of its module, and guides the fraction
`(1 - τ) ∑_{β ∉ i} w_αβ` along its links. -/
theorem exitRate_surfer [DecidableEq ι] (w : V → V → ℝ) (τ : ℝ) (p : V → ℝ) (c : V → ι) (i : ι) :
    exitRate (stepRate (surfer τ t w) p) c i =
      τ * (∑ β with c β ≠ i, t β) * ∑ α with c α = i, p α +
        (1 - τ) * ∑ α with c α = i, ∑ β with c β ≠ i, p α * outlinks w t α β := by
  rw [exitRate]
  simp only [mul_sum, sum_mul]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun α _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun β _ => by rw [stepRate, surfer_eq]; ring

/-- **Equation (6)** (`q_jump`): the exit probability of a module with `n_i` of the `n` nodes,
under uniform teleportation. Of the teleported weight, the fraction `(n - n_i) / n` leaves the
module. -/
theorem equation6 [DecidableEq ι] (w : V → V → ℝ) (τ : ℝ) (p : V → ℝ) (c : V → ι) (i : ι) :
    exitRate (stepRate (surfer τ (uniform V) w) p) c i =
      τ * ((Fintype.card V - #{α | c α = i}) / Fintype.card V) * ∑ α with c α = i, p α +
        (1 - τ) * ∑ α with c α = i, ∑ β with c β ≠ i, p α * outlinks w (uniform V) α β := by
  have h : ∑ β with c β ≠ i, uniform V β = (Fintype.card V - #{α | c α = i}) / Fintype.card V := by
    have hn : (Fintype.card V : ℝ) - #{α | c α = i} = #{α | c α ≠ i} := by
      rw [← card_univ, ← card_filter_add_card_filter_not (s := univ) (c · = i), Nat.cast_add,
        add_sub_cancel_left]
    rw [hn]
    simp only [uniform, sum_const, nsmul_eq_mul, mul_one_div]
  rw [exitRate_surfer, h]

/-- **Equation (7)** (`eq:exit-nonuniform`): the exit probability of a module with the teleportation
weights `t`. Of the teleported weight, the fraction `1 - ∑_{α ∈ i} t_α` leaves the module. -/
theorem equation7 [DecidableEq ι] (w : V → V → ℝ) (τ : ℝ) (sum_t : ∑ α, t α = 1) (p : V → ℝ)
    (c : V → ι) (i : ι) :
    exitRate (stepRate (surfer τ t w) p) c i =
      τ * (1 - ∑ α with c α = i, t α) * ∑ α with c α = i, p α +
        (1 - τ) * ∑ α with c α = i, ∑ β with c β ≠ i, p α * outlinks w t α β := by
  have h : ∑ β with c β ≠ i, t β = 1 - ∑ α with c α = i, t α := by
    rw [← sum_t, ← sum_filter_add_sum_filter_not univ (c · = i)]
    ring
  rw [exitRate_surfer, h]

end Rosvall2009
