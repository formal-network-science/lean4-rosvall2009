module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp

/-! # Modularity as a one-step autocovariance

Delvenne, Yaliraki and Barahona, *Stability of graph communities across time scales* (2010): on an
undirected network, modularity is the clustered autocovariance of the random walk at time one,
`trace (Hᵀ (Π M - π πᵀ) H)`, where `Π` is the diagonal matrix of the stationary distribution
`π_α = d_α / 2m`, `M_αβ = A_αβ / d_α` are the transition probabilities, and `H` is the indicator
matrix of the partition. -/

public section

namespace External.Delvenne2010

open Finset

variable {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]

/-- The autocovariance at time one of a stationary walk, clustered by the partition `c`: the
probability of being in the same community at two successive steps, minus that probability for two
independent positions. The stationary distribution is `π`, and `M` are the transition
probabilities. -/
@[expose] def autocovariance (π : V → ℝ) (M : V → V → ℝ) (c : V → ι) : ℝ :=
  ∑ i, ∑ α with c α = i, ∑ β with c β = i, (π α * M α β - π α * π β)

/-- For an undirected network with adjacency matrix `A`, degrees `d` and `2m = ∑ d`, the
autocovariance at time one (`sec4:delvenne`) is the modularity
`∑_i ∑_{α, β ∈ i} (A_αβ - d_α d_β / 2m) / 2m`. -/
theorem autocovariance_one_eq {A : V → V → ℝ} (nonneg : ∀ α β, 0 ≤ A α β) (c : V → ι) :
    autocovariance (fun α => (∑ β, A α β) / ∑ γ, ∑ δ, A γ δ) (fun α β => A α β / ∑ γ, A α γ) c =
      ∑ i, ∑ α with c α = i, ∑ β with c β = i,
        (A α β - (∑ γ, A α γ) * (∑ γ, A β γ) / ∑ γ, ∑ δ, A γ δ) / ∑ γ, ∑ δ, A γ δ := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun α _ => sum_congr rfl fun β _ => ?_
  have h0 : ∑ γ, A α γ = 0 → A α β = 0 := fun h =>
    (sum_eq_zero_iff_of_nonneg fun γ _ => nonneg α γ).1 h β (mem_univ β)
  beta_reduce
  generalize ∑ γ, A α γ = dα at h0 ⊢
  generalize ∑ γ, A β γ = dβ
  generalize ∑ γ, ∑ δ, A γ δ = D
  rcases eq_or_ne dα 0 with h | h
  · simp [h, h0 h]
  · rcases eq_or_ne D 0 with hD | hD
    · simp [hD]
    · field_simp

end External.Delvenne2010
