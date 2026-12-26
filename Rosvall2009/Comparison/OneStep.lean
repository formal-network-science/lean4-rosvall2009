module

public import Rosvall2009.External.Delvenne2010.OneStep
public import Rosvall2009.MapEquation.Undirected

/-! # Modularity as a one-step measure of movement

Section 4 of the paper, after Delvenne, Yaliraki and Barahona: on an undirected network with
positive total weight, modularity compares the module of the walker before and after one step. -/

public section

namespace Rosvall2009

open Finset

variable {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]

/-- **Section 4** (`sec4:one-step`): modularity is a one-step measure of movement. On an undirected
network with positive total weight, it is the probability that a walker at a node drawn from the
relative weights `p` is in the same module before and after a step, minus this probability for two
independent positions. Isolated nodes have `p α = 0`, so the walk takes place on the nodes of
positive degree. Without any link `p` is zero, not a probability vector, and the identity reads
`0 = 0`. -/
theorem modularity_eq_one_step {w : V → V → ℝ} (nonneg : ∀ α β, 0 ≤ w α β)
    (undirected : ∀ α β, w α β = w β α) {p : V → ℝ} (hp : ∀ α, p α = ∑ β, relativeWeight w α β)
    (c : V → ι) :
    modularity w c = ∑ i, (∑ α with c α = i, ∑ β with c β = i, stepRate (linkWalk w) p α β -
      moduleVisit p c i * moduleVisit p c i) := by
  have hp' (α : V) : p α = (∑ β, w α β) / ∑ γ, ∑ δ, w γ δ := by rw [hp, sum_relativeWeight]
  have h := External.Delvenne2010.autocovariance_one_eq nonneg c
  rw [External.Delvenne2010.autocovariance] at h
  have e₁ : ∑ i, (∑ α with c α = i, ∑ β with c β = i, stepRate (linkWalk w) p α β -
      moduleVisit p c i * moduleVisit p c i) =
      ∑ i, ∑ α with c α = i, ∑ β with c β = i,
        ((∑ β, w α β) / (∑ γ, ∑ δ, w γ δ) * (w α β / ∑ γ, w α γ) -
          (∑ β, w α β) / (∑ γ, ∑ δ, w γ δ) * ((∑ γ, w β γ) / ∑ γ, ∑ δ, w γ δ)) := by
    simp only [sum_sub_distrib, moduleVisit, stepRate, linkWalk, hp', sum_mul_sum]
  rw [e₁, h, modularity]
  refine sum_congr rfl fun i _ => ?_
  have e₂ : ∑ β with c β = i, ∑ α, w α β = ∑ β with c β = i, ∑ α, w β α :=
    sum_congr rfl fun β _ => sum_congr rfl fun α _ => undirected α β
  rw [e₂, sum_mul_sum, sum_comm (s := {β | c β = i})]
  simp only [sub_div, sum_sub_distrib, sum_div]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun α _ => sum_congr rfl fun β _ => ?_
  rw [div_div, sq]

end Rosvall2009
