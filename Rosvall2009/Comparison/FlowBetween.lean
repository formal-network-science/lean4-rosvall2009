module

public import Rosvall2009.Comparison.Flow

/-! # Fig. 3: the flow between the four modules

The rates at which the walker leaves the four modules of the two networks: `0.247` per step in the
network "flow", and `0.576` in the network "source-sink", where most steps leave a module. -/

public section

namespace Rosvall2009

open Finset Certificate

/-- **Section 4** (`sec4:flow-between`): in the network "flow" the walker switches between the four
modules of Fig. 3 on fewer than one step in four; in the network "source-sink" it does so on more
than one step in two, and the four modules have a high flow between them. The paper says this of any
partition of the network "source-sink" into several modules, without a precise meaning of "high";
that no partition is better than one single module is `figure3_sourceSink`. -/
theorem figure3_flow_between :
    (∀ p, IsSteadyState (surfer 0.15 (uniform (Fin 16)) (ofLinks flowLinks)) p →
      ∑ i, exitRate (stepRate (surfer 0.15 (uniform (Fin 16)) (ofLinks flowLinks)) p) fourModules i
        < 1 / 4) ∧
    ∀ p, IsSteadyState (surfer 0.15 (uniform (Fin 16)) (ofLinks sourceSinkLinks)) p →
      1 / 2 <
        ∑ i, exitRate (stepRate (surfer 0.15 (uniform (Fin 16)) (ofLinks sourceSinkLinks)) p)
          fourModules i := by
  have total {f : Fin 16 → Fin 16 → ℕ} {g : Fin 16 → Fin 16 → ℝ} {W : ℝ}
      (h : ∀ α β, W * g α β = f α β) :
      W * ∑ i, exitRate g fourModules i = (∑ k, cut f (module fourModules k) : ℕ) := by
    rw [mul_sum, Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← exitRate_const_mul]
    simp only [h]
    exact exitRate_cast f fourModules i
  constructor
  · intro p hp
    have h := total (flow_rates.step hp)
    rw [Flow.cut_total] at h
    norm_num at h ⊢
    linarith
  · intro p hp
    have h := total (sourceSink_rates.step hp)
    rw [SourceSink.cut_total] at h
    norm_num at h ⊢
    linarith

end Rosvall2009
