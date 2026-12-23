module

public import Rosvall2009.Certificate.Partition
public import Rosvall2009.MapEquation.Directed

/-! # The rates of the random surfer on the networks of Fig. 3

The random surfer with teleportation probability `0.15` on a network of `16` nodes whose nodes have at
most three outgoing links has transition probabilities that are multiples of `1 / 1920`. Its steady
state and the rates of its steps are then multiples of one unit fraction, which `Rates.visit` and
`Rates.step` read off natural numbers that satisfy the equations of a steady state. -/

@[expose] public section

namespace Rosvall2009

open Finset Real

/-- The number of outgoing links of a node. -/
def outCount (links : List (Fin 16 × Fin 16)) (α : Fin 16) : ℕ :=
  ∑ β, if (α, β) ∈ links then 1 else 0

/-- `1920` times the transition probabilities of the random surfer. -/
def surferNat (links : List (Fin 16 × Fin 16)) (α β : Fin 16) : ℕ :=
  if outCount links α = 0 then 120 else (if (α, β) ∈ links then 1632 / outCount links α else 0) + 18

/-- The numbers `d` and `f` are proportional to the visit rates and to the rates of the steps of the
random surfer on the network, with the total visit rate `W`. -/
structure Rates (links : List (Fin 16 × Fin 16)) (W : ℕ) (d : Fin 16 → ℕ)
    (f : Fin 16 → Fin 16 → ℕ) : Prop where
  pos : 0 < W
  sum_eq : ∑ α, d α = W
  dvd : ∀ α, outCount links α = 0 ∨ outCount links α ∣ 1632
  step_eq : ∀ α β, 1920 * f α β = d α * surferNat links α β
  steady : ∀ β, ∑ α, f α β = d β

variable {links : List (Fin 16 × Fin 16)} {W : ℕ} {d : Fin 16 → ℕ} {f : Fin 16 → Fin 16 → ℕ}

theorem ofLinks_eq (links : List (Fin 16 × Fin 16)) (α β : Fin 16) :
    ofLinks links α β = ((if (α, β) ∈ links then 1 else 0 : ℕ) : ℝ) := by
  rw [ofLinks]; split_ifs <;> simp

theorem sum_ofLinks (links : List (Fin 16 × Fin 16)) (α : Fin 16) :
    ∑ β, ofLinks links α β = outCount links α := by
  simp only [ofLinks_eq, outCount, Nat.cast_sum]

namespace Rates

variable (h : Rates links W d f)
include h

theorem surfer_eq (α β : Fin 16) :
    surfer 0.15 (uniform (Fin 16)) (ofLinks links) α β = surferNat links α β / 1920 := by
  rw [surfer, sum_ofLinks, surferNat, uniform, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos (outCount links α) with h0 | h0
  · simp only [h0, Nat.cast_zero, ite_true]
    norm_num
  · have h1 : (outCount links α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
    rw [ite_eq_right h1, ite_eq_right h0.ne', ofLinks_eq]
    have h2 := (h.dvd α).resolve_left h0.ne'
    split_ifs with h3
    · push_cast [Nat.cast_div h2 h1]
      field_simp
      ring
    · norm_num

theorem isSteadyState :
    IsSteadyState (surfer 0.15 (uniform (Fin 16)) (ofLinks links)) (fun α => (d α : ℝ) / W) := by
  have hW : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h.pos.ne'
  refine ⟨fun α => by positivity, ?_, fun β => ?_⟩
  · rw [← sum_div, ← Nat.cast_sum, h.sum_eq, div_self hW]
  · have e (α : Fin 16) : (d α : ℝ) * surferNat links α β = 1920 * f α β := by
      exact_mod_cast (h.step_eq α β).symm
    have e2 : (∑ α, (f α β : ℝ)) = d β := by exact_mod_cast h.steady β
    simp only [h.surfer_eq, div_mul_div_comm, e, ← sum_div, ← mul_sum, e2]
    field_simp

variable {p : Fin 16 → ℝ} (hp : IsSteadyState (surfer 0.15 (uniform (Fin 16)) (ofLinks links)) p)
include hp

theorem visit (α : Fin 16) : W * p α = d α := by
  have hW : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h.pos.ne'
  have := (existsUnique_isSteadyState_surfer (w := ofLinks links) (τ := 0.15)
    (fun α β => by rw [ofLinks_eq]; positivity) (by norm_num) (by norm_num)
    (t := uniform (Fin 16)) (fun α => uniform_nonneg α) (sum_uniform)).unique hp h.isSteadyState
  rw [this]
  field_simp

theorem step (α β : Fin 16) :
    W * stepRate (surfer 0.15 (uniform (Fin 16)) (ofLinks links)) p α β = f α β := by
  have e : (d α : ℝ) * surferNat links α β = 1920 * f α β := by
    exact_mod_cast (h.step_eq α β).symm
  rw [stepRate, ← mul_assoc, h.visit hp, h.surfer_eq, ← mul_div_assoc, e]
  field_simp

end Rates

/-! ### The numbers for the two networks -/

/-- The visit rates of the network "flow", in units of `1 / 5575680`. -/
def flowVisit : Fin 16 → ℕ :=
  ![239680, 256000, 457280, 440960, 256000, 457280, 440960, 239680, 457280, 440960, 239680, 256000,
    440960, 239680, 256000, 457280]

/-- The rates of the steps in the network "flow", in units of `1 / 5575680`. -/
def flowStep (α β : Fin 16) : ℕ := flowVisit α * surferNat flowLinks α β / 1920

theorem flow_rates : Rates flowLinks 5575680 flowVisit flowStep where
  pos := by norm_num
  sum_eq := by decide +kernel
  dvd := by decide +kernel
  step_eq := by decide +kernel
  steady := by decide +kernel

/-- The visit rates of the network "source-sink", in units of `1 / 43776`. -/
def sourceSinkVisit : Fin 16 → ℕ :=
  ![3280, 1920, 3824, 1920, 1920, 3824, 1920, 3280, 3824, 1920, 3280, 1920, 1920, 3280, 1920, 3824]

/-- The rates of the steps in the network "source-sink", in units of `1 / 43776`. -/
def sourceSinkStep (α β : Fin 16) : ℕ := sourceSinkVisit α * surferNat sourceSinkLinks α β / 1920

theorem sourceSink_rates : Rates sourceSinkLinks 43776 sourceSinkVisit sourceSinkStep where
  pos := by norm_num
  sum_eq := by decide +kernel
  dvd := by decide +kernel
  step_eq := by decide +kernel
  steady := by decide +kernel

end Rosvall2009
