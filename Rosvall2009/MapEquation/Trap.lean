module

public import Rosvall2009.MapEquation.Directed

/-! # Small teleportation probabilities

Section 3.2: as `τ → 0`, the random surfer gets trapped in small clusters that do not point back
into the bulk of the network. The paper cites Boldi, Santini and Vigna, *PageRank: functional
dependencies*, ACM Trans. Inf. Syst. 27 (2009), for this. The proof here is the balance of the flow
into the cluster, which is at most `τ`. -/

@[expose] public section

namespace Rosvall2009

open Finset Filter Topology

variable {V : Type*} [Fintype V] {w : V → V → ℝ}

/-- **Section 3.2** (`sec3.2:trap`): when every node leads to the cluster `C` along the links, no
link leaves `C`, and every node of `C` has a link, the visit frequencies of the nodes outside `C`
tend to `0` as `τ → 0`. From a node of `C` without a link the surfer would teleport out of `C`. -/
theorem tendsto_trapped (nonneg : ∀ α β, 0 ≤ w α β) {C : Set V}
    (closed : ∀ α ∈ C, ∀ β ∉ C, w α β = 0) (outlink : ∀ α ∈ C, ∃ β, w α β ≠ 0)
    (reach : ∀ α, ∃ β ∈ C, Relation.ReflTransGen (fun x y => 0 < w x y) α β) {p : ℝ → V → ℝ}
    (hp : ∀ τ, 0 < τ → τ ≤ 1 → IsSteadyState (surfer τ (uniform V) w) (p τ)) {α : V} (hα : α ∉ C) :
    Tendsto (fun τ => p τ α) (𝓝[>] 0) (𝓝 0) := by
  classical
  have : Nonempty V := ⟨α⟩
  set c : V → Bool := fun α => decide (α ∈ C) with hc
  have small : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ ∧ τ < 1 :=
    Ioo_mem_nhdsGT one_pos
  -- the flow into `C` is the flow out of `C`, which is at most `τ`
  have flow : ∀ τ, 0 < τ → τ < 1 → ∀ α ∉ C, ∀ β ∈ C,
      p τ α * surfer τ (uniform V) w α β ≤ τ := by
    intro τ h0 h1 α hα β hβ
    have hs := hp τ h0 h1.le
    have pos (α β : V) : 0 ≤ stepRate (surfer τ (uniform V) w) (p τ) α β :=
      stepRate_nonneg (surfer_nonneg nonneg h0.le h1.le uniform_nonneg) hs.1 α β
    calc p τ α * surfer τ (uniform V) w α β
        ≤ ∑ α with c α ≠ true, ∑ β with c β = true,
            stepRate (surfer τ (uniform V) w) (p τ) α β := by
          refine le_trans ?_ (single_le_sum (f := fun α => ∑ β with c β = true,
            stepRate (surfer τ (uniform V) w) (p τ) α β)
            (fun α _ => sum_nonneg fun β _ => pos α β)
            (mem_filter.2 ⟨mem_univ α, by simpa [hc] using hα⟩))
          exact single_le_sum (f := fun β => stepRate (surfer τ (uniform V) w) (p τ) α β)
            (fun β _ => pos α β) (mem_filter.2 ⟨mem_univ β, by simpa [hc] using hβ⟩)
      _ = ∑ α with c α = true, ∑ β with c β ≠ true,
            stepRate (surfer τ (uniform V) w) (p τ) α β :=
          sum_enter_eq_exitRate (sum_surfer w τ sum_uniform) hs c true
      _ ≤ ∑ α with c α = true, p τ α * τ := by
          refine sum_le_sum fun α hα => ?_
          have hα : α ∈ C := by simpa [hc] using hα
          have hw : ∑ γ, w α γ ≠ 0 := fun h => by
            obtain ⟨γ, hγ⟩ := outlink α hα
            exact hγ ((sum_eq_zero_iff_of_nonneg fun γ _ => nonneg α γ).1 h γ (mem_univ γ))
          have e : p τ α * τ = ∑ β, p τ α * (τ * uniform V β) := by
            rw [← mul_sum, ← mul_sum, sum_uniform, mul_one]
          rw [e]
          refine (sum_le_sum fun β hβ => le_of_eq ?_).trans (sum_le_univ_sum_of_nonneg fun β =>
            mul_nonneg (hs.1 α) (mul_nonneg h0.le (uniform_nonneg β)))
          have hβ : β ∉ C := by simpa [hc] using hβ
          rw [stepRate, surfer_eq, outlinks]
          simp [hw, closed α hα β hβ]
      _ ≤ ∑ α, p τ α * τ := sum_le_univ_sum_of_nonneg fun α => mul_nonneg (hs.1 α) h0.le
      _ = τ := by rw [← sum_mul, hs.2.1, one_mul]
  obtain ⟨β, hβ, h⟩ := reach α
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd hβ hα
  | @head a b h _ ih =>
    -- the flow from `a` to `b` tends to zero
    have hs : ∑ γ, w a γ ≠ 0 := (h.trans_le
      (single_le_sum (f := w a) (fun γ _ => nonneg a γ) (mem_univ b))).ne'
    set r := w a b / ∑ γ, w a γ with hr
    have hr0 : 0 < r := div_pos h ((sum_nonneg fun γ _ => nonneg a γ).lt_of_ne' hs)
    have hle {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
        p τ a * ((1 - τ) * r) ≤ p τ a * surfer τ (uniform V) w a b := by
      refine mul_le_mul_of_nonneg_left ?_ ((hp τ h0 h1.le).1 a)
      rw [surfer_eq, outlinks]
      simp only [hs, ite_false]
      exact le_add_of_nonneg_right (mul_nonneg h0.le (uniform_nonneg b))
    obtain ⟨g, hg, hle'⟩ : ∃ g : ℝ → ℝ, Tendsto g (𝓝[>] 0) (𝓝 0) ∧ ∀ τ, 0 < τ → τ < 1 →
        p τ a * surfer τ (uniform V) w a b ≤ g τ := by
      by_cases hb : b ∈ C
      · exact ⟨id, tendsto_nhdsWithin_of_tendsto_nhds tendsto_id, fun τ h0 h1 =>
          flow τ h0 h1 a hα b hb⟩
      · refine ⟨fun τ => p τ b, ih hb, fun τ h0 h1 => ?_⟩
        have hs := hp τ h0 h1.le
        refine le_of_le_of_eq ?_ (hs.2.2 b)
        exact single_le_sum (f := fun α => p τ α * surfer τ (uniform V) w α b) (fun α _ =>
          mul_nonneg (hs.1 α) (surfer_nonneg nonneg h0.le h1.le uniform_nonneg α b)) (mem_univ a)
    have hlim : Tendsto (fun τ => g τ / ((1 - τ) * r)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun τ : ℝ => (1 - τ) * r) (𝓝[>] 0) (𝓝 ((1 - 0) * r)) :=
        tendsto_nhdsWithin_of_tendsto_nhds
          (by fun_prop : Continuous fun τ : ℝ => (1 - τ) * r).continuousAt
      have := hg.div h1 (by simpa using hr0.ne')
      rw [zero_div] at this
      exact this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [small] with τ hτ using (hp τ hτ.1 hτ.2.le).1 a
    · filter_upwards [small] with τ hτ
      rw [le_div_iff₀ (mul_pos (by linarith [hτ.2]) hr0)]
      exact (hle hτ.1 hτ.2).trans (hle' τ hτ.1 hτ.2)

end Rosvall2009
