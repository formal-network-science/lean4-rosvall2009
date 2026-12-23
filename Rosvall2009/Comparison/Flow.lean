module

public import Rosvall2009.Comparison.FlowCertificate
public import Rosvall2009.Comparison.SourceSinkCertificate

/-! # The map equation in Fig. 3

The values of the map equation for four modules and for one module, on the two networks of Fig. 3, and
the partitions that minimize it: the four modules on the network "flow" (`figure3_flow`), and one
single module on the network "source-sink" (`figure3_sourceSink`). -/

@[expose] public section

namespace Rosvall2009

open Finset Real Certificate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The map equation of a network with natural rates -/

namespace Certificate

variable {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ] [DecidableEq κ]
  (d : V → ℕ) (f : V → V → ℕ)

/-- Eq. (4) for natural rates. -/
theorem mapEquation_cast (c : V → κ) :
    mapEquation (fun α => (d α : ℝ)) (exitRate (fun α β => (f α β : ℝ)) c) c =
      (∑ i, cut f (module c i) : ℕ) * logb 2 (∑ i, cut f (module c i) : ℕ) -
        2 * ∑ i, (cut f (module c i) : ℝ) * logb 2 (cut f (module c i)) -
        ∑ α, (d α : ℝ) * logb 2 (d α) +
        ∑ i, (cut f (module c i) + ∑ α ∈ module c i, d α : ℕ) *
          logb 2 (cut f (module c i) + ∑ α ∈ module c i, d α : ℕ) := by
  rw [equation4 (fun _ => Nat.cast_nonneg _) (exitRate_nonneg (fun _ _ => Nat.cast_nonneg _) c)]
  simp only [exitRate_cast]
  push_cast
  rfl

theorem cut_univ : cut f univ = 0 := by simp [cut]

theorem cut_empty : cut f ∅ = 0 := sum_empty

/-- When one module contains all nodes, whatever the names of the others, the walker never exits it,
and the map equation is the entropy of the visit rates. -/
theorem mapEquation_of_module_eq_univ [Nonempty V] {c : V → κ} {i : κ} (h : module c i = univ) :
    mapEquation (fun α => (d α : ℝ)) (exitRate (fun α β => (f α β : ℝ)) c) c =
      (∑ α, d α : ℕ) * logb 2 (∑ α, d α : ℕ) - ∑ α, (d α : ℝ) * logb 2 (d α) := by
  have h' (j : κ) (hj : j ≠ i) : module c j = ∅ := by
    refine filter_eq_empty_iff.2 fun α _ hα => hj ?_
    have : α ∈ module c i := h ▸ mem_univ α
    rw [← hα, (mem_filter.1 this).2]
  have hcut (j : κ) : cut f (module c j) = 0 := by
    by_cases hj : j = i
    · rw [hj, h, cut_univ]
    · rw [h' j hj, cut_empty]
  rw [mapEquation_cast]
  simp only [hcut, sum_const_zero, Nat.cast_zero, zero_mul, zero_add, mul_zero, zero_sub]
  rw [sum_eq_single i (fun j _ hj => by simp [h' j hj]) (by simp), h]
  ring

end Certificate

/-- Bounds of a logarithm from powers. -/
theorem logb_bounds {n g : ℕ} (hn : 0 < n) (h₁ : powLe 2 g n 8192 = true)
    (h₂ : powLe n 8192 2 (g + 1) = true) :
    (g : ℝ) ≤ 8192 * logb 2 n ∧ 8192 * logb 2 n ≤ g + 1 := by
  have e₁ : (2 : ℝ) ^ g ≤ (n : ℝ) ^ 8192 := cast_le_of_powLe h₁
  have e₂ : (n : ℝ) ^ 8192 ≤ (2 : ℝ) ^ (g + 1) := cast_le_of_powLe h₂
  have e₃ := logb_le_logb_of_le (b := 2) one_lt_two (by positivity) e₁
  have e₄ := logb_le_logb_of_le (b := 2) one_lt_two (by positivity) e₂
  rw [logb_two_pow, logb_pow] at e₃ e₄
  push_cast at e₃ e₄
  exact ⟨e₃, e₄⟩

/-! ### The network "flow" -/

namespace Certificate.Flow

theorem cut_modules : ∀ k, cut flowStep (module fourModules k) = 344224 := by decide +kernel

theorem visit_modules : ∀ k, ∑ α ∈ module fourModules k, flowVisit α = 1393920 := by
  decide +kernel

theorem cut_total : ∑ k, cut flowStep (module fourModules k) = 1376896 := by decide +kernel

theorem exceptions_eq : ∀ m ∈ exceptions, (excSet m : Finset (Fin 16)) = ∅ ∨
    ∃ k, (excSet m : Finset (Fin 16)) = module fourModules k := by decide +kernel

theorem bound (S : Finset (Fin 16)) : S = ∅ ∨ (∃ k, S = module fourModules k) ∨
    Bound 22359 (cut flowStep S) (∑ α ∈ S, flowVisit α) (∑ α ∈ S, share α) := by
  rcases bound_of_check flowVisit flowStep Fin.val_injective order_nodup mem_order
    (data_eq ▸ check_cert) S with ⟨m, hm, h⟩ | h
  · rw [eq_excSet h]
    rcases exceptions_eq m hm with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · exact .inr (.inr h)

theorem upper_modules : ∀ k, upper 1376896 (cut flowStep (module fourModules k))
    (∑ α ∈ module fourModules k, flowVisit α) (∑ α ∈ module fourModules k, share α) 20883 18834
    21227 = true := by decide +kernel

theorem minimal (c : Fin 16 → ι) :
    mapEquation (fun α => (flowVisit α : ℝ)) (exitRate (fun α β => (flowStep α β : ℝ)) fourModules)
        fourModules ≤
      mapEquation (fun α => (flowVisit α : ℝ)) (exitRate (fun α β => (flowStep α β : ℝ)) c) c :=
  minimal_of_bound flowVisit flowStep (C := 22359) (Y := share) (c₀ := fourModules)
    (by rw [cut_total]; norm_num)
    (by rw [cut_total]; exact slope_le (T := 1376896) (t := 22359) (by decide +kernel)) bound
    (by decide +kernel)
    (fun k => by
      rw [cut_total]
      exact modulePart_le_of_upper (by norm_num) (by rw [cut_modules]; norm_num) (upper_modules k)) c

/-- `∑ d log₂ d` for the visit rates. -/
theorem sum_visit : ∑ α, (flowVisit α : ℝ) * logb 2 (flowVisit α) =
    4 * ((239680 : ℕ) * logb 2 (239680 : ℕ) + (256000 : ℕ) * logb 2 (256000 : ℕ) +
      (457280 : ℕ) * logb 2 (457280 : ℕ) + (440960 : ℕ) * logb 2 (440960 : ℕ)) := by
  simp only [flowVisit, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, univ_eq_empty,
    sum_empty]
  ring

end Certificate.Flow

open Certificate.Flow in
/-- **Figure 3**(a) and (b) (`fig3:flow`), with `τ = 0.15`: `L = 3.33` bits for the four modules,
`L = 3.94` bits for one module, and the four modules minimize the map equation. -/
theorem figure3_flow {p : Fin 16 → ℝ}
    (hp : IsSteadyState (surfer 0.15 (uniform (Fin 16)) (ofLinks flowLinks)) p) :
    |codelength (surfer 0.15 (uniform (Fin 16)) (ofLinks flowLinks)) p fourModules - 3.33| < 0.005 ∧
    |codelength (surfer 0.15 (uniform (Fin 16)) (ofLinks flowLinks)) p (fun _ => ()) - 3.94|
      < 0.005 ∧
    ∀ c : Fin 16 → ι,
      codelength (surfer 0.15 (uniform (Fin 16)) (ofLinks flowLinks)) p fourModules ≤
        codelength (surfer 0.15 (uniform (Fin 16)) (ofLinks flowLinks)) p c := by
  have hW : ((5575680 : ℕ) : ℝ) ≠ 0 := by norm_num
  have four := mul_codelength hW (flow_rates.visit hp) (flow_rates.step hp) fourModules
  have one := mul_codelength hW (flow_rates.visit hp) (flow_rates.step hp) fun _ => ()
  rw [mapEquation_cast] at four
  simp only [cut_total] at four
  simp only [cut_modules, visit_modules, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_visit] at four
  rw [mapEquation_of_module_eq_univ _ _ (i := ()) (by ext; simp [module]), flow_rates.sum_eq,
    sum_visit] at one
  have b₁ := logb_bounds (n := 5575680) (g := 183588) (by norm_num) (by decide +kernel)
    (by decide +kernel)
  have b₂ := logb_bounds (n := 1376896) (g := 167059) (by norm_num) (by decide +kernel)
    (by decide +kernel)
  have b₃ := logb_bounds (n := 344224) (g := 150675) (by norm_num) (by decide +kernel)
    (by decide +kernel)
  have b₄ := logb_bounds (n := 239680) (g := 146397) (by norm_num) (by decide +kernel)
    (by decide +kernel)
  have b₅ := logb_bounds (n := 256000) (g := 147175) (by norm_num) (by decide +kernel)
    (by decide +kernel)
  have b₆ := logb_bounds (n := 457280) (g := 154031) (by norm_num) (by decide +kernel)
    (by decide +kernel)
  have b₇ := logb_bounds (n := 440960) (g := 153602) (by norm_num) (by decide +kernel)
    (by decide +kernel)
  have b₈ := logb_bounds (n := 1738144) (g := 169812) (by norm_num) (by decide +kernel)
    (by decide +kernel)
  norm_num only at four one b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈
  refine ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩, fun c => ?_⟩
  have h := minimal c
  rw [← mul_codelength hW (flow_rates.visit hp) (flow_rates.step hp),
    ← mul_codelength hW (flow_rates.visit hp) (flow_rates.step hp)] at h
  exact le_of_mul_le_mul_left h (by norm_num)

/-! ### The network "source-sink" -/

namespace Certificate.SourceSink

theorem cut_modules : ∀ k, cut sourceSinkStep (module fourModules k) = 6304 := by decide +kernel

theorem visit_modules : ∀ k, ∑ α ∈ module fourModules k, sourceSinkVisit α = 10944 := by
  decide +kernel

theorem cut_total : ∑ k, cut sourceSinkStep (module fourModules k) = 25216 := by decide +kernel

theorem exceptions_eq : ∀ m ∈ exceptions, (excSet m : Finset (Fin 16)) = ∅ ∨
    (excSet m : Finset (Fin 16)) = univ := by decide +kernel

theorem bound (S : Finset (Fin 16)) : S = ∅ ∨ S = univ ∨
    Bound 15028 (cut sourceSinkStep S) (∑ α ∈ S, sourceSinkVisit α) (∑ α ∈ S, share α) := by
  rcases bound_of_check sourceSinkVisit sourceSinkStep Fin.val_injective order_nodup mem_order
    (data_eq ▸ check_cert) S with ⟨m, hm, h⟩ | h
  · rw [eq_excSet h]
    rcases exceptions_eq m hm with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · exact .inr (.inr h)

theorem sum_share : 43776 * 15788 + 1478 * 9631 ≤ ∑ α, share α := by decide +kernel

/-- One single module minimizes the map equation. -/
theorem minimal (c : Fin 16 → ι) :
    ((43776 : ℕ) : ℝ) * logb 2 (43776 : ℕ) -
        ∑ α, (sourceSinkVisit α : ℝ) * logb 2 (sourceSinkVisit α) ≤
      mapEquation (fun α => (sourceSinkVisit α : ℝ))
        (exitRate (fun α β => (sourceSinkStep α β : ℝ)) c) c := by
  by_cases h : ∃ i, module c i = univ
  · obtain ⟨i, h⟩ := h
    rw [mapEquation_of_module_eq_univ _ _ h, sourceSink_rates.sum_eq]
  · push Not at h
    refine le_trans ?_ (le_mapEquation_of_bound sourceSinkVisit sourceSinkStep (C := 15028)
      (Y := share) (Q := 9631) (by norm_num) (slope_le (by decide +kernel)) c fun i =>
        (bound (module c i)).imp_right fun h' => h'.resolve_left (h i))
    have e₁ := mul_le_mul_of_nonneg_left
      (mul_logb_le_of_powLe (k := 43776) (g := 15788) (by norm_num) (by decide +kernel))
      (show (0 : ℝ) ≤ 43776 by norm_num)
    have e₂ := (Nat.cast_le (α := ℝ)).2 sum_share
    have e₃ := div_log_two_lt
    have e₄ : ((9631 : ℕ) : ℝ) / log 2 = 1024 / log 2 * (9631 / 1024) := by push_cast; ring
    rw [e₄]
    push_cast at e₁ e₂ ⊢
    linarith

/-- `∑ d log₂ d` for the visit rates. -/
theorem sum_visit : ∑ α, (sourceSinkVisit α : ℝ) * logb 2 (sourceSinkVisit α) =
    4 * ((3280 : ℕ) * logb 2 (3280 : ℕ) + (3824 : ℕ) * logb 2 (3824 : ℕ)) +
      8 * ((1920 : ℕ) * logb 2 (1920 : ℕ)) := by
  simp only [sourceSinkVisit, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    univ_eq_empty, sum_empty]
  ring

end Certificate.SourceSink

open Certificate.SourceSink in
/-- **Figure 3**(c) and (d) (`fig3:source-sink`), with `τ = 0.15`: `L = 4.58` bits for the four
modules, `L = 3.93` bits for one module, and one module minimizes the map equation. -/
theorem figure3_sourceSink {p : Fin 16 → ℝ}
    (hp : IsSteadyState (surfer 0.15 (uniform (Fin 16)) (ofLinks sourceSinkLinks)) p) :
    |codelength (surfer 0.15 (uniform (Fin 16)) (ofLinks sourceSinkLinks)) p fourModules - 4.58|
      < 0.005 ∧
    |codelength (surfer 0.15 (uniform (Fin 16)) (ofLinks sourceSinkLinks)) p (fun _ => ()) - 3.93|
      < 0.005 ∧
    ∀ c : Fin 16 → ι,
      codelength (surfer 0.15 (uniform (Fin 16)) (ofLinks sourceSinkLinks)) p (fun _ => ()) ≤
        codelength (surfer 0.15 (uniform (Fin 16)) (ofLinks sourceSinkLinks)) p c := by
  have hW : ((43776 : ℕ) : ℝ) ≠ 0 := by norm_num
  have four := mul_codelength hW (sourceSink_rates.visit hp) (sourceSink_rates.step hp) fourModules
  have one := mul_codelength hW (sourceSink_rates.visit hp) (sourceSink_rates.step hp) fun _ => ()
  rw [mapEquation_cast] at four
  simp only [cut_total] at four
  simp only [cut_modules, visit_modules, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_visit] at four
  rw [mapEquation_of_module_eq_univ _ _ (i := ()) (by ext; simp [module]),
    sourceSink_rates.sum_eq] at one
  have min (c : Fin 16 → ι) :
      codelength (surfer 0.15 (uniform (Fin 16)) (ofLinks sourceSinkLinks)) p (fun _ => ()) ≤
        codelength (surfer 0.15 (uniform (Fin 16)) (ofLinks sourceSinkLinks)) p c := by
    have h := minimal c
    rw [← one, ← mul_codelength hW (sourceSink_rates.visit hp) (sourceSink_rates.step hp)] at h
    exact le_of_mul_le_mul_left h (by norm_num)
  rw [sum_visit] at one
  have b₁ := logb_bounds (n := 43776) (g := 126303) (by norm_num) (by decide +kernel)
    (by decide +kernel)
  have b₂ := logb_bounds (n := 25216) (g := 119783) (by norm_num) (by decide +kernel)
    (by decide +kernel)
  have b₃ := logb_bounds (n := 6304) (g := 103399) (by norm_num) (by decide +kernel)
    (by decide +kernel)
  have b₄ := logb_bounds (n := 3280) (g := 95678) (by norm_num) (by decide +kernel)
    (by decide +kernel)
  have b₅ := logb_bounds (n := 1920) (g := 89349) (by norm_num) (by decide +kernel)
    (by decide +kernel)
  have b₆ := logb_bounds (n := 3824) (g := 97491) (by norm_num) (by decide +kernel)
    (by decide +kernel)
  have b₇ := logb_bounds (n := 17248) (g := 115295) (by norm_num) (by decide +kernel)
    (by decide +kernel)
  norm_num only at four one b₁ b₂ b₃ b₄ b₅ b₆ b₇
  exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩, min⟩

end Rosvall2009
