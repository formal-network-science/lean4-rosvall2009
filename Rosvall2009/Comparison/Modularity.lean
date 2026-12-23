module

public import Rosvall2009.Comparison.Rates

/-! # Modularity in Fig. 3

The values of the modularity, Eq. (8), for four modules and for one module on the two networks of
Fig. 3, and the four modules as the partition that maximizes it (`figure3_modularity`). For each set of
nodes with `m` nodes, `w` links inside, and total weights `i` and `o` of the links that enter and
leave its nodes, `80 w ≤ 4 i o + 55 m`. The sum of this bound over the modules of a partition is the
claim. A search that cuts a branch when one inequality gives the bound for all its sets checks it. -/

@[expose] public section

namespace Rosvall2009

open Finset Certificate

namespace Certificate

/-! ### The search -/

/-- The sum of `s` and of the positive parts of `80 o - (4 i₀ o + 4 o₀ i + 55)` over the undecided
nodes, with the out-weight `o` (`Node.d`) and the in-weight `i` (`Node.y`) of a node, and those of the
chosen set, `o₀` and `i₀`. -/
def gain (i₀ o₀ : ℕ) : List Node → ℕ → ℕ
  | u :: us, s => gain i₀ o₀ us (s + (80 * u.d - (4 * i₀ * u.d + 4 * o₀ * u.y + 55)))
  | [], s => s

/-- One inequality for all sets of a branch; `k` is the weight of the links from the chosen nodes to
the excluded ones, `o` and `i` are the out-weight and the in-weight of the chosen nodes, and `m` is
their number. -/
def leafQ (us : List Node) (a b : List ℕ) (k o i m : ℕ) : Bool :=
  Nat.ble (gain i o us (80 * o)) (80 * lo a b k + (4 * i * o + 55 * m))

/-- The search through all sets of nodes. -/
def searchQ : List Node → List ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | u :: us, a :: as, b :: bs, k, o, i, m =>
    leafQ (u :: us) (a :: as) (b :: bs) k o i m ||
      (searchQ us (as.zipWith (· + ·) u.row) bs (k + b) (o + u.d) (i + u.y) (m + 1) &&
        searchQ us as (bs.zipWith (· + ·) u.col) (k + a) o i m)
  | us, a, b, k, o, i, m => leafQ us a b k o i m

variable {V : Type*} (f : V → V → ℕ) (s : V → Bool) (id d y : V → ℕ)

theorem pick_le_gain (i₀ o₀ : ℕ) (l : List V) (n : ℕ) :
    n + 80 * pick s d l ≤ gain i₀ o₀ (nodes id d y f l) n +
      (4 * i₀ * pick s d l + 4 * o₀ * pick s y l + 55 * pick s (fun _ => 1) l) := by
  induction l generalizing n with
  | nil => simp [pick, nodes, gain]
  | cons u l ih =>
    have h := ih (n + (80 * d u - (4 * i₀ * d u + 4 * o₀ * y u + 55)))
    simp only [nodes, gain, pick, List.map_cons, List.sum_cons] at h ⊢
    cases s u
    · simp only [Bool.cond_false, zero_add]; omega
    · simp only [Bool.cond_true, mul_add, mul_one]; omega

theorem leafQ_sound {l : List V} {a b : V → ℕ} {k o i m : ℕ}
    (h : leafQ (nodes id d y f l) (l.map a) (l.map b) k o i m = true) :
    80 * (o + pick s d l) ≤ 80 * out f s l a b k +
      (4 * ((i + pick s y l) * (o + pick s d l)) + 55 * (m + pick s (fun _ => 1) l)) := by
  have h₁ : gain i o (nodes id d y f l) (80 * o) ≤
      80 * lo (l.map a) (l.map b) k + (4 * i * o + 55 * m) := Nat.le_of_ble_eq_true h
  have h₂ := pick_le_gain f s id d y i o l (80 * o)
  have h₃ := lo_le_out f s a b l k
  nlinarith [Nat.zero_le (pick s y l * pick s d l)]

theorem searchQ_sound : ∀ {l : List V} {a b : V → ℕ} {k o i m : ℕ},
    searchQ (nodes id d y f l) (l.map a) (l.map b) k o i m = true →
      80 * (o + pick s d l) ≤ 80 * out f s l a b k +
        (4 * ((i + pick s y l) * (o + pick s d l)) + 55 * (m + pick s (fun _ => 1) l)) := by
  intro l
  induction l with
  | nil => intro a b k o i m h; exact leafQ_sound f s id d y (l := []) h
  | cons u l ih =>
    intro a b k o i m h
    simp only [searchQ, nodes, List.map_cons, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h₁, h₂⟩
    · exact leafQ_sound f s id d y (l := u :: l) h
    · rw [List.zipWith_map, List.zipWith_self] at h₁ h₂
      have e₁ := ih h₁
      have e₂ := ih h₂
      rw [out_cons]
      simp only [pick, List.map_cons, List.sum_cons] at e₁ e₂ ⊢
      cases s u
      · simpa only [Bool.cond_false, zero_add] using e₂
      · simpa only [Bool.cond_true, add_assoc] using e₁

end Certificate

/-! ### The two networks -/

/-- The weight of a link, as a natural number. -/
def linkNat (links : List (Fin 16 × Fin 16)) (α β : Fin 16) : ℕ := if (α, β) ∈ links then 1 else 0

/-- The number of incoming links of a node. -/
def inCount (links : List (Fin 16 × Fin 16)) (β : Fin 16) : ℕ := ∑ α, linkNat links α β

/-- An order of the nodes with a short search, for each of the two networks. -/
def flowOrder : List (Fin 16) := [12, 15, 3, 9, 6, 13, 2, 0, 8, 10, 7, 5, 4, 14, 11, 1]

@[inherit_doc flowOrder]
def sourceSinkOrder : List (Fin 16) := [2, 8, 5, 15, 10, 0, 7, 6, 9, 3, 12, 11, 4, 1, 14, 13]

theorem search_flow : searchQ (nodes Fin.val (outCount flowLinks) (inCount flowLinks)
      (linkNat flowLinks) flowOrder) (flowOrder.map fun _ => 0) (flowOrder.map fun _ => 0)
    0 0 0 0 = true := by decide +kernel

theorem search_sourceSink : searchQ (nodes Fin.val (outCount sourceSinkLinks)
      (inCount sourceSinkLinks) (linkNat sourceSinkLinks) sourceSinkOrder)
    (sourceSinkOrder.map fun _ => 0) (sourceSinkOrder.map fun _ => 0) 0 0 0 0 = true := by
  decide +kernel

/-- The bound for all sets of nodes, on both networks. -/
theorem modularity_bound {links : List (Fin 16 × Fin 16)}
    (h : links ∈ [flowLinks, sourceSinkLinks]) (S : Finset (Fin 16)) :
    80 * ∑ α ∈ S, outCount links α ≤ 80 * cut (linkNat links) S +
      (4 * ((∑ α ∈ S, inCount links α) * ∑ α ∈ S, outCount links α) + 55 * #S) := by
  have main {l : List (Fin 16)} (nodup : l.Nodup) (all : ∀ v, v ∈ l)
      (hs : searchQ (nodes Fin.val (outCount links) (inCount links) (linkNat links) l)
        (l.map fun _ => 0) (l.map fun _ => 0) 0 0 0 0 = true) :
      80 * ∑ α ∈ S, outCount links α ≤ 80 * cut (linkNat links) S +
        (4 * ((∑ α ∈ S, inCount links α) * ∑ α ∈ S, outCount links α) + 55 * #S) := by
    have := searchQ_sound (linkNat links) (fun v => decide (v ∈ S)) Fin.val (outCount links)
      (inCount links) hs
    rw [out_eq_cut _ nodup all, pick_eq_sum nodup all, pick_eq_sum nodup all,
      pick_eq_sum nodup all, sum_const, smul_eq_mul, mul_one] at this
    simpa only [zero_add] using this
  rcases List.mem_pair.1 h with rfl | rfl
  · exact main (l := flowOrder) (by decide +kernel) (by decide +kernel) search_flow
  · exact main (l := sourceSinkOrder) (by decide +kernel) (by decide +kernel) search_sourceSink

theorem ofLinks_eq_linkNat (links : List (Fin 16 × Fin 16)) (α β : Fin 16) :
    ofLinks links α β = linkNat links α β := ofLinks_eq links α β

theorem inside_add_cut (links : List (Fin 16 × Fin 16)) (S : Finset (Fin 16)) :
    ∑ α ∈ S, ∑ β ∈ S, linkNat links α β + cut (linkNat links) S = ∑ α ∈ S, outCount links α := by
  rw [cut, ← sum_add_distrib]
  exact sum_congr rfl fun α _ => sum_add_sum_compl S _

theorem sum_linkNat : ∀ links ∈ [flowLinks, sourceSinkLinks],
    ∑ α, ∑ β, linkNat links α β = 20 := by decide +kernel

theorem fourModules_counts : ∀ links ∈ [flowLinks, sourceSinkLinks], ∀ i,
    ∑ α with fourModules α = i, ∑ β with fourModules β = i, linkNat links α β = 4 ∧
    ∑ β with fourModules β = i, ∑ α, linkNat links α β = 5 ∧
    ∑ α with fourModules α = i, ∑ β, linkNat links α β = 5 := by decide +kernel

/-- The modularity in terms of the numbers of links. -/
theorem modularity_ofLinks {ι : Type*} [Fintype ι] [DecidableEq ι] {links : List (Fin 16 × Fin 16)}
    (h : links ∈ [flowLinks, sourceSinkLinks]) (c : Fin 16 → ι) :
    modularity (ofLinks links) c =
      ∑ i, (((∑ α with c α = i, ∑ β with c β = i, linkNat links α β : ℕ) : ℝ) / 20 -
        ((∑ β with c β = i, ∑ α, linkNat links α β : ℕ) : ℝ) *
          (∑ α with c α = i, ∑ β, linkNat links α β : ℕ) / 20 ^ 2) := by
  have h20 : ∑ α, ∑ β, ofLinks links α β = 20 := by
    simp only [ofLinks_eq_linkNat]
    exact_mod_cast sum_linkNat links h
  simp only [modularity, h20]
  simp only [ofLinks_eq_linkNat, ← Nat.cast_sum]

/-- The modularity in **Figure 3** (`fig3:modularity`): `0.55` for the four modules and `0` for one
module, in both networks, and no partition has a larger modularity than the four modules. -/
theorem figure3_modularity {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ links ∈ [flowLinks, sourceSinkLinks],
      modularity (ofLinks links) fourModules = 0.55 ∧
      modularity (ofLinks links) (fun _ => ()) = 0 ∧
      ∀ c : Fin 16 → ι,
        modularity (ofLinks links) c ≤ modularity (ofLinks links) fourModules := by
  intro links h
  have four : modularity (ofLinks links) fourModules = 0.55 := by
    rw [modularity_ofLinks h]
    simp only [fourModules_counts links h]
    norm_num
  refine ⟨four, ?_, fun c => ?_⟩
  · rw [modularity_ofLinks h]
    have h20 := sum_linkNat links h
    have h20' : ∑ β, ∑ α, linkNat links α β = 20 := by rw [sum_comm]; exact h20
    simp only [filter_true, h20, h20', sum_const, card_univ, Fintype.card_unit, one_smul]
    norm_num
  · rw [four, modularity_ofLinks h]
    have term (i : ι) :
        ((∑ α with c α = i, ∑ β with c β = i, linkNat links α β : ℕ) : ℝ) / 20 -
          ((∑ β with c β = i, ∑ α, linkNat links α β : ℕ) : ℝ) *
            (∑ α with c α = i, ∑ β, linkNat links α β : ℕ) / 20 ^ 2 ≤
        55 / 1600 * #{α | c α = i} := by
      have h₁ := (Nat.cast_le (α := ℝ)).2 (modularity_bound h {α | c α = i})
      have h₂ := congrArg (Nat.cast : ℕ → ℝ) (inside_add_cut links {α | c α = i})
      simp only [outCount, inCount, linkNat] at h₁ h₂ ⊢
      push_cast at h₁ h₂ ⊢
      linarith
    refine (sum_le_sum fun i _ => term i).trans (le_of_eq ?_)
    rw [← mul_sum, ← Nat.cast_sum, ← card_eq_sum_card_fiberwise (fun _ _ => mem_univ _), card_univ,
      Fintype.card_fin]
    norm_num

/-- The two networks of **Figure 3** (`fig3:networks`) have `20` links, two of which point the other way
in each of the four modules, and no other difference. The modules have equal numbers of links inside,
and equal total in- and out-weights. In the network of (c) and (d) no movement along the links is
longer than one step. -/
theorem figure3_networks :
    flowLinks.Nodup ∧ flowLinks.length = 20 ∧ sourceSinkLinks.Nodup ∧ sourceSinkLinks.length = 20 ∧
    (∀ i, #{e ∈ flowLinks.toFinset \ sourceSinkLinks.toFinset |
        fourModules e.1 = i ∧ fourModules e.2 = i ∧ e.swap ∈ sourceSinkLinks} = 2) ∧
    #(flowLinks.toFinset \ sourceSinkLinks.toFinset) = 8 ∧
    (∀ links ∈ [flowLinks, sourceSinkLinks], ∀ i,
      ∑ α with fourModules α = i, ∑ β with fourModules β = i, ofLinks links α β = 4 ∧
      ∑ α with fourModules α = i, ∑ β, ofLinks links α β = 5 ∧
      ∑ β with fourModules β = i, ∑ α, ofLinks links α β = 5) ∧
    IsSourceSink (ofLinks sourceSinkLinks) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, fun links h i => ?_, fun α β γ h => ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := fourModules_counts links h i
    simp only [ofLinks_eq_linkNat]
    exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₃, by exact_mod_cast h₂⟩
  · have key : ∀ α β γ : Fin 16, (α, β) ∈ sourceSinkLinks → (β, γ) ∉ sourceSinkLinks := by
      decide +kernel
    rw [ofLinks] at h ⊢
    exact ite_eq_right (key α β γ (by by_contra h'; exact h (ite_eq_right h')))

end Rosvall2009
