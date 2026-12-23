module

public import Mathlib.Data.List.Sort
public import Rosvall2009.External.Huffman1952.Optimality

/-! # Huffman 1952: the algorithm

The algorithm as a relation, since it leaves the choice between equal weights free: a step joins two
trees of least weight (`Step`), and `IsHuffmanCode p w` says that `w` is the code that a run of the
algorithm gives for the weights `p`. Every such code is prefix-free and has the least mean length of
all uniquely decodable codes (`huffman_optimal`), and there is one (`exists_isHuffmanCode`).

`mergeCost` computes the least mean length for weights that are natural numbers. -/

@[expose] public section

open Multiset

namespace External.Huffman1952

variable {σ : Type*}

/-- A binary code tree with the names at its leaves. -/
inductive CodeTree (σ : Type*)
  | leaf (s : σ)
  | node (l r : CodeTree σ)

namespace CodeTree

/-- The total weight of the names of a tree. -/
noncomputable def weight (p : σ → ℝ) : CodeTree σ → ℝ
  | leaf s => p s
  | node l r => weight p l + weight p r

/-- The names of a tree with their codewords: `0` for the left branch, `1` for the right one. -/
def words : CodeTree σ → List (σ × List Bool)
  | leaf s => [(s, [])]
  | node l r => (words l).map (fun a => (a.1, false :: a.2)) ++
      (words r).map fun a => (a.1, true :: a.2)

/-- The sum of the weights of the inner nodes. -/
noncomputable def inner (p : σ → ℝ) : CodeTree σ → ℝ
  | leaf _ => 0
  | node l r => inner p l + inner p r + (weight p l + weight p r)

theorem weight_eq (p : σ → ℝ) (t : CodeTree σ) : t.weight p = (t.words.map fun a => p a.1).sum := by
  induction t with
  | leaf s => simp [weight, words]
  | node l r hl hr => simp [weight, words, hl, hr, Function.comp_def]

theorem inner_eq (p : σ → ℝ) (t : CodeTree σ) :
    t.inner p = (t.words.map fun a => p a.1 * (a.2.length : ℝ)).sum := by
  induction t with
  | leaf s => simp [inner, words]
  | node l r hl hr =>
    simp only [inner, words, hl, hr, weight_eq, List.map_append, List.map_map, List.sum_append,
      Function.comp_def, List.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
      List.sum_map_add]
    ring

theorem weight_nonneg {p : σ → ℝ} (hp : ∀ s, 0 ≤ p s) (t : CodeTree σ) : 0 ≤ t.weight p := by
  induction t with
  | leaf s => exact hp s
  | node l r hl hr => exact add_nonneg hl hr

/-- No codeword of a tree is a prefix of another one. -/
theorem eq_of_prefix (t : CodeTree σ) {a b : σ × List Bool} (ha : a ∈ t.words) (hb : b ∈ t.words)
    (h : a.2 <+: b.2) : a = b := by
  induction t generalizing a b with
  | leaf s => simp only [words, List.mem_singleton] at ha hb; rw [ha, hb]
  | node l r hl hr =>
    simp only [words, List.mem_append, List.mem_map] at ha hb
    rcases ha with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> rcases hb with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
    · rw [hl ha hb (List.cons_prefix_cons.1 h).2]
    · simp at h
    · simp at h
    · rw [hr ha hb (List.cons_prefix_cons.1 h).2]

end CodeTree

open CodeTree

/-- A step of the algorithm: two trees of least weight are joined into one. -/
inductive Step (p : σ → ℝ) : Multiset (CodeTree σ) → Multiset (CodeTree σ) → Prop
  | join (t₁ t₂ : CodeTree σ) (R : Multiset (CodeTree σ)) (h₁₂ : t₁.weight p ≤ t₂.weight p)
      (least : ∀ t ∈ R, t₂.weight p ≤ t.weight p) : Step p (t₁ ::ₘ t₂ ::ₘ R) (node t₁ t₂ ::ₘ R)

/-- `w` is a **Huffman code** for the weights `p`: the algorithm, from the forest of the single
names, ends with one tree, and `w` gives the codewords of that tree. -/
def IsHuffmanCode [Fintype σ] (p : σ → ℝ) (w : σ → List Bool) : Prop :=
  ∃ t : CodeTree σ, Relation.ReflTransGen (Step p) (Finset.univ.val.map leaf) {t} ∧
    ∀ s, (s, w s) ∈ t.words

/-- The names of a forest. -/
private def names (F : Multiset (CodeTree σ)) : Multiset σ :=
  (F.map fun t => (↑(t.words.map Prod.fst) : Multiset σ)).sum

private theorem Step.names_eq {p : σ → ℝ} {F F' : Multiset (CodeTree σ)} (h : Step p F F') :
    names F' = names F := by
  obtain ⟨t₁, t₂, R, -, -⟩ := h
  simp only [names, words, map_cons, sum_cons, List.map_append, List.map_map, Function.comp_def,
    ← Multiset.coe_add, add_assoc]

/-- The merges of a run bound the mean length of every code of the names. -/
private theorem inner_sub_le {p : σ → ℝ} (hp : ∀ s, 0 ≤ p s) {F : Multiset (CodeTree σ)}
    {t : CodeTree σ} (h : Relation.ReflTransGen (Step p) F {t}) : ∀ M : Multiset (ℝ × ℕ),
      M.map Prod.fst = F.map (weight p) → kraft M ≤ 1 →
      t.inner p - (F.map (inner p)).sum ≤ cost M := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro M hM _
    rw [map_singleton, sum_singleton, sub_self]
    exact cost_nonneg fun x hx => by
      rw [hM, map_singleton, mem_singleton] at hx
      exact hx ▸ t.weight_nonneg hp
  | head h _ ih =>
    obtain ⟨t₁, t₂, R, h₁₂, least⟩ := h
    intro M hM hk
    obtain ⟨M', hM', hk', hc⟩ := exists_shorter (R := R.map (weight p)) (t₁.weight_nonneg hp) h₁₂
      (by simpa using least) (by simpa using hM) hk
    have := ih M' (by simpa [weight] using hM') hk'
    simp only [map_cons, sum_cons, inner] at this ⊢
    linarith

variable [Fintype σ]

/-- **Huffman's theorem** (`sec2:huffman`): the codes of the algorithm are prefix-free, and no
uniquely decodable code of the names has a smaller mean length. -/
theorem huffman_optimal {p : σ → ℝ} (hp : ∀ s, 0 ≤ p s) {w : σ → List Bool}
    (hw : IsHuffmanCode p w) : (∀ a b, w a <+: w b → a = b) ∧
      ∀ w' : σ → List Bool, Function.Injective (fun l : List σ => l.flatMap w') →
        ∑ s, p s * (w s).length ≤ ∑ s, p s * (w' s).length := by
  classical
  obtain ⟨t, ht, hmem⟩ := hw
  refine ⟨fun a b h => congrArg Prod.fst (t.eq_of_prefix (hmem a) (hmem b) h), fun w' hw' => ?_⟩
  -- the tree has each name once
  have hnames : (↑(t.words.map Prod.fst) : Multiset σ) = Finset.univ.val := by
    have : ∀ {F F' : Multiset (CodeTree σ)}, Relation.ReflTransGen (Step p) F F' →
        names F' = names F := by
      intro F F' h
      induction h with
      | refl => rfl
      | tail _ h ih => rw [h.names_eq, ih]
    have h := this ht
    simp only [names, map_singleton, sum_singleton, Multiset.map_map, Function.comp_def, words,
      List.map_cons, List.map_nil] at h
    rw [h]
    exact Multiset.sum_map_singleton _
  have hwords : (↑t.words : Multiset (σ × List Bool)) = Finset.univ.val.map fun s => (s, w s) := by
    have nd : (t.words.map Prod.fst).Nodup := by
      rw [← Multiset.coe_nodup, hnames]; exact Finset.univ.nodup
    refine (Multiset.Nodup.ext (Multiset.coe_nodup.2 (List.Nodup.of_map _ nd))
      (Finset.univ.nodup.map fun a b h => congrArg Prod.fst h)).2 fun x => ?_
    simp only [Multiset.mem_coe, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
    refine ⟨fun hx => ⟨x.1, ?_⟩, ?_⟩
    · exact List.inj_on_of_nodup_map nd (hmem x.1) hx rfl
    · rintro ⟨s, rfl⟩
      exact hmem s
  have h1 : t.inner p = ∑ s, p s * (w s).length := by
    rw [inner_eq, ← Multiset.sum_coe, ← Multiset.map_coe, hwords, Multiset.map_map]
    rfl
  have h2 := inner_sub_le hp ht (Finset.univ.val.map fun s => (p s, (w' s).length))
    (by simp [Multiset.map_map, Function.comp_def, weight])
    (by
      have := InformationTheory.sum_one_half_pow_length_le_one hw'
      simpa [kraft, Multiset.map_map, Function.comp_def] using this)
  simp only [Multiset.map_map, Function.comp_def, inner, cost, Multiset.map_const',
    Multiset.sum_replicate, smul_zero, sub_zero] at h2
  rw [← h1]
  exact h2

/-- The algorithm gives a code for every nonempty set of names. -/
theorem exists_isHuffmanCode [Nonempty σ] (p : σ → ℝ) : ∃ w, IsHuffmanCode p w := by
  classical
  have run : ∀ (n : ℕ) (F : Multiset (CodeTree σ)), F.card = n + 1 →
      ∃ t, Relation.ReflTransGen (Step p) F {t} := by
    intro n
    induction n with
    | zero =>
      intro F hF
      obtain ⟨t, rfl⟩ := Multiset.card_eq_one.1 hF
      exact ⟨t, .refl⟩
    | succ n ih =>
      intro F hF
      obtain ⟨t₁, h₁, hmin₁⟩ := Multiset.exists_min_image (weight p) (s := F)
        (by rintro rfl; simp at hF)
      obtain ⟨F₁, rfl⟩ := Multiset.exists_cons_of_mem h₁
      rw [Multiset.card_cons, Nat.add_right_cancel_iff] at hF
      obtain ⟨t₂, h₂, hmin₂⟩ := Multiset.exists_min_image (weight p) (s := F₁)
        (by rintro rfl; simp at hF)
      obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem h₂
      obtain ⟨t, ht⟩ := ih (node t₁ t₂ ::ₘ R) (by simpa using hF)
      exact ⟨t, .head (.join t₁ t₂ R (hmin₁ _ (Multiset.mem_cons_of_mem h₂))
        fun t ht => hmin₂ t (Multiset.mem_cons_of_mem ht)) ht⟩
  obtain ⟨t, ht⟩ := run (Fintype.card σ - 1) (Finset.univ.val.map leaf) (by
    have := Fintype.card_pos (α := σ)
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ]; omega)
  have hnames : ∀ {F F' : Multiset (CodeTree σ)}, Relation.ReflTransGen (Step p) F F' →
      names F' = names F := by
    intro F F' h
    induction h with
    | refl => rfl
    | tail _ h ih => rw [h.names_eq, ih]
  have mem (s : σ) : ∃ u, (s, u) ∈ t.words := by
    have h := hnames ht
    simp only [names, map_singleton, sum_singleton, Multiset.map_map, Function.comp_def, words,
      List.map_cons, List.map_nil] at h
    have : s ∈ (↑(t.words.map Prod.fst) : Multiset σ) := by
      rw [h, show (fun x : σ => (↑[x] : Multiset σ)) = fun x => {x} from rfl,
        Multiset.sum_map_singleton]
      exact Finset.mem_univ s
    simpa using this
  choose w hw using mem
  exact ⟨w, t, ht, hw⟩

omit [Fintype σ]

/-- Insertion of a weight in an increasing list. -/
def insertWeight (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: insertWeight a l

theorem insertWeight_eq (a : ℕ) (l : List ℕ) :
    insertWeight a l = l.orderedInsert (· ≤ ·) a := by
  induction l with
  | nil => simp [insertWeight]
  | cons b l ih => rw [insertWeight, List.orderedInsert_cons, ih]

/-- The sum of the weights of the merges of Huffman's algorithm, for an increasing list of weights;
`n` bounds the number of merges. -/
def mergeCost : ℕ → List ℕ → ℕ
  | n + 1, a :: b :: l => a + b + mergeCost n (insertWeight (a + b) l)
  | _, _ => 0

/-- The merges of the algorithm bound the mean length from below (`sec2:huffman`), for all lengths
that satisfy Kraft's inequality. -/
theorem mergeCost_le_cost : ∀ (n : ℕ) (l : List ℕ), l.Pairwise (· ≤ ·) → ∀ M : Multiset (ℝ × ℕ),
    M.map Prod.fst = (↑(l.map (Nat.cast : ℕ → ℝ)) : Multiset ℝ) → kraft M ≤ 1 →
      (mergeCost n l : ℝ) ≤ cost M := by
  have nonneg (l : List ℕ) (M : Multiset (ℝ × ℕ))
      (hM : M.map Prod.fst = (↑(l.map (Nat.cast : ℕ → ℝ)) : Multiset ℝ)) : 0 ≤ cost M :=
    cost_nonneg fun x hx => by
      rw [hM, Multiset.mem_coe, List.mem_map] at hx
      obtain ⟨m, -, rfl⟩ := hx
      exact Nat.cast_nonneg _
  intro n
  induction n with
  | zero => intro l _ M hM _; simpa [mergeCost] using nonneg l M hM
  | succ n ih =>
    rintro (_ | ⟨a, _ | ⟨b, l⟩⟩) hl M hM hk
    · simpa [mergeCost] using nonneg _ M hM
    · simpa [mergeCost] using nonneg _ M hM
    · rw [List.pairwise_cons, List.pairwise_cons] at hl
      obtain ⟨M', hM', hk', hc⟩ := exists_shorter (p₁ := a) (p₂ := b)
        (R := (↑(l.map (Nat.cast : ℕ → ℝ)) : Multiset ℝ))
        (Nat.cast_nonneg a) (by exact_mod_cast hl.1 b (by simp))
        (by simpa using fun x hx => hl.2.1 x hx) (by simpa using hM) hk
      have := ih (l.orderedInsert (· ≤ ·) (a + b)) (hl.2.2.orderedInsert (a + b) l) M' (by
        rw [hM', Multiset.cons_coe, Multiset.coe_eq_coe, ← Nat.cast_add, ← List.map_cons]
        exact ((List.perm_orderedInsert _ _ _).map _).symm) hk'
      rw [mergeCost, insertWeight_eq]
      push_cast
      linarith

end External.Huffman1952
