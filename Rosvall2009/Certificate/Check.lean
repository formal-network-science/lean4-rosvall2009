module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.Nat.Notation

/-! # A certificate for lower bounds over all sets of nodes

The claims of Figs. 2 and 3 that a partition is optimal are about all partitions of a network. They
follow from a bound for each set of nodes, summed over the modules of a partition
(`Rosvall2009.Certificate.Partition`). This file has the program that checks the bound for all sets,
by a search that decides the nodes one after the other and cuts a branch when one inequality gives
the bound for all the sets of the branch. Lean's kernel runs it. Its soundness is in
`Rosvall2009.Certificate.Sound`.

The rates are natural numbers, and logarithms are in units of `1 / 1024` bit. -/

@[expose] public section

namespace Rosvall2009.Certificate

/-- The tree of the search. -/
inductive Cert
  /-- The next node is decided: the branch of the sets that contain it, then the others. -/
  | n (i o : Cert)
  /-- The bound holds in this branch, by the tangent of `x log x` at `T`, whose slope is at least
  `t`. The numbers `g` and `g'` bound the logarithms of the least and of the greatest exit rate. -/
  | l (T t g g' : ℕ)
  /-- All nodes are decided, and the set is one of the exceptions. -/
  | e

/-- The data of a node, in the order of the search. -/
structure Node where
  /-- The name of the node. -/
  id : ℕ
  /-- Its visit rate. -/
  d : ℕ
  /-- Its share of the bound. -/
  y : ℕ
  /-- The rates of the steps from it to the later nodes. -/
  row : List ℕ
  /-- The rates of the steps from the later nodes to it. -/
  col : List ℕ
  /-- A bound of the exit rate of a set of later nodes, within the later nodes. -/
  R : ℕ
  deriving DecidableEq

/-- The least exit rate. In all these functions `a` lists the rates of the steps from the chosen
nodes to each undecided one, `b` those from each undecided node to the excluded ones, and `k` is the
rate of the steps from the chosen nodes to the excluded ones. -/
def lo : List ℕ → List ℕ → ℕ → ℕ
  | a :: as, b :: bs, k => lo as bs (k + min a b)
  | _, _, k => k

/-- The greatest exit rate, but for the steps between undecided nodes. -/
def hi : List ℕ → List ℕ → ℕ → ℕ
  | a :: as, b :: bs, k => hi as bs (k + max a b)
  | _, _, k => k

/-- A bound of the exit rate of a set of undecided nodes, within the undecided nodes. -/
def rest : List Node → ℕ
  | u :: _ => hi u.row u.col u.R
  | [] => 0

/-- The sum of `s` and of what the shares of the undecided nodes exceed `t` times their rates by. -/
def excess (t : ℕ) : List Node → ℕ → ℕ
  | u :: us, s => excess t us (s + (u.y - t * u.d))
  | [], s => s

/-- `a ^ m ≤ b ^ n`. With `b = 2` and `m = 1024` this is `1024 log₂ a ≤ n`. -/
def powLe (a m b n : ℕ) : Bool := Nat.ble (a ^ m) (b ^ n)

theorem le_of_powLe {a m b n : ℕ} (h : powLe a m b n = true) : a ^ m ≤ b ^ n :=
  Nat.le_of_ble_eq_true h

/-- The bound at the exit rate `k`, whose logarithm is at most `g`, with the slope `C` for the index
codebook and the slope `t` for the module codebook. -/
def ok (C t m r k g : ℕ) : Bool :=
  powLe k 1024 2 g && Nat.ble (2 * k * g + m) ((C + t) * k + r)

/-- The bound for all sets of a branch, by the tangent at `T`. It is checked at the least and at the
greatest exit rate, and is concave between them. -/
def leaf (C T t g g' : ℕ) (us : List Node) (a b : List ℕ) (k P y : ℕ) : Bool :=
  Nat.blt 0 T && powLe 2 (t - 1477) T 1024 &&
    ok C t (excess t us (y + 1478 * T)) (t * P) (lo a b k) g &&
    ok C t (excess t us (y + 1478 * T)) (t * P) (hi a b k + rest us) g'

/-- The search. The sets of `exc` are exceptions; `P` and `y` are the rate and the share of the
chosen nodes, and `m` lists their names. -/
def check (C : ℕ) (exc : List (List ℕ)) :
    Cert → List Node → List ℕ → List ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | .l T t g g', us, a, b, k, P, y, _ => leaf C T t g g' us a b k P y
  | .n i o, u :: us, a :: as, b :: bs, k, P, y, m =>
    check C exc i us (as.zipWith (· + ·) u.row) bs (k + b) (P + u.d) (y + u.y) (u.id :: m) &&
      check C exc o us as (bs.zipWith (· + ·) u.col) (k + a) P y m
  | .e, [], _, _, _, _, _, m => exc.contains m
  | _, _, _, _, _, _, _, _ => false

variable {V : Type*}

/-- The data of the nodes of a list, for the rates `f` of the steps, the visit rates `d` and the
shares `y`. -/
def nodes (id : V → ℕ) (d y : V → ℕ) (f : V → V → ℕ) : List V → List Node
  | [] => []
  | v :: l => ⟨id v, d v, y v, l.map (f v), l.map (f · v), rest (nodes id d y f l)⟩ ::
      nodes id d y f l

end Rosvall2009.Certificate
