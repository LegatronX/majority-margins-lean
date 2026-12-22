module

@[expose] public section

/-!
# Majority margins with a fixed number of voters

Author: Christian Rolando (Independent researcher, ORCID: 0009-0008-6423-5366)
Paper: https://doi.org/10.5281/zenodo.25509048 (version 1.0.0)

Each voter ranks a finite set of options strictly. The *margin* of `x` over `y` is the number of
voters who rank `x` before `y` minus the number who rank `y` before `x`. A profile *induces* the
tournament in which `x` beats `y` when this margin is positive.

* `exists_forced`: for every odd `d ≥ 1` and every `K`, some finite tournament induced by `d` voters
  forces a margin of at least `d` in every profile of `K` voters inducing it. (If `K < d` this says
  that no `K` voters induce it. The paper takes `d ≥ 3` and `K` odd.)
* `inclusion_iff`: for odd `m ≤ M`, odd `t ≤ m` and any `s`, every tournament induced by `m` voters with
  margins at most `t` is induced by `M` voters with margins at most `s`, if and only if `t ≤ s`.
* `conjecture81_true`: Conjecture 8.1 of Chindelevitch and Harutyunyan, arXiv:2607.26690v2.
* `conjecture3_false`: Conjecture 3 of Chindelevitch and Harutyunyan, arXiv:2609.13924v2, fails
  for every odd `k ≥ 3`. By `no_fixed_number_suffices`, replacing `k + 2` by any other fixed
  number of voters does not help.
* `open_problem2`: a positive answer to Open problem 2 of arXiv:2609.13924v2.

The proof adapts Lemma 8 of Brandt and Frank, arXiv:2611.27965v1. That lemma already implies,
without stating it, the answer to Open problem 2 and the case `t = m - 2` of Conjecture 8.1.

This file contains only definitions and statements; the proofs are in `MajorityMargins.lean`.
-/

namespace SmallCommittees

/-- A ranking: a strict linear order. -/
structure Ranking (V : Type) where
  before : V → V → Bool
  irrefl : ∀ x, before x x = false
  trans : ∀ x y z, before x y = true → before y z = true → before x z = true
  total : ∀ x y, x ≠ y → before x y = true ∨ before y x = true

/-- Votes for `x` against `y`, minus votes for `y` against `x`. -/
def margin {V} (p : List (Ranking V)) (x y : V) : Int :=
  (p.map fun r => if r.before x y then (1 : Int) else -1).sum

/-- A finite set of options, given by a list containing all of them. -/
def FiniteOptions (V : Type) : Prop := ∃ l : List V, ∀ v, v ∈ l

/-- A tournament: every duel between two distinct options has exactly one winner. -/
def IsTournament {V : Type} (T : V → V → Bool) : Prop :=
  (∀ x, T x x = false) ∧ ∀ x y, x ≠ y → T y x = !T x y

/-- `T` is the majority tournament of the profile `p`. -/
def Induces {V : Type} (p : List (Ranking V)) (T : V → V → Bool) : Prop :=
  ∀ x y, x ≠ y → (T x y = true ↔ 0 < margin p x y)

/-- `T` is produced by some `k` voters. -/
def Inducible {V : Type} (k : Nat) (T : V → V → Bool) : Prop :=
  ∃ p : List (Ranking V), p.length = k ∧ Induces p T

/-- `T` is produced by some `k` voters, no duel being won by more than `t` votes. -/
def InducibleWithMargin {V : Type} (k t : Nat) (T : V → V → Bool) : Prop :=
  ∃ p : List (Ranking V), p.length = k ∧ Induces p T ∧ ∀ x y, x ≠ y → margin p x y ≤ (t : Int)

/-- Conjecture 3 of arXiv:2609.13924 for a given `k`. -/
def Conjecture3 (k : Nat) : Prop :=
  ∀ (V : Type), FiniteOptions V → ∀ T : V → V → Bool, IsTournament T →
    Inducible k T → InducibleWithMargin (k+2) 1 T

/-- Conjecture 8.1 of arXiv:2607.26690: the margin hierarchy is strict. The inclusion itself is
immediate from the definition; this is the existence of a tournament in the difference. -/
def Conjecture81 : Prop :=
  ∀ m t : Nat, m % 2 = 1 → t % 2 = 1 → t + 2 ≤ m →
    ∃ V : Type, FiniteOptions V ∧ ∃ T : V → V → Bool, IsTournament T ∧
      InducibleWithMargin m (t+2) T ∧ ¬ InducibleWithMargin m t T

/-- For `d = 2u+1` and any `K`: a finite tournament produced by `d` voters such that every
`K`-voter profile producing it has a duel of margin at least `d`. -/
theorem exists_forced (u K : Nat) : ∃ V : Type, FiniteOptions V ∧ ∃ T : V → V → Bool,
    IsTournament T ∧ (∃ p : List (Ranking V), p.length = 2*u+1 ∧ Induces p T) ∧
    ∀ p : List (Ranking V), p.length = K → Induces p T →
      ∃ x y, x ≠ y ∧ ((2*u+1 : Nat) : Int) ≤ margin p x y := by
  sorry

/-- More than the negation of Conjecture 3: for each odd `k ≥ 3` and each `K`, some finite tournament
produced by `k` voters is not produced by any `K` voters with all margins equal to one. The
tournament may depend on `k` and `K`. The content is for odd `K`; for even `K` all margins are even. -/
theorem no_fixed_number_suffices (k K : Nat) (hk : k % 2 = 1) (h3 : 3 ≤ k) :
    ∃ V : Type, FiniteOptions V ∧ ∃ T : V → V → Bool, IsTournament T ∧
      Inducible k T ∧ ¬ InducibleWithMargin K 1 T := by
  sorry

/-- Conjecture 3 fails for every odd `k ≥ 3`. -/
theorem conjecture3_false (k : Nat) (hk : k % 2 = 1) (h3 : 3 ≤ k) : ¬ Conjecture3 k := by
  sorry

/-- Conjecture 8.1 holds. -/
theorem conjecture81_true : Conjecture81 := by
  sorry

/-- Open problem 2 of arXiv:2609.13924: some tournament is produced by five voters, but only
with a unanimous duel. -/
theorem open_problem2 : ∃ V : Type, FiniteOptions V ∧ ∃ T : V → V → Bool, IsTournament T ∧
    Inducible 5 T ∧ ¬ InducibleWithMargin 5 3 T ∧
    ∀ p : List (Ranking V), p.length = 5 → Induces p T → ∃ x y, x ≠ y ∧ margin p x y = 5 := by
  sorry

/-- For odd `m ≤ M`, odd `t ≤ m` and any natural number `s`: the class "`m` voters, margins at most
`t`" is contained in the class "`M` voters, margins at most `s`" exactly when `t ≤ s`. -/
theorem inclusion_iff (m M t s : Nat) (hm : m % 2 = 1) (hM : M % 2 = 1) (ht : t % 2 = 1)
    (htm : t ≤ m) (hmM : m ≤ M) :
    (∀ V : Type, FiniteOptions V → ∀ T : V → V → Bool, IsTournament T →
      InducibleWithMargin m t T → InducibleWithMargin M s T) ↔ t ≤ s := by
  sorry

end SmallCommittees
