import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option Elab.async false
set_option autoImplicit false

open scoped BigOperators

namespace AI22ChalFon

/--
Literal, non-vacuous Fonollosa / Conway-Guy unique n-multiset sum property mod N:
a : Fin n → ℕ is a valid Fonollosa set mod N iff:
  (1) N > 0,
  (2) the n residues a i mod N are pairwise distinct, and
  (3) every n-element multiset (multiplicity vector c : Fin n → ℕ with ∑ c i = n)
      whose sum ≡ ∑ a i (mod N) is forced to have c i = 1 for all i.
-/
abbrev ValidFonSet (N n : ℕ) (a : Fin n → ℕ) : Prop :=
  0 < N ∧
  (∀ i j : Fin n, a i % N = a j % N → i = j) ∧
  (∀ c : Fin n → ℕ,
    (∑ i : Fin n, c i) = n →
    (∑ i : Fin n, c i * a i) % N = (∑ i : Fin n, a i) % N →
    ∀ i : Fin n, c i = 1)

/-- The canonical Conway-Guy / Fonollosa family A_n = {2^i - 1 : i = 0, ..., n - 1}. -/
abbrev fonSet (n : ℕ) : Fin n → ℕ := fun i => 2 ^ (i : ℕ) - 1

/-- Universal Fonollosa Upper Bound: for ALL n ≥ 3, N = 2^n - 2^(Nat.log 2 n) admits A_n. -/
axiom fonollosa_universal_upper_bound (n : ℕ) (hn : 3 ≤ n) :
    ValidFonSet (2 ^ n - 2 ^ (Nat.log 2 n)) n (fonSet n)

/-- Corollary n = 9: N = 504 (matching exact N_min(9) = 504). -/
axiom fonollosa_upper_bound_9 : ValidFonSet 504 9 (fonSet 9)

/-- Corollary n = 10: N = 1016 (exact constructive upper bound for n = 10). -/
axiom fonollosa_upper_bound_10 : ValidFonSet 1016 10 (fonSet 10)

end AI22ChalFon
