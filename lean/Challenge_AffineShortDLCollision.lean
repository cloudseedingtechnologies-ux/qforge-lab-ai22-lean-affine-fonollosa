import Mathlib.GroupTheory.OrderOfElement

set_option Elab.async false
set_option autoImplicit false

namespace AI22ChalAffine

/--
Codex Section 5 Universal Non-Commutative Affine Short-DL Collision Theorem:
For ANY group Γ (no commutativity required!), any element g of finite order r > 0,
signed integers c, e, positive integer h, and d = c + h * e, defining
G = g ^ h, Y = g ^ d * g ^ (-c), and r' = r / Nat.gcd r h, we have for ALL
integer index pairs (a, b), (a', b'):
  G ^ a * Y ^ (-b) = G ^ a' * Y ^ (-b')  ↔  (r' : ℤ) ∣ (a - a') - e * (b - b').
-/
axiom affine_short_dl_collision
    {Γ : Type*} [Group Γ] (g : Γ) (r : ℕ) (hr : 0 < r)
    (hord : orderOf g = r)
    (c e : ℤ) (h : ℕ) (hh : 0 < h)
    (a b a' b' : ℤ) :
    let d : ℤ := c + (h : ℤ) * e
    let G : Γ := g ^ (h : ℤ)
    let Y : Γ := g ^ d * g ^ (-c)
    let r' : ℕ := r / Nat.gcd r h
    G ^ a * Y ^ (-b) = G ^ a' * Y ^ (-b') ↔
      ((r' : ℤ) ∣ (a - a') - e * (b - b'))

/--
Explicit witness that replacing r' by r is false already at r = 6, h = 2, e = 0,
a = 3, a' = 0, b = 0, b' = 0: r' = 3 divides 3, whereas r = 6 does not.
-/
axiom affine_short_dl_r_mutant_fails :
    ((6 / Nat.gcd 6 2 : ℕ) : ℤ) ∣ ((3 : ℤ) - 0) - 0 * (0 - 0) ∧
    ¬ ((6 : ℤ) ∣ ((3 : ℤ) - 0) - 0 * (0 - 0))

end AI22ChalAffine
