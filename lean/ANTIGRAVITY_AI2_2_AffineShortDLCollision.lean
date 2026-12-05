import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

set_option Elab.async false
set_option autoImplicit false

namespace AI22ProofAffine

private lemma int_dvd_mul_cancel_gcd (r h : ℕ) (hr : 0 < r) (hh : 0 < h) (z : ℤ) :
    ((r : ℤ) ∣ (h : ℤ) * z) ↔ (((r / Nat.gcd r h : ℕ) : ℤ) ∣ z) := by
  set g := Nat.gcd r h
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left h hr
  have hg_dvd_r : g ∣ r := Nat.gcd_dvd_left r h
  have hg_dvd_h : g ∣ h := Nat.gcd_dvd_right r h
  have hr_eq : r = g * (r / g) := (Nat.mul_div_cancel' hg_dvd_r).symm
  have hh_eq : h = g * (h / g) := (Nat.mul_div_cancel' hg_dvd_h).symm
  have hcop : Nat.Coprime (r / g) (h / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hgz_ne : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hg_pos)
  constructor
  · intro hdvd
    have h1 : (g : ℤ) * ((r / g : ℕ) : ℤ) ∣ (g : ℤ) * (((h / g : ℕ) : ℤ) * z) := by
      have hr' : (r : ℤ) = (g : ℤ) * ((r / g : ℕ) : ℤ) := by exact_mod_cast hr_eq
      have hh' : (h : ℤ) = (g : ℤ) * ((h / g : ℕ) : ℤ) := by exact_mod_cast hh_eq
      rw [← hr', ← mul_assoc, ← hh']
      exact hdvd
    have h2 : ((r / g : ℕ) : ℤ) ∣ ((h / g : ℕ) : ℤ) * z :=
      (mul_dvd_mul_iff_left hgz_ne).mp h1
    rcases Nat.isCoprime_iff_coprime.mpr hcop with ⟨u, v, huv⟩
    rcases h2 with ⟨w, hw⟩
    refine ⟨u * z + v * w, ?_⟩
    linear_combination z * huv.symm + v * hw
  · intro hdvd
    have h1 : (g : ℤ) * ((r / g : ℕ) : ℤ) ∣ (g : ℤ) * (((h / g : ℕ) : ℤ) * z) :=
      mul_dvd_mul_left (g : ℤ) (dvd_mul_of_dvd_right hdvd ((h / g : ℕ) : ℤ))
    have hr' : (r : ℤ) = (g : ℤ) * ((r / g : ℕ) : ℤ) := by exact_mod_cast hr_eq
    have hh' : (h : ℤ) = (g : ℤ) * ((h / g : ℕ) : ℤ) := by exact_mod_cast hh_eq
    rw [hr', hh', mul_assoc]
    exact h1

/--
Codex Section 5 Universal Non-Commutative Affine Short-DL Collision Theorem:
For ANY group Γ (no commutativity required!), any element g of finite order r > 0,
signed integers c, e, positive integer h, and d = c + h * e, defining
G = g ^ h, Y = g ^ d * g ^ (-c), and r' = r / Nat.gcd r h, we have for ALL
integer index pairs (a, b), (a', b'):
  G ^ a * Y ^ (-b) = G ^ a' * Y ^ (-b')  ↔  (r' : ℤ) ∣ (a - a') - e * (b - b').
-/
theorem affine_short_dl_collision
    {Γ : Type*} [Group Γ] (g : Γ) (r : ℕ) (hr : 0 < r)
    (hord : orderOf g = r)
    (c e : ℤ) (h : ℕ) (hh : 0 < h)
    (a b a' b' : ℤ) :
    let d : ℤ := c + (h : ℤ) * e
    let G : Γ := g ^ (h : ℤ)
    let Y : Γ := g ^ d * g ^ (-c)
    let r' : ℕ := r / Nat.gcd r h
    G ^ a * Y ^ (-b) = G ^ a' * Y ^ (-b') ↔
      ((r' : ℤ) ∣ (a - a') - e * (b - b')) := by
  intro d G Y r'
  have hY : Y = g ^ ((h : ℤ) * e) := by
    change g ^ (c + (h : ℤ) * e) * g ^ (-c) = g ^ ((h : ℤ) * e)
    rw [add_comm c ((h : ℤ) * e), zpow_add, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
  have h_eval : ∀ u v : ℤ, G ^ u * Y ^ (-v) = g ^ ((h : ℤ) * (u - e * v)) := by
    intro u v
    rw [hY]
    change (g ^ (h : ℤ)) ^ u * (g ^ ((h : ℤ) * e)) ^ (-v) = g ^ ((h : ℤ) * (u - e * v))
    rw [← zpow_mul, ← zpow_mul, ← zpow_add]
    congr 1
    ring
  rw [h_eval a b, h_eval a' b']
  have h_eq_iff :
      g ^ ((h : ℤ) * (a - e * b)) = g ^ ((h : ℤ) * (a' - e * b')) ↔
      g ^ ((h : ℤ) * ((a - a') - e * (b - b'))) = 1 := by
    rw [← mul_inv_eq_one, ← zpow_neg, ← zpow_add]
    have h_exp :
        (h : ℤ) * (a - e * b) + -((h : ℤ) * (a' - e * b')) =
        (h : ℤ) * ((a - a') - e * (b - b')) := by ring
    rw [h_exp]
  rw [h_eq_iff, ← orderOf_dvd_iff_zpow_eq_one, hord]
  exact int_dvd_mul_cancel_gcd r h hr hh ((a - a') - e * (b - b'))

/--
Explicit witness that replacing r' by r is false already at r = 6, h = 2, e = 0,
a = 3, a' = 0, b = 0, b' = 0: r' = 3 divides 3, whereas r = 6 does not.
-/
theorem affine_short_dl_r_mutant_fails :
    ((6 / Nat.gcd 6 2 : ℕ) : ℤ) ∣ ((3 : ℤ) - 0) - 0 * (0 - 0) ∧
    ¬ ((6 : ℤ) ∣ ((3 : ℤ) - 0) - 0 * (0 - 0)) := by
  decide

#print axioms affine_short_dl_collision
#print axioms affine_short_dl_r_mutant_fails

end AI22ProofAffine
