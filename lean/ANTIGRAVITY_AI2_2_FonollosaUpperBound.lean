import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

set_option Elab.async false
set_option autoImplicit false

open scoped BigOperators

namespace AI22ProofFon

abbrev ValidFonSet (N n : ℕ) (a : Fin n → ℕ) : Prop :=
  0 < N ∧
  (∀ i j : Fin n, a i % N = a j % N → i = j) ∧
  (∀ c : Fin n → ℕ,
    (∑ i : Fin n, c i) = n →
    (∑ i : Fin n, c i * a i) % N = (∑ i : Fin n, a i) % N →
    ∀ i : Fin n, c i = 1)

abbrev fonSet (n : ℕ) : Fin n → ℕ := fun i => 2 ^ (i : ℕ) - 1

private def popcount : ℕ → ℕ
  | 0 => 0
  | m + 1 => (m + 1) % 2 + popcount ((m + 1) / 2)

private lemma popcount_zero : popcount 0 = 0 := by simp [popcount]

private lemma popcount_eq (m : ℕ) : popcount m = m % 2 + popcount (m / 2) := by
  cases m with
  | zero => simp [popcount]
  | succ k => rw [popcount]

private lemma popcount_le_self (m : ℕ) : popcount m ≤ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [popcount]
    | succ k =>
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by omega)
      have hih := ih ((k + 1) / 2) hlt
      rw [popcount_eq]
      omega

private lemma popcount_mul_two (q : ℕ) : popcount (q * 2) = popcount q := by
  rw [popcount_eq]
  have hmod : (q * 2) % 2 = 0 := by omega
  have hdiv : (q * 2) / 2 = q := by omega
  rw [hmod, hdiv, Nat.zero_add]

private lemma popcount_mul_two_pow (q k : ℕ) : popcount (q * 2 ^ k) = popcount q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, popcount_mul_two, ih]

private lemma popcount_complement :
    ∀ (d x : ℕ), x < 2 ^ d → popcount ((2 ^ d - 1) - x) + popcount x = d
  | 0, x, hx => by
    have : x = 0 := by omega
    subst this
    simp [popcount]
  | d + 1, x, hx => by
    have hx2 : x / 2 < 2 ^ d := by
      have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
      omega
    have hpow : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
    have hpow1 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
    set y := (2 ^ (d + 1) - 1) - x
    have hy_div : y / 2 = (2 ^ d - 1) - x / 2 := by omega
    have hy_mod : y % 2 + x % 2 = 1 := by omega
    rw [popcount_eq y, popcount_eq x, hy_div]
    have ih := popcount_complement d (x / 2) hx2
    omega

private lemma popcount_all_ones (d : ℕ) : popcount (2 ^ d - 1) = d := by
  have h := popcount_complement d 0 (Nat.pos_of_ne_zero (by positivity))
  simpa [popcount_zero] using h

private lemma sum_pow2_fin (n : ℕ) :
    (∑ i : Fin n, 2 ^ (i : ℕ)) = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
    omega

private lemma mod_mul_two_div_two (M K : ℕ) : (M % (2 * K)) / 2 = (M / 2) % K := by
  have h := Nat.div_add_mod M (2 * K)
  have h1 := Nat.div_add_mod (M / 2) K
  have hdiv : M / (2 * K) = (M / 2) / K := by rw [Nat.div_div_eq_div_mul]
  by_cases hK : K = 0
  · subst hK; simp
  · have hKpos : 0 < K := Nat.pos_of_ne_zero hK
    have hlt1 : M % (2 * K) < 2 * K := Nat.mod_lt M (by omega)
    have hlt2 : (M / 2) % K < K := Nat.mod_lt (M / 2) hKpos
    have h2 : M = 2 * (M / 2) + M % 2 := (Nat.div_add_mod M 2).symm
    have h3 : 2 * K * (M / (2 * K)) + M % (2 * K) = 2 * (K * ((M / 2) / K) + (M / 2) % K) + M % 2 := by
      rw [h, h1, ← h2]
    rw [hdiv] at h3
    have h4 : M % (2 * K) = 2 * ((M / 2) % K) + M % 2 := by nlinarith
    omega

private lemma bounded_pow2_sum_lb :
    ∀ (d : ℕ) (c : Fin (d + 1) → ℕ),
      let M := ∑ i : Fin (d + 1), c i * 2 ^ (i : ℕ)
      M / 2 ^ d + popcount (M % 2 ^ d) ≤ ∑ i : Fin (d + 1), c i
  | 0, c => by
    dsimp only
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Fin.val_zero, pow_zero, mul_one, Nat.add_zero, Nat.div_one, Nat.mod_one, popcount_zero, le_refl]
  | d + 1, c => by
    dsimp only
    let M := ∑ i : Fin (d + 2), c i * 2 ^ (i : ℕ)
    let c' : Fin (d + 1) → ℕ := fun j =>
      if (j : ℕ) = 0 then c (Fin.succ 0) + c 0 / 2 else c j.succ
    have hM_split : M = c 0 + 2 * (∑ j : Fin (d + 1), c j.succ * 2 ^ (j : ℕ)) := by
      dsimp only [M]
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    let M' := ∑ j : Fin (d + 1), c' j * 2 ^ (j : ℕ)
    have hM'_eq : M' = M / 2 := by
      dsimp only [M']
      rw [Fin.sum_univ_succ]
      have h0 : c' 0 = c (Fin.succ 0) + c 0 / 2 := by simp [c']
      have hrest :
          (∑ j : Fin d, c' j.succ * 2 ^ (j.succ : ℕ)) =
          ∑ j : Fin d, c j.succ.succ * 2 ^ (j.succ : ℕ) := by
        apply Finset.sum_congr rfl
        intro j _
        simp [c']
      rw [h0, hrest]
      have htail :
          (∑ j : Fin (d + 1), c j.succ * 2 ^ (j : ℕ)) =
          c (Fin.succ 0) + ∑ j : Fin d, c j.succ.succ * 2 ^ (j.succ : ℕ) := by
        rw [Fin.sum_univ_succ]
        simp
      simp only [Fin.val_zero, pow_zero, mul_one]
      omega
    have hsum_c' :
        (∑ j : Fin (d + 1), c' j) = c 0 / 2 + ∑ j : Fin (d + 1), c j.succ := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      have h0 : c' 0 = c (Fin.succ 0) + c 0 / 2 := by simp [c']
      have hrest : (∑ j : Fin d, c' j.succ) = ∑ j : Fin d, c j.succ.succ := by
        apply Finset.sum_congr rfl
        intro j _
        simp [c']
      rw [h0, hrest]
      omega
    have hih := bounded_pow2_sum_lb d c'
    dsimp only at hih
    change M' / 2 ^ d + popcount (M' % 2 ^ d) ≤ ∑ j : Fin (d + 1), c' j at hih
    rw [hM'_eq, hsum_c'] at hih
    have hdiv_pow : (M / 2) / 2 ^ d = M / 2 ^ (d + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    have hmod_half : (M % 2 ^ (d + 1)) / 2 = (M / 2) % 2 ^ d := by
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
      rw [hpow]
      exact mod_mul_two_div_two M (2 ^ d)
    have hmod2 : (M % 2 ^ (d + 1)) % 2 = M % 2 := by
      have hdvd : 2 ∣ 2 ^ (d + 1) := dvd_pow_self 2 (Nat.succ_ne_zero d)
      exact Nat.mod_mod_of_dvd M hdvd
    have hpop : popcount (M % 2 ^ (d + 1)) = M % 2 + popcount ((M / 2) % 2 ^ d) := by
      rw [popcount_eq (M % 2 ^ (d + 1)), hmod2, hmod_half]
    have hM_mod2 : M % 2 = c 0 % 2 := by omega
    have hsum_c : (∑ i : Fin (d + 2), c i) = c 0 + ∑ j : Fin (d + 1), c j.succ := by
      rw [Fin.sum_univ_succ]
    rw [hdiv_pow] at hih
    change M / 2 ^ (d + 1) + popcount (M % 2 ^ (d + 1)) ≤ ∑ i : Fin (d + 2), c i
    rw [hpop, hsum_c]
    omega

private lemma bounded_pow2_sum_all_ones :
    ∀ (d : ℕ) (c : Fin (d + 1) → ℕ),
      (∑ i : Fin (d + 1), c i * 2 ^ (i : ℕ)) = 2 ^ (d + 1) - 1 →
      (∑ i : Fin (d + 1), c i) = d + 1 →
      ∀ i : Fin (d + 1), c i = 1
  | 0, c, hM, hS, i => by
    fin_cases i
    simp at hS
    exact hS
  | d + 1, c, hM, hS, i => by
    let M := ∑ j : Fin (d + 2), c j * 2 ^ (j : ℕ)
    have hM_eq_val : M = 2 ^ (d + 2) - 1 := hM
    have hM_split : M = c 0 + 2 * (∑ j : Fin (d + 1), c j.succ * 2 ^ (j : ℕ)) := by
      dsimp only [M]
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    let c' : Fin (d + 1) → ℕ := fun j =>
      if (j : ℕ) = 0 then c (Fin.succ 0) + c 0 / 2 else c j.succ
    let M' := ∑ j : Fin (d + 1), c' j * 2 ^ (j : ℕ)
    have hM'_eq : M' = M / 2 := by
      dsimp only [M']
      rw [Fin.sum_univ_succ]
      have h0 : c' 0 = c (Fin.succ 0) + c 0 / 2 := by simp [c']
      have hrest :
          (∑ j : Fin d, c' j.succ * 2 ^ (j.succ : ℕ)) =
          ∑ j : Fin d, c j.succ.succ * 2 ^ (j.succ : ℕ) := by
        apply Finset.sum_congr rfl
        intro j _
        simp [c']
      rw [h0, hrest]
      have htail :
          (∑ j : Fin (d + 1), c j.succ * 2 ^ (j : ℕ)) =
          c (Fin.succ 0) + ∑ j : Fin d, c j.succ.succ * 2 ^ (j.succ : ℕ) := by
        rw [Fin.sum_univ_succ]
        simp
      simp only [Fin.val_zero, pow_zero, mul_one]
      omega
    have hsum_c' :
        (∑ j : Fin (d + 1), c' j) = c 0 / 2 + ∑ j : Fin (d + 1), c j.succ := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      have h0 : c' 0 = c (Fin.succ 0) + c 0 / 2 := by simp [c']
      have hrest : (∑ j : Fin d, c' j.succ) = ∑ j : Fin d, c j.succ.succ := by
        apply Finset.sum_congr rfl
        intro j _
        simp [c']
      rw [h0, hrest]
      omega
    have hpow_d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
    have hpow_d1 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
    have hpow_d2 : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by rw [pow_succ, mul_comm]
    have hM'_val : M' = 2 ^ (d + 1) - 1 := by
      rw [hM'_eq, hM_eq_val]
      omega
    have hlb := bounded_pow2_sum_lb d c'
    dsimp only at hlb
    change M' / 2 ^ d + popcount (M' % 2 ^ d) ≤ ∑ j : Fin (d + 1), c' j at hlb
    rw [hM'_val] at hlb
    have hdecomp1 : 2 ^ (d + 1) - 1 = (2 ^ d - 1) + 2 ^ d * 1 := by omega
    have hdiv1 : (2 ^ (d + 1) - 1) / 2 ^ d = 1 := by
      rw [hdecomp1, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hmod1 : (2 ^ (d + 1) - 1) % 2 ^ d = 2 ^ d - 1 := by
      rw [hdecomp1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hdiv1, hmod1, popcount_all_ones d] at hlb
    have hsum_c : (∑ j : Fin (d + 2), c j) = c 0 + ∑ j : Fin (d + 1), c j.succ := by
      rw [Fin.sum_univ_succ]
    rw [hsum_c] at hS
    rw [hsum_c'] at hlb
    have hM_mod2 : c 0 % 2 = 1 := by omega
    have hc0_eq1 : c 0 = 1 := by omega
    have hsum_c'_val : (∑ j : Fin (d + 1), c' j) = d + 1 := by omega
    have hc'_eq : ∀ j : Fin (d + 1), c' j = c j.succ := by
      intro j
      dsimp only [c']
      split_ifs with hj
      · have hj0 : j = 0 := Fin.ext hj
        subst hj0
        have : c 0 / 2 = 0 := by omega
        rw [this, Nat.add_zero]
      · rfl
    have hih := bounded_pow2_sum_all_ones d c' hM'_val hsum_c'_val
    refine Fin.cases ?_ ?_ i
    · exact hc0_eq1
    · intro j
      rw [← hc'_eq j]
      exact hih j

private lemma two_mul_sq_le_three_mul_pow (n : ℕ) (hn : 6 ≤ n) :
    2 * n * n ≤ 3 * 2 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    have h1 : m = (m - 1) + 1 := by omega
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [h1, pow_succ, mul_comm]
    rw [hsub, hpow]
    nlinarith

private lemma four_le_pow_sub_two (n : ℕ) (hn : 4 ≤ n) :
    n ≤ 2 ^ (n - 2) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hsub : m + 1 - 2 = (m - 2) + 1 := by omega
    rw [hsub, pow_succ]
    omega

/-- Universal Fonollosa Upper Bound: for ALL n ≥ 3, N = 2^n - 2^(Nat.log 2 n) admits A_n = {2^i - 1}. -/
theorem fonollosa_universal_upper_bound (n : ℕ) (hn : 3 ≤ n) :
    ValidFonSet (2 ^ n - 2 ^ (Nat.log 2 n)) n (fonSet n) := by
  set k := Nat.log 2 n
  set N := 2 ^ n - 2 ^ k
  have h2k_le_n : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h2k_pos : 0 < 2 ^ k := by positivity
  have hpow_half : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, mul_comm]
  have hn_le_half : n ≤ 2 ^ (n - 1) := by
    by_cases h3 : n = 3
    · subst h3; decide
    · have h4 : 4 ≤ n := by omega
      have hle := four_le_pow_sub_two n h4
      have hsub : n - 1 = (n - 2) + 1 := by omega
      rw [hsub, pow_succ]
      omega
  have h2k_lt_2n : 2 ^ k < 2 ^ n := by omega
  have hN_pos : 0 < N := by omega
  refine ⟨hN_pos, ?_, ?_⟩
  · -- Part 1: pairwise distinct mod N
    intro i j hij
    have hi_lt : fonSet n i < N := by
      dsimp only [fonSet]
      have hle_half : 2 ^ (i : ℕ) ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hj_lt : fonSet n j < N := by
      dsimp only [fonSet]
      have hle_half : 2 ^ (j : ℕ) ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] at hij
    dsimp only [fonSet] at hij
    have hpow_eq : 2 ^ (i : ℕ) = 2 ^ (j : ℕ) := by
      have hi1 : 1 ≤ 2 ^ (i : ℕ) := Nat.one_le_pow _ 2 (by omega)
      have hj1 : 1 ≤ 2 ^ (j : ℕ) := Nat.one_le_pow _ 2 (by omega)
      omega
    exact Fin.ext (Nat.pow_right_injective (by omega : 1 < 2) hpow_eq)
  · -- Part 2: unique n-multiset sum mod N
    intro c hc_sum hmod
    set M := ∑ i : Fin n, c i * 2 ^ (i : ℕ)
    have hsum_A : (∑ i : Fin n, fonSet n i) + n = 2 ^ n - 1 := by
      have hstep : ∀ i : Fin n, fonSet n i + 1 = 2 ^ (i : ℕ) := by
        intro i
        dsimp only [fonSet]
        have h1 : 1 ≤ 2 ^ (i : ℕ) := Nat.one_le_pow _ 2 (by omega)
        omega
      have hadd : (∑ i : Fin n, (fonSet n i + 1)) = ∑ i : Fin n, 2 ^ (i : ℕ) := by
        apply Finset.sum_congr rfl
        intro i _
        exact hstep i
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
          sum_pow2_fin] at hadd
      exact hadd
    have hsum_cA : (∑ i : Fin n, c i * fonSet n i) + n = M := by
      have hstep : ∀ i : Fin n, c i * fonSet n i + c i = c i * 2 ^ (i : ℕ) := by
        intro i
        dsimp only [fonSet]
        have h1 : 1 ≤ 2 ^ (i : ℕ) := Nat.one_le_pow _ 2 (by omega)
        calc c i * (2 ^ (i : ℕ) - 1) + c i
            = c i * (2 ^ (i : ℕ) - 1) + c i * 1 := by rw [mul_one]
          _ = c i * ((2 ^ (i : ℕ) - 1) + 1) := by rw [← mul_add]
          _ = c i * 2 ^ (i : ℕ) := by rw [Nat.sub_add_cancel h1]
      have hadd : (∑ i : Fin n, (c i * fonSet n i + c i)) = M := by
        apply Finset.sum_congr rfl
        intro i _
        exact hstep i
      rw [Finset.sum_add_distrib, hc_sum] at hadd
      exact hadd
    have hM_mod : M % N = (2 ^ n - 1) % N := by
      rw [← hsum_cA, ← hsum_A]
      rw [Nat.add_mod, hmod, ← Nat.add_mod]
    have hM_lb : n ≤ M := by
      calc n = ∑ i : Fin n, c i := hc_sum.symm
        _ = ∑ i : Fin n, c i * 1 := by simp
        _ ≤ ∑ i : Fin n, c i * 2 ^ (i : ℕ) := by
          apply Finset.sum_le_sum
          intro i _
          exact Nat.mul_le_mul_left (c i) (Nat.one_le_pow _ 2 (by omega))
    have hM_ub : M ≤ n * 2 ^ (n - 1) := by
      calc M = ∑ i : Fin n, c i * 2 ^ (i : ℕ) := rfl
        _ ≤ ∑ i : Fin n, c i * 2 ^ (n - 1) := by
          apply Finset.sum_le_sum
          intro i _
          exact Nat.mul_le_mul_left (c i) (Nat.pow_le_pow_right (by omega) (by omega))
        _ = (∑ i : Fin n, c i) * 2 ^ (n - 1) := by rw [← Finset.sum_mul]
        _ = n * 2 ^ (n - 1) := by rw [hc_sum]
    have h2n_mod : (2 ^ n - 1) % N = 2 ^ k - 1 := by
      have hdecomp : 2 ^ n - 1 = N + (2 ^ k - 1) := by omega
      rw [hdecomp, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    have hM_mod_val : M % N = 2 ^ k - 1 := by rw [hM_mod, h2n_mod]
    have hM_ge_target : 2 ^ n - 1 ≤ M := by
      by_contra hlt
      have hlt' : M < 2 ^ n - 1 := Nat.lt_of_not_le hlt
      by_cases hltN : M < N
      · rw [Nat.mod_eq_of_lt hltN] at hM_mod_val
        omega
      · have hgeN : N ≤ M := Nat.le_of_not_lt hltN
        have hsub_lt : M - N < N := by omega
        have hdecomp : M = N + (M - N) := by omega
        have hm : M % N = M - N := by
          conv_lhs => rw [hdecomp]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt hsub_lt]
        omega
    have hM_eq_q : ∃ q : ℕ, M = (2 ^ n - 1) + q * N := by
      have hdivM := Nat.div_add_mod M N
      have hdivT : N * 1 + (2 ^ k - 1) = 2 ^ n - 1 := by omega
      have hq_ge : 1 ≤ M / N := by nlinarith
      refine ⟨M / N - 1, ?_⟩
      have hmul : (M / N - 1) * N + N = N * (M / N) := by
        calc (M / N - 1) * N + N = (M / N - 1 + 1) * N := by ring
          _ = (M / N) * N := by rw [Nat.sub_add_cancel hq_ge]
          _ = N * (M / N) := Nat.mul_comm _ _
      omega
    rcases hM_eq_q with ⟨q, hM_eq_q⟩
    by_cases hq0 : q = 0
    · subst hq0
      have hM_exact : M = 2 ^ n - 1 := by omega
      have hcast : n = (n - 1) + 1 := by omega
      let c_d : Fin ((n - 1) + 1) → ℕ := fun j => c (j.cast hcast.symm)
      have hM_d : (∑ j : Fin ((n - 1) + 1), c_d j * 2 ^ (j : ℕ)) = 2 ^ ((n - 1) + 1) - 1 := by
        have hsum_eq : (∑ j : Fin ((n - 1) + 1), c_d j * 2 ^ (j : ℕ)) = M := by
          dsimp only [M, c_d]
          exact Fintype.sum_equiv (finCongr hcast.symm) _ _ (fun j => by simp)
        rw [hsum_eq, ← hcast]
        exact hM_exact
      have hS_d : (∑ j : Fin ((n - 1) + 1), c_d j) = (n - 1) + 1 := by
        have hsum_eq : (∑ j : Fin ((n - 1) + 1), c_d j) = ∑ i : Fin n, c i := by
          dsimp only [c_d]
          exact Fintype.sum_equiv (finCongr hcast.symm) _ _ (fun j => by simp)
        rw [hsum_eq, hc_sum, ← hcast]
      have hall := bounded_pow2_sum_all_ones (n - 1) c_d hM_d hS_d
      intro i
      have hi := hall (i.cast hcast)
      simpa [c_d] using hi
    · exfalso
      have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero hq0
      have hq2k_lt : q * 2 ^ k + 1 < 2 ^ (n - 1) := by
        by_cases h3 : n = 3
        · subst h3
          have hk1 : Nat.log 2 3 = 1 := by decide
          dsimp only [k, N] at hM_eq_q hM_ub ⊢
          rw [hk1] at hM_eq_q ⊢
          omega
        · by_cases h4 : n = 4
          · subst h4
            have hk2 : Nat.log 2 4 = 2 := by decide
            dsimp only [k, N] at hM_eq_q hM_ub ⊢
            rw [hk2] at hM_eq_q ⊢
            omega
          · by_cases h5 : n = 5
            · subst h5
              have hk2 : Nat.log 2 5 = 2 := by decide
              dsimp only [k, N] at hM_eq_q hM_ub ⊢
              rw [hk2] at hM_eq_q ⊢
              omega
            · have hn6 : 6 ≤ n := by omega
              have h4n : n ≤ 2 ^ (n - 2) := four_le_pow_sub_two n (by omega)
              have hpow_n2 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
                have : n - 1 = (n - 2) + 1 := by omega
                rw [this, pow_succ, mul_comm]
              have hN_lb : 3 * 2 ^ (n - 2) ≤ N := by omega
              have h3q_lt : 3 * q < 2 * n := by
                have h1 : q * (3 * 2 ^ (n - 2)) ≤ q * N := Nat.mul_le_mul_left q hN_lb
                have h2 : q * N < n * 2 ^ (n - 1) := by omega
                have h3 : n * 2 ^ (n - 1) = (2 * n) * 2 ^ (n - 2) := by rw [hpow_n2]; ring
                have h4 : (3 * q) * 2 ^ (n - 2) < (2 * n) * 2 ^ (n - 2) := by nlinarith
                exact Nat.lt_of_mul_lt_mul_right h4
              have hsq := two_mul_sq_le_three_mul_pow n hn6
              have hmul_k : 3 * (q * 2 ^ k) < 2 * n * n := by nlinarith
              nlinarith
      have hM_decomp : M = ((2 ^ (n - 1) - 1) - q * 2 ^ k) + 2 ^ (n - 1) * (2 * q + 1) := by
        have h1 : q * N = q * (2 * 2 ^ (n - 1)) - q * 2 ^ k := by
          dsimp only [N]
          rw [Nat.mul_sub_left_distrib, hpow_half]
        have h2 : q * 2 ^ k ≤ q * (2 * 2 ^ (n - 1)) := by nlinarith
        have h3 : 2 ^ (n - 1) * (2 * q + 1) = q * (2 * 2 ^ (n - 1)) + 2 ^ (n - 1) := by ring
        omega
      have hrem_lt : (2 ^ (n - 1) - 1) - q * 2 ^ k < 2 ^ (n - 1) := by omega
      have hM_div : M / 2 ^ (n - 1) = 2 * q + 1 := by
        rw [hM_decomp, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hrem_lt, Nat.zero_add]
      have hM_mod_half : M % 2 ^ (n - 1) = (2 ^ (n - 1) - 1) - q * 2 ^ k := by
        rw [hM_decomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
      have hpop_comp := popcount_complement (n - 1) (q * 2 ^ k) (by omega)
      rw [popcount_mul_two_pow q k] at hpop_comp
      have hpop_le : popcount q ≤ q := popcount_le_self q
      have hcast : n = (n - 1) + 1 := by omega
      let c_d : Fin ((n - 1) + 1) → ℕ := fun j => c (j.cast hcast.symm)
      have hlb := bounded_pow2_sum_lb (n - 1) c_d
      dsimp only at hlb
      have hsum_M : (∑ j : Fin ((n - 1) + 1), c_d j * 2 ^ (j : ℕ)) = M := by
        dsimp only [M, c_d]
        exact Fintype.sum_equiv (finCongr hcast.symm) _ _ (fun j => by simp)
      have hsum_c : (∑ j : Fin ((n - 1) + 1), c_d j) = n := by
        have h1 : (∑ j : Fin ((n - 1) + 1), c_d j) = ∑ i : Fin n, c i := by
          dsimp only [c_d]
          exact Fintype.sum_equiv (finCongr hcast.symm) _ _ (fun j => by simp)
        rw [h1, hc_sum]
      rw [hsum_M, hsum_c, hM_div, hM_mod_half] at hlb
      omega

/-- Corollary n = 9: N = 504 (matching exact N_min(9) = 504). -/
theorem fonollosa_upper_bound_9 : ValidFonSet 504 9 (fonSet 9) := by
  have h := fonollosa_universal_upper_bound 9 (by omega)
  have hN : 2 ^ 9 - 2 ^ (Nat.log 2 9) = 504 := by decide
  rw [hN] at h
  exact h

/-- Corollary n = 10: N = 1016 (exact constructive upper bound for n = 10). -/
theorem fonollosa_upper_bound_10 : ValidFonSet 1016 10 (fonSet 10) := by
  have h := fonollosa_universal_upper_bound 10 (by omega)
  have hN : 2 ^ 10 - 2 ^ (Nat.log 2 10) = 1016 := by decide
  rw [hN] at h
  exact h

#print axioms fonollosa_universal_upper_bound
#print axioms fonollosa_upper_bound_9
#print axioms fonollosa_upper_bound_10

end AI22ProofFon
