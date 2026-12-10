/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Erdős Problem 1004

*Reference:* [erdosproblems.com/1004](https://www.erdosproblems.com/1004)
-/

@[expose] public section

open Filter Real Nat

namespace Erdos1004

/-- `IsDistinctTotientRun n K` means that the values `φ(n+1), φ(n+2), ..., φ(n+K)` are all distinct. -/

def IsDistinctTotientRun (n K : ℕ) : Prop :=
  (Set.Icc (n + 1) (n + K)).InjOn totient

/--
Erdős, Pomerance, and Sárközy [EPS87] proved that if φ(n+k) are all distinct for 1 ≤ k ≤ K then
K ≤ n / exp(c (log n)^{1/3}) for some constant c > 0.
Here we state the existence of such a constant c.
-/
theorem erdos_1004.variants.le_of_isDistinctTotientRun :
    ∃ (c : ℝ) (hc : c > 0),
      ∀ᶠ n in atTop, ∀ (K : ℕ), IsDistinctTotientRun n K →
        (K : ℝ) ≤ (n : ℝ) / Real.exp (c * (Real.log n) ^ (1/3 : ℝ)) := by
  refine ⟨1 / 10, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop ⌈Real.exp 131072⌉₊] with n hn
  intro K hK
  have hn' : Real.exp 131072 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hn₀ : (0 : ℝ) < n := (Real.exp_pos _).trans_le hn'
  have hL := (Real.le_log_iff_exp_le hn₀).2 hn'
  have h₁ : 1 ≤ Real.log n := by linarith only [hL]
  let z : ℝ := 1 / 10 * (Real.log n) ^ (1 / 3 : ℝ)
  let r := Real.exp z
  have hz : 0 ≤ z := mul_nonneg (by norm_num) (Real.rpow_nonneg (zero_le_one.trans h₁) _)
  have hr : 1 ≤ r := by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hz
  let m := ⌈r⌉₊
  have hm : r ≤ (m : ℝ) := Nat.le_ceil _
  have hm₀ : 0 < m := by exact_mod_cast ((Real.exp_pos z).trans_le hm)
  obtain ⟨p, hp₁, hp₂, hp₃⟩ := @Nat.exists_prime_lt_and_le_two_mul (2 * m) (by omega)
  have hpr : (p : ℝ) ≤ 8 * r := by
    have hu : (p : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast (show p ≤ 4 * m by omega)
    have hm' : (m : ℝ) < r + 1 := Nat.ceil_lt_add_one (Real.exp_pos z).le
    linarith only [hu, hm', hr]
  have hbig : 2 * p ^ 5 ≤ n := by
    have hl := Real.rpow_le_rpow_of_exponent_le h₁ (show (1 / 3 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at hl
    have h : 2 * (p : ℝ) ^ 5 ≤ n := calc
      _ ≤ 2 * (8 * r) ^ 5 := by gcongr <;> linarith
      _ = 65536 * r ^ 5 := by ring
      _ ≤ Real.exp 65536 * r ^ 5 :=
        mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (65536 : ℝ)])
          (pow_nonneg (zero_le_one.trans hr) _)
      _ = Real.exp (65536 + ((5 : ℕ) : ℝ) * z) := by rw [Real.exp_add, Real.exp_nat_mul]
      _ ≤ Real.exp (Real.log n) := Real.exp_le_exp.mpr (by dsimp only [z]; linarith only [hl, hL])
      _ = n := Real.exp_log hn₀
    exact_mod_cast h
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  have hq : 0 < q := by omega
  let b := q * (q + 1)
  let s := q ^ 2 * b
  let t := b * (n / s + 1) + 1
  have hb : 0 < b := by dsimp only [b]; positivity
  have hs : 0 < s := Nat.mul_pos (pow_pos hq _) hb
  have hdiv := Nat.mod_add_div n s
  have hmod := Nat.mod_lt n hs
  have he : q ^ 2 * t = s * (n / s) + s + q ^ 2 := by dsimp only [s, t]; ring
  have hqs : q ^ 2 ≤ s := by
    simpa only [s, mul_one] using Nat.mul_le_mul_left (q ^ 2) (show 1 ≤ b from hb)
  have hx : n < q ^ 2 * t := by omega
  have hxu : q ^ 2 * t ≤ n + 2 * s := by omega
  have hstep : 2 * (q + 1) * s ≤ n := calc
    _ ≤ 2 * (q + 1) * ((q + 1) ^ 2 * ((q + 1) * (q + 1))) := by
      dsimp only [s, b]; gcongr <;> omega
    _ = 2 * (q + 1) ^ 5 := by ring
    _ ≤ n := hbig
  have hsq : totient (q ^ 2) = q * totient q := by
    have H := Nat.totient_mul_prod_primeFactors (q ^ 2)
    simp [Nat.primeFactors_pow] at H
    have hprod : 0 < q.primeFactors.prod id :=
      Finset.prod_pos fun a ha => (Nat.prime_of_mem_primeFactors ha).pos
    apply mul_right_cancel₀ hprod.ne'
    calc
      totient (q ^ 2) * q.primeFactors.prod id =
          q ^ 2 * q.primeFactors.prod (fun x => x - 1) := H
      _ = q * (q * q.primeFactors.prod (fun x => x - 1)) := by ring
      _ = q * (totient q * q.primeFactors.prod id) := by
        rw [← Nat.totient_mul_prod_primeFactors q] <;> rfl
      _ = q * totient q * q.primeFactors.prod id := by ring
  have cop (a j : ℕ) : a.Coprime (a * j + 1) := by
    simpa [Nat.Coprime] using Nat.dvd_sub (Nat.gcd_dvd_right a (a * j + 1))
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a (a * j + 1)) j)
  have hφ : totient (q ^ 2 * t) = totient (b * t) := by
    have hqt : q.Coprime t := by
      simpa only [t, b, mul_assoc] using cop q ((q + 1) * (n / s + 1))
    have hbt : b.Coprime t := cop b _
    have hqq : q.Coprime (q + 1) := by simpa only [mul_one] using cop q 1
    rw [Nat.totient_mul (hqt.pow_left 2), Nat.totient_mul hbt, hsq]
    dsimp only [b]
    rw [Nat.totient_mul hqq, Nat.totient_prime (show (q + 1).Prime by assumption)]
    simp [mul_comm]
  have hxy : q ^ 2 * t < b * t := by
    dsimp only [b]
    nlinarith only [Nat.mul_pos hq (show 0 < t from Nat.succ_pos _)]
  have hy : n + K < b * t := by
    by_contra! hh
    exact hxy.ne (hK ⟨hx, hxy.le.trans hh⟩ ⟨hx.trans hxy, hh⟩ hφ)
  have hKm : K * m ≤ n := by
    have hv := Nat.mul_le_mul_left q hy.le
    dsimp only [b] at hv
    nlinarith only [hv, Nat.mul_le_mul_left (q + 1) hxu, hstep,
      Nat.mul_le_mul_right K (show 2 * m ≤ q by omega)]
  exact (le_div_iff₀ (Real.exp_pos z)).2
    ((mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg K)).trans (by exact_mod_cast hKm))

end Erdos1004
