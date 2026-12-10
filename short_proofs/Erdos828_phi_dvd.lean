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

public import FormalConjecturesUtil

/-!
# Erdős Problem 828

*Reference:* [erdosproblems.com/828](https://www.erdosproblems.com/828)
-/

@[expose] public section

namespace Erdos828

open scoped Nat

/--
Is it true that, for any $a \in \mathbb{Z}$, there are infinitely many $n$ such that
$$\phi(n) | n + a$$?
-/
@[category research open, question, AMS 11]
theorem erdos_828 : ∀ a : ℤ, Set.Infinite {n : ℕ | ↑(φ n) ∣ n + a} := by
  sorry

/--
When $n > 1$, Lehmer conjectured that $\phi(n) | n - 1$ if and only if $n$ is prime.
-/
@[category research open, question, AMS 11]
theorem erdos_828.variants.lehmer_conjecture : ∀ n > 1, φ n ∣ n - 1 ↔ Prime n := by
  sorry

/--
It is an easy exercise to show that $\phi(n) | n$ if and only if $n = 0, 1$ or $n = 2^a 3^b$ for
some $a > 0$.
-/
@[category textbook, AMS 11]
theorem erdos_828.variants.phi_dvd_self_iff_pow2_pow3 {n : ℕ} :
    φ n ∣ n ↔ n ≤ 1 ∨ ∃ᵉ (a > 0) (b), n = 2 ^ a * 3 ^ b := by
  have cancel {c x y : ℕ} (hc : 0 < c) : c * x ∣ c * y ↔ x ∣ y :=
    ⟨Nat.dvd_of_mul_dvd_mul_left hc, Nat.mul_dvd_mul_left c⟩
  have two (a m : ℕ) (hc : Nat.Coprime 2 m) : φ (2 ^ (a+1) * m) ∣ 2 ^ (a+1) * m ↔ φ m ∣ 2 * m := by
    rw [Nat.totient_mul (hc.pow_left (a+1)), Nat.totient_prime_pow_succ Nat.prime_two,
      show (2 : ℕ) - 1 = 1 from rfl, mul_one, pow_succ, mul_assoc, cancel (show 0 < 2 ^ a by positivity)]
  have oddPart {m : ℕ} (hm : Odd m) : (1 < m → 2 ∣ φ m) ∧ (φ m ∣ 2 * m → ∃ b : ℕ, m = 3 ^ b) := by
    induction m using Nat.recOnPosPrimePosCoprime with
    | zero | one => exact ⟨by simp, fun _ ↦ ⟨0, by simp_all [Odd]⟩⟩
    | prime_pow p e hp he =>
      obtain _ | e := e <;> try omega
      rw [pow_succ] at hm
      obtain ⟨k, rfl⟩ := (Nat.odd_mul.mp hm).2
      rw [Nat.totient_prime_pow_succ hp, Nat.add_sub_cancel, pow_succ, mul_left_comm 2,
        cancel (pow_pos hp.pos e), cancel (by decide : 0 < 2), Nat.dvd_prime hp]
      exact ⟨fun _ ↦ dvd_mul_of_dvd_right (show 2 ∣ 2 * k by simp) _,
        fun h ↦ ⟨e + 1, by simp [show k = 1 by omega, pow_succ]⟩⟩
    | coprime x y hx hy hc ix iy =>
      have dx := (ix (Nat.odd_mul.mp hm).1).1 hx
      have dy := (iy (Nat.odd_mul.mp hm).2).1 hy
      rw [Nat.totient_mul hc]; refine ⟨fun _ ↦ dvd_mul_of_dvd_left dx _, fun h ↦ ?_⟩
      obtain ⟨k, hk⟩ := hm; have := (Nat.mul_dvd_mul dx dy).trans h; omega
  refine ⟨fun h ↦ or_iff_not_imp_left.mpr fun hn ↦ ?_, ?_⟩
  · obtain ⟨a, m, h₁, h₂⟩ := @Nat.exists_eq_two_pow_mul_odd n (by omega); subst n
    obtain ⟨he, h₃⟩ := oddPart (m := m) (by assumption)
    obtain ⟨k, hk⟩ : Odd m := by assumption
    obtain _ | a := a
    · simp only [pow_zero, one_mul] at hn h; have := (he (by omega)).trans h; omega
    obtain ⟨b, rfl⟩ := h₃ ((two a m (Nat.prime_two.coprime_iff_not_dvd.2 (by omega))).1 h)
    exact ⟨a + 1, Nat.succ_pos _, b, rfl⟩
  · rintro (hn | ⟨_ | a, ha, b, rfl⟩) <;> try omega
    · interval_cases n <;> simp
    apply (two a _ ((by decide : Nat.Coprime 2 3).pow_right b)).2; cases b
    · simp
    exact ⟨3, by rw [Nat.totient_prime_pow_succ Nat.prime_three, pow_succ]; ring⟩

end Erdos828
