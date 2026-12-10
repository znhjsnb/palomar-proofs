/-
Copyright 2026 The Formal Conjectures Authors.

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
# Erdős Problem 453

*References:*
- [erdosproblems.com/453](https://www.erdosproblems.com/453)
- [Er70b] Erdős, P., *Some applications of graph theory to number theory*. Proc. Second Chapel Hill
  Conf. on Combinatorial Mathematics and its Applications (Univ. North Carolina, Chapel Hill, N.C.,
  1970) (1970), 136-145.
- [Er74b] Erdős, P., *Remarks on some problems in number theory*. Math. Balkanica (1974), 197-202.
- [Er77c] Erdős, Paul, *Problems and results on combinatorial number theory. III*. Number theory day
  (Proc. Conf., Rockefeller Univ., New York, 1976) (1977), 43-72.
- [Er80] Erdős, Paul, *A survey of problems in combinatorial number theory*. Ann. Discrete Math.
  (1980), 89-115.
- [ErGr80] Erdős, P. and Graham, R., *Old and new problems and results in combinatorial number
  theory*. Monographies de L'Enseignement Mathematique (1980).
- [Gu04] Guy, Richard K., *Unsolved problems in number theory*. (2004), xviii+437.
- [Po79] Pomerance, Carl, *The prime number graph*. Math. Comp. (1979), 399-408.
-/

@[expose] public section

namespace Erdos453

/-- The eventual prime inequality asked in Erdős Problem 453, using Mathlib's zero-based primes. -/
def EventuallyHasPrimeWitness : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ i : ℕ, i < n ∧
      (Nat.nth Nat.Prime n) ^ (2 : ℕ) <
        Nat.nth Nat.Prime (n + i) * Nat.nth Nat.Prime (n - i)

/--
Is it true that, for all sufficiently large $n$, there exists some $i<n$ such that
$$
p_n^2 < p_{n+i}p_{n-i},
$$
where $p_k$ is the $k$th prime?

Pomerance proved that the answer is no.
-/
@[category research solved, question, AMS 11]
theorem erdos_453 : ¬ EventuallyHasPrimeWitness := by
  classical
  rintro ⟨N, hN⟩
  let p := Nat.nth Nat.Prime
  let L (j : ℕ) := Real.log (p j : ℝ)
  have hp₁ (j : ℕ) : (1 : ℝ) < p j := by
    exact_mod_cast (Nat.nth_mem_of_infinite Nat.infinite_setOf_prime j : (p j).Prime).one_lt
  have hp (j : ℕ) : (0 : ℝ) < p j := zero_lt_one.trans (hp₁ j)
  have mono : StrictMono L := fun i j h =>
    Real.log_lt_log (hp i) (by exact_mod_cast Nat.nth_strictMono Nat.infinite_setOf_prime h)
  suffices hs : Summable (fun j : ℕ => (1 : ℝ) / p j) by
    let t (q : Nat.Primes) := Nat.count Nat.Prime q.1
    have ht (q : Nat.Primes) : p (t q) = q.1 := by apply Nat.nth_count <;> exact q.2
    have hinj : Function.Injective t := fun a b h => Subtype.ext (by simpa only [ht] using congrArg p h)
    first | apply Nat.Primes.not_summable_one_div | apply not_summable_one_div_on_primes
    try apply summable_subtype_iff_indicator.mp
    simpa only [Function.comp_def, ht, one_div] using hs.comp_injective hinj
  let c := (L (N + 1) - L N) / ((N : ℝ) + 1)
  have hc : 0 < c := div_pos (sub_pos.mpr (mono (Nat.lt_succ_self N))) (by positivity)
  refine (summable_nat_add_iff (N + 1)).mp <| Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    (summable_geometric_of_lt_one (Real.exp_pos (-(c / 2))).le (by
      simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (neg_lt_zero.mpr (half_pos hc))))
  intro j
  obtain ⟨k, hk, H⟩ := Finset.exists_max_image (Finset.range (j + (N + 1) + 1))
    (fun n : ℕ => L n - c * n) ⟨0, by simp⟩
  simp only [Finset.mem_range, Nat.lt_succ_iff] at hk H
  have hbase : L N ≤ L k - c * k := by
    simpa [c, div_mul_cancel₀ _ (show (N : ℝ) + 1 ≠ 0 by positivity)] using H (N + 1) (by omega)
  obtain ⟨i, hi, hw⟩ := hN k (by
    by_contra! h; nlinarith only [hbase, mono h, mul_nonneg hc.le (Nat.cast_nonneg k)])
  have hj : j ≤ 2 * k := by
    by_contra! h
    have hs := add_le_add (H (k + i) (by omega)) (H (k - i) (by omega))
    have hl := Real.log_lt_log (pow_pos (hp k) 2)
      (show (p k : ℝ) ^ 2 < (p (k + i) : ℝ) * p (k - i) by exact_mod_cast hw)
    simp only [L, Nat.cast_add, Nat.cast_sub hi.le, Real.log_pow, Nat.cast_ofNat,
      Real.log_mul (hp (k + i)).ne' (hp (k - i)).ne'] at hs hl
    nlinarith only [hs, hl]
  have hb : -L (j + (N + 1)) ≤ (j : ℝ) * (-(c / 2)) := by
    nlinarith only [hbase, (Real.log_nonneg (hp₁ N).le : 0 ≤ L N), mono.monotone hk,
      mul_le_mul_of_nonneg_left (show (j : ℝ) ≤ 2 * k by exact_mod_cast hj) hc.le]
  simpa only [L, one_div, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (hp (j + (N + 1)))]
    using Real.exp_le_exp.mpr hb

end Erdos453
