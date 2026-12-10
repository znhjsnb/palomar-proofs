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
# Erdős Problem 678
*References:*
- [erdosproblems.com/678](https://www.erdosproblems.com/678)
- [Ca24] S. Cambie, Resolution of an Erdős' problem on least common multiples. arXiv:2410.09138
  (2024).
- [Er79] Erdős, Paul, Some unconventional problems in number theory. Math. Mag. (1979), 67-70.
- [Er92e] Erdős, Pál, Some Unsolved problems in Geometry, Number Theory and Combinatorics. Eureka
  (1992), 44-48.
-/

@[expose] public section

open Asymptotics Filter Finset

namespace Erdos678

/--
The referee of [Er79] found the example $M(96, 7) > M(104, 8)$, showing that there are cases where
$M(n, k) > M(m, k + 1)$ with $m \geq n + k$.
[Er79] Erdős, Paul, Some unconventional problems in number theory. Math. Mag. (1979), 67-70.
-/
@[category test, AMS 11]
lemma lcmInterval_lt_example1 : lcmInterval 104 8 < lcmInterval 96 7 := by decide

/--
The referee of [Er79] found the example $M(132, 7) > M(139, 8)$, showing that there are cases where
$M(n, k) > M(m, k + 1)$ with $m \geq n + k$.
[Er79] Erdős, Paul, Some unconventional problems in number theory. Math. Mag. (1979), 67-70.
-/
@[category test, AMS 11]
lemma lcmInterval_lt_example2 : lcmInterval 139 8 < lcmInterval 132 7 := by decide

/--
Cambie [Ca24] found the example $M(52, 7) > M(62, 8)$.
[Ca24] S. Cambie, Resolution of an Erdős' problem on least common multiples. arXiv:2410.09138 (2024).
-/
@[category test, AMS 11]
lemma lcmInterval_lt_example3 : lcmInterval 62 8 < lcmInterval 52 7 := by decide

/--
Cambie [Ca24] found the example $M(36, 8) > M(48, 9)$.
[Ca24] S. Cambie, Resolution of an Erdős' problem on least common multiples. arXiv:2410.09138 (2024).
-/
@[category test, AMS 11]
lemma lcmInterval_lt_example4 : lcmInterval 47 9 < lcmInterval 36 8 := by decide

set_option linter.style.formal_proof_palomar false in
/--
Write $M(n, k)$ be the least common multiple of $\{n+1, \dotsc, n+k\}$.
Let $k$ be sufficiently large. Are there infinitely many $m, n$ with $m \geq n + k$ such that
$$
M(n, k) > M(m, k + 1)
$$?
The answer is yes, as proved in a strong form by Cambie [Ca24].
[Ca24] S. Cambie, Resolution of an Erdős' problem on least common multiples. arXiv:2410.09138 (2024).

This was formalized in Lean by Alexeev using Aristotle, on top of the PNT+ project.

For a fixed $k$ there are only finitely many such pairs, so "infinitely many" is read here as
ranging over $k$ as well: for every sufficiently large $k$ at least one pair $(m, n)$ occurs.
See `erdos_678.variants.infinitely_many_triples` for the reading in which the infinitude is
stated directly, and `erdos_678.variants.not_infinitely_many_pairs` for why it cannot be asked
of a single $k$.
-/
@[category research solved, question, AMS 11, formal_proof using lean4 at "https://github.com/plby/lean-proofs/blob/68da20b96673899166e94638f5a7fffeb7231d35/src/latest/ErdosProblems/Erdos678.lean"]
theorem erdos_678 :
    ∀ᶠ k in atTop, {(m, n) | n + k ≤ m ∧ lcmInterval m (k + 1) < lcmInterval n k}.Nonempty := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
The pairs $(m, n)$ with $m \geq n + k$ and $M(n, k) > M(m, k + 1)$ are infinite in number once
$k$ is allowed to vary, which is the sense in which Cambie's result answers the question.
-/
@[category research solved, AMS 11, formal_proof using lean4 at "https://github.com/plby/lean-proofs/blob/68da20b96673899166e94638f5a7fffeb7231d35/src/latest/ErdosProblems/Erdos678.lean"]
theorem erdos_678.variants.infinitely_many_triples :
    {(k, m, n) | 3 ≤ k ∧ n + k ≤ m ∧ lcmInterval m (k + 1) < lcmInterval n k}.Infinite := by
  sorry

/--
For a fixed sufficiently large $k$ only finitely many pairs occur: $M(m, k + 1) \geq m + 1$
bounds $m$ by $M(n, k)$, and for large $n$ the inequality reverses. So the question cannot be
read as asking for infinitely many pairs at a single $k$.
-/
@[category research solved, AMS 11]
theorem erdos_678.variants.not_infinitely_many_pairs :
    ¬ ∀ᶠ k in atTop, {(m, n) | n + k ≤ m ∧ lcmInterval m (k + 1) < lcmInterval n k}.Infinite := by
  intro h
  obtain ⟨k, hk⟩ := eventually_atTop.1 h
  apply hk k le_rfl
  refine ((Set.finite_Iic k.factorial).prod (Set.finite_Iic k.factorial)).subset ?_
  rintro ⟨m, n⟩ ⟨hn, hlt⟩
  have bounds (a t : ℕ) : 0 < lcmInterval a t ∧ lcmInterval a t ≤ (a + t) ^ t := by
    let s := Ioc a (a + t)
    have d : s.lcm id ∣ s.prod id := by
      apply Finset.lcm_dvd
      exact fun i hi => Finset.dvd_prod_of_mem id hi
    have p : 0 < s.prod id := prod_pos fun i hi => (Nat.zero_le a).trans_lt (mem_Ioc.mp hi).1
    refine ⟨Nat.pos_of_dvd_of_pos d p, (Nat.le_of_dvd p d).trans ?_⟩
    calc
      s.prod id ≤ s.prod (fun _ => a + t) := prod_le_prod' fun i hi => (mem_Ioc.mp hi).2
      _ = _ := by simp [s, Nat.card_Ioc]
  let P (a t : ℕ) := (range t).prod fun i => a + i
  let L := lcmInterval m (k + 1)
  have front (a t : ℕ) : P a (t + 1) = a * P (a + 1) t := by
    simp only [P, prod_range_succ', Nat.add_zero]
    simp only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, Nat.mul_comm]
  have div (t a : ℕ) (H : ∀ i ≤ t, a + i ∣ L) : P a (t + 1) ∣ t.factorial * L := by
    induction t generalizing a with
    | zero => simpa [P, prod_range_succ] using H 0 le_rfl
    | succ t ih =>
      have u : P a ((t + 1) + 1) ∣ (a + (t + 1)) * (t.factorial * L) := by
        simpa only [P, prod_range_succ, Nat.mul_comm] using
          Nat.mul_dvd_mul_left (a + (t + 1)) (ih a fun i hi => H i (by omega))
      have v : P a ((t + 1) + 1) ∣ a * (t.factorial * L) := by
        rw [front]
        refine Nat.mul_dvd_mul_left _ (ih (a + 1) fun i hi => ?_)
        simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using H (i + 1) (Nat.succ_le_succ hi)
      simpa only [← Nat.sub_mul, Nat.add_sub_cancel_left, Nat.factorial_succ, Nat.mul_assoc] using
        Nat.dvd_sub u v
  have d := div k (m + 1) (by
    intro i hi
    change id (m + 1 + i) ∣ (Ioc m (m + (k + 1))).lcm id
    apply Finset.dvd_lcm
    exact mem_Ioc.mpr ⟨by omega, by omega⟩)
  have small : m ^ (k + 1) < k.factorial * m ^ k := calc
    _ = (range (k + 1)).prod (fun _ => m) := by simp
    _ ≤ P (m + 1) (k + 1) := prod_le_prod' fun i _ => show m ≤ m + 1 + i by omega
    _ ≤ k.factorial * L := Nat.le_of_dvd (Nat.mul_pos k.factorial_pos (bounds m (k + 1)).1) d
    _ < _ := Nat.mul_lt_mul_of_pos_left
      (hlt.trans_le ((bounds n k).2.trans (Nat.pow_le_pow_left hn k))) k.factorial_pos
  rw [pow_succ'] at small
  have hm := (Nat.lt_of_mul_lt_mul_right small).le
  exact ⟨hm, show n ≤ k.factorial by omega⟩

end Erdos678
