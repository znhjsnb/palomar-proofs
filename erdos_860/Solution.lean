/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 znhjsnb.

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
# Erdos Problem 860: Erdos-Selfridge Lower Bound h(n) > (3 - o(1))n (Solution)

*Reference:*
- `FormalConjectures/ErdosProblems/860.lean`
-/

@[expose] public section

open Filter Asymptotics

namespace Erdos860

/-- There are distinct integers $a_1,\ldots,a_{\pi(n)}$ in the open interval $(m,m+L)$ such that
$p_i \mid a_i$ for every $1 \leq i \leq \pi(n)$, where $p_i$ is the $i$th prime. Primes are
indexed from $0$ by `Nat.nth Nat.Prime`, so $p_i$ is `Nat.nth Nat.Prime (i - 1)`. -/
def HasPrimeMultiples (n m L : ℕ) : Prop :=
  ∃ a : Fin (Nat.primeCounting n) → ℕ,
    Function.Injective a ∧ ∀ i, m < a i ∧ a i < m + L ∧ Nat.nth Nat.Prime i.val ∣ a i

/-- $h(n)$: the least $L$ such that for every $m \geq 1$ the open interval $(m,m+L)$ contains
distinct integers $a_1,\ldots,a_{\pi(n)}$ with $p_i \mid a_i$, where $p_i$ is the $i$th prime.

The set of such $L$ is nonempty: $L = n\pi(n)+1$ works, since each $p_i \leq n$ has at least
$\pi(n)$ multiples in $(m,m+L)$, so the $a_i$ can be chosen one by one. So `sInf` is the true
minimum. For $n < 2$ there are no primes and $h(n) = 0$. -/
noncomputable def h (n : ℕ) : ℕ :=
  sInf {L : ℕ | ∀ m, 1 ≤ m → HasPrimeMultiples n m L}

/--
Erdős and Selfridge proved $h(n)>(3-o(1))n$.

[ErPo80, (19), p. 159] states this as $\limsup h(n)/n \geq 3$, that is, it holds for infinitely
many $n$. We state that form.
-/
theorem erdos_860.variants.erdos_selfridge_lower :
    ∀ ε > (0 : ℝ), ∃ᶠ n : ℕ in atTop, (3 - ε) * n ≤ (h n : ℝ) := by
  classical
  have works (n : ℕ) : ∀ m, 1 ≤ m → HasPrimeMultiples n m (h n) := by
    let c := ∏ i : Fin (Nat.primeCounting n), Nat.nth Nat.Prime i.val
    have hc : 0 < c := by
      apply Finset.prod_pos
      intro i _
      have hp : (Nat.nth Nat.Prime i.val).Prime := by
        first | exact Nat.prime_nth_prime _ | exact Nat.nth_mem_of_infinite Nat.infinite_setOf_prime _
      exact hp.pos
    have hd (i : Fin (Nat.primeCounting n)) : Nat.nth Nat.Prime i.val ∣ c :=
      Finset.dvd_prod_of_mem (fun j : Fin (Nat.primeCounting n) => Nat.nth Nat.Prime j.val)
        (Finset.mem_univ i)
    change sInf {L : ℕ | ∀ m, 1 ≤ m → HasPrimeMultiples n m L} ∈
      {L : ℕ | ∀ m, 1 ≤ m → HasPrimeMultiples n m L}
    apply Nat.sInf_mem
    refine ⟨c * (Nat.primeCounting n + 1) + 1, ?_⟩
    intro m _
    refine ⟨fun i => c * (m / c + i.val + 1), ?_, ?_⟩
    · intro i j hij
      have he : m / c + i.val + 1 = m / c + j.val + 1 := by
        first | exact Nat.eq_of_mul_eq_mul_left hc hij | exact mul_left_cancel₀ hc.ne' hij
      exact Fin.ext (by omega)
    · intro i
      have := Nat.mod_add_div m c
      have := Nat.mod_lt m hc
      have := Nat.mul_le_mul_left c (Nat.le_of_lt i.isLt)
      refine ⟨?_, ?_, (hd i).trans ⟨_, rfl⟩⟩ <;> simp only [Nat.mul_add, Nat.mul_one] <;> omega
  have primeIndex {p n : ℕ} (hp : p.Prime) (hn : p ≤ n) :
      ∃ i : Fin (Nat.primeCounting n), Nat.nth Nat.Prime i.val = p := by
    have hs : Nat.count Nat.Prime (p + 1) = Nat.count Nat.Prime p + 1 := by
      first | solve | simp [Nat.count_succ, hp]
    have hm : Nat.count Nat.Prime (p + 1) ≤ Nat.count Nat.Prime (n + 1) := by
      have hle := Nat.succ_le_succ hn
      first | exact Nat.monotone_primeCounting hn | exact Nat.count_monotone _ hle
    refine ⟨⟨Nat.count Nat.Prime p, ?_⟩, ?_⟩
    · change Nat.count Nat.Prime p < Nat.count Nat.Prime (n + 1)
      omega
    · first | exact Nat.nth_count hp
  have crt (s : Finset ℕ) (f : ℕ → ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
      ∃ t : ℕ, ∀ p ∈ s, Nat.ModEq p t (f p) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert p s hp ih =>
      have hs' (q : ℕ) (hq : q ∈ s) := hs q (Finset.mem_insert_of_mem hq)
      obtain ⟨t, ht⟩ := ih hs'
      have pair (q : ℕ) (hq : q ∈ s) : Nat.Coprime p q := by
        have hne : p ≠ q := by rintro rfl; exact hp hq
        exact (Nat.coprime_primes (hs p (Finset.mem_insert_self _ _)) (hs' q hq)).2 hne
      have cop : Nat.Coprime p (∏ q ∈ s, q) := by
        first | exact Nat.Coprime.prod_right pair | simpa only [Nat.coprime_prod_right_iff] using pair
      obtain ⟨z, hz, hzs⟩ := Nat.chineseRemainder cop (f p) t
      refine ⟨z, fun q hq => ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hz
      · have hd : q ∣ ∏ a ∈ s, a := Finset.dvd_prod_of_mem (fun a : ℕ => a) hq
        have hzt : Nat.ModEq q z t := by first | exact hzs.of_dvd hd | exact Nat.ModEq.of_dvd hd hzs
        exact hzt.trans (ht q hq)
  let S (k : ℕ) := (Finset.Ico (k ^ 4) ((k + 1) ^ 4)).filter Nat.Prime
  have selfBound (k : ℕ) : k ≤ (k + 1) ^ 4 := by
    nlinarith only [Nat.zero_le k, Nat.zero_le (k ^ 2), Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 4)]
  -- Otherwise the prime reciprocals in the kth block have sum O(1/k²).
  have rich (K : ℕ) : ∃ k ≥ K, 17 * k ^ 2 < (S k).card := by
    by_contra! hn
    let C := (K + 1) ^ 4 + 17
    have bound (k : ℕ) (hk : 0 < k) : (S k).card ≤ C * k ^ 2 := by
      by_cases hK : K ≤ k
      · exact (hn k hK).trans (Nat.mul_le_mul_right _ (show 17 ≤ C by dsimp [C]; omega))
      · have hsub : S k ⊆ Finset.range ((k + 1) ^ 4) := by
          intro p hp
          exact Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2
        have hle : (k + 1) ^ 4 ≤ (K + 1) ^ 4 := Nat.pow_le_pow_left (by omega) _
        calc
          (S k).card ≤ (Finset.range ((k + 1) ^ 4)).card := Finset.card_le_card hsub
          _ ≤ C := by rw [Finset.card_range]; dsimp [C]; omega
          _ ≤ C * k ^ 2 := by
            simpa only [Nat.mul_one] using Nat.mul_le_mul_left C (show 1 ≤ k ^ 2 from pow_pos hk _)
    let f (p : ℕ) : ℝ := if p.Prime then 1 / (p : ℝ) else 0
    let F (k : ℕ) := ∑ p ∈ Finset.range (k ^ 4), f p
    have hf (p : ℕ) : 0 ≤ f p := by dsimp [f]; split <;> positivity
    have step (k : ℕ) (hk : 0 < k) : F (k + 1) ≤ F k + (C : ℝ) / (k : ℝ) ^ 2 := by
      have hpos : (0 : ℝ) < k := by exact_mod_cast hk
      have hsum : (∑ p ∈ S k, (1 : ℝ) / p) ≤ (C : ℝ) / (k : ℝ) ^ 2 := calc
        _ ≤ ∑ _p ∈ S k, (1 : ℝ) / (k : ℝ) ^ 4 := by
          apply Finset.sum_le_sum
          intro p hp
          apply one_div_le_one_div_of_le (pow_pos hpos 4)
          exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
        _ = ((S k).card : ℝ) * (1 / (k : ℝ) ^ 4) := by simp [nsmul_eq_mul]
        _ ≤ ((C : ℝ) * (k : ℝ) ^ 2) * (1 / (k : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast bound k hk) (by positivity)
        _ = _ := by field_simp [hpos.ne'] <;> ring
      have heq : F k + (∑ p ∈ S k, (1 : ℝ) / p) = F (k + 1) := by
        dsimp only [F, S]
        rw [Finset.sum_filter]
        have hle : k ^ 4 ≤ (k + 1) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ k) _
        first | exact Finset.sum_range_add_sum_Ico f hle | exact Finset.sum_range_add_sum_Ico (f := f) hle
      linarith only [hsum, heq]
    have hs : Summable (fun i : ℕ => (1 : ℝ) / (i : ℝ) ^ 2) := by
      first | exact Real.summable_one_div_nat_pow.mpr (by norm_num)
    have hF (j : ℕ) :
        F (j + 1) ≤ (C : ℝ) * ∑ i ∈ Finset.range (j + 1), (1 : ℝ) / (i : ℝ) ^ 2 := by
      induction j with
      | zero => simp [F, f]
      | succ j ih =>
        rw [Finset.sum_range_succ (fun i : ℕ => (1 : ℝ) / (i : ℝ) ^ 2) (j + 1), mul_add]
        have hnext := (step (j + 1) (Nat.succ_pos j)).trans
          (add_le_add ih (le_refl ((C : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2)))
        simpa only [div_eq_mul_inv, one_mul] using hnext
    have bounded (m : ℕ) : (∑ p ∈ Finset.range m, f p) ≤
        (C : ℝ) * ∑' i : ℕ, (1 : ℝ) / (i : ℝ) ^ 2 := calc
      _ ≤ F (m + 1) := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (selfBound m)) (fun i _ _ => hf i)
      _ ≤ _ := (hF m).trans (mul_le_mul_of_nonneg_left
        (hs.sum_le_tsum _ (fun _ _ => by positivity)) (by positivity))
    have sf : Summable f := by first | exact summable_of_sum_range_le hf bounded
    have sp : Summable (fun p : Nat.Primes => (1 : ℝ) / (p : ℕ)) := by
      have sc : Summable (f ∘ (fun p : Nat.Primes => (p : ℕ))) := sf.comp_injective Subtype.val_injective
      have e (p : Nat.Primes) : f (p : ℕ) = (1 : ℝ) / (p : ℕ) := if_pos p.property
      simpa only [Function.comp_def, e] using sc
    first
    | exact Nat.Primes.not_summable_one_div sp
    | exact not_summable_one_div_on_primes sf
    | exact not_summable_one_div_on_primes sp
    | apply Nat.Primes.not_summable_one_div
      simpa only [one_div] using sp
  intro ε he
  refine Filter.frequently_atTop.2 fun N => ?_
  obtain ⟨K, hK⟩ := exists_nat_gt (45 / ε)
  obtain ⟨k, hk, hmany⟩ := rich (K + N + 1)
  have hk₁ : 0 < k := by omega
  let d := k ^ 2
  let v := k ^ 4
  let n := (k + 1) ^ 4
  have hd : 0 < d := pow_pos hk₁ _
  have hdd : d * d = v := by dsimp [d, v] <;> ring
  have hdv : d ≤ v := by
    simpa only [Nat.mul_one, hdd] using Nat.mul_le_mul_left d (show 1 ≤ d from hd)
  have hn : n ≤ 16 * d * d := calc
    (k + 1) ^ 4 ≤ (2 * k) ^ 4 := Nat.pow_le_pow_left (by omega) _
    _ = _ := by dsimp [d] <;> ring
  have data (p : ↥(S k)) : v ≤ p.val ∧ p.val < n ∧ p.val.Prime := by
    obtain ⟨hm, hp⟩ := Finset.mem_filter.mp p.property
    exact ⟨(Finset.mem_Ico.mp hm).1, (Finset.mem_Ico.mp hm).2, hp⟩
  -- Align the two possible multiples at Z - (p % d) and Z + d * (p / d).
  have lower : 3 * v ≤ h n := by
    by_contra! hsmall
    have hp (q : ℕ) (hq : q ∈ S k) : q.Prime := (Finset.mem_filter.mp hq).2
    obtain ⟨t, ht⟩ := crt (S k) (fun q => q % d) hp
    let D := ∏ q ∈ S k, q
    have hD : 0 < D := Finset.prod_pos fun q hq => (hp q hq).pos
    let Z := t + D * (v + 1)
    have hZ : v < Z := by
      have hh := Nat.mul_le_mul_right (v + 1) (show 1 ≤ D from hD)
      simp only [Nat.one_mul] at hh
      dsimp [Z]
      omega
    let m := Z - v
    have hmZ : m + v = Z := Nat.sub_add_cancel hZ.le
    obtain ⟨a, ha, H⟩ := works n m (by dsimp [m]; omega)
    choose idx hidx using (fun p : ↥(S k) => primeIndex (data p).2.2 (data p).2.1.le)
    let U := (Finset.range d).image (fun r => Z - r)
    let V := (Finset.range (16 * d)).image (fun j => Z + d * j)
    have mem (p : ↥(S k)) : a (idx p) ∈ U ∪ V := by
      obtain ⟨hlo, hhi, hdiv⟩ := H (idx p)
      rw [hidx p] at hdiv
      obtain ⟨b, hb⟩ := hdiv
      have hvp := (data p).1
      have hr := Nat.mod_lt p.val hd
      have hrp := hr.trans_le (hdv.trans hvp)
      have hpD : p.val ∣ D := Finset.dvd_prod_of_mem (fun q : ℕ => q) p.property
      have hpD' : p.val ∣ D * (v + 1) := hpD.trans ⟨_, rfl⟩
      have hzmod : Z % p.val = p.val % d := calc
        _ = t % p.val := by simp [Z, Nat.add_mod, Nat.mod_eq_zero_of_dvd hpD']
        _ = _ := by simpa only [Nat.ModEq, Nat.mod_eq_of_lt hrp] using ht p.val p.property
      have hzq := Nat.mod_add_div Z p.val
      rw [hzmod] at hzq
      have hqr := Nat.mod_add_div p.val d
      have hqd : d ≤ p.val / d := (Nat.le_div_iff_mul_le hd).2 (by simpa only [hdd] using hvp)
      have hg : v ≤ d * (p.val / d) := by simpa only [hdd] using Nat.mul_le_mul_left d hqd
      have hj : p.val / d < 16 * d := (Nat.div_lt_iff_lt_mul hd).2 ((data p).2.1.trans_le hn)
      have cases' : b = Z / p.val ∨ b = Z / p.val + 1 := by
        by_contra! hne
        rcases le_or_gt b (Z / p.val) with h | h
        · have hh := Nat.mul_le_mul_left p.val (show b + 1 ≤ Z / p.val by omega)
          simp only [Nat.mul_add, Nat.mul_one] at hh
          omega
        · have hh := Nat.mul_le_mul_left p.val (show Z / p.val + 2 ≤ b by omega)
          rw [Nat.mul_add] at hh
          omega
      rcases cases' with h | h
      · apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr hr, by rw [hb, h]; omega⟩
      · apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr hj, by rw [hb, h, Nat.mul_add, Nat.mul_one]; omega⟩
    let b (p : ↥(S k)) : ↥(U ∪ V) := ⟨a (idx p), mem p⟩
    have inj : Function.Injective b := by
      intro p q heq
      have e : a (idx p) = a (idx q) := congrArg Subtype.val heq
      have e' := congrArg (fun i : Fin (Nat.primeCounting n) => Nat.nth Nat.Prime i.val) (ha e)
      exact Subtype.ext ((hidx p).symm.trans (e'.trans (hidx q)))
    have hc : (S k).card ≤ (U ∪ V).card := by simpa using Fintype.card_le_of_injective b inj
    have hcap : (U ∪ V).card ≤ 17 * d := calc
      _ ≤ U.card + V.card := Finset.card_union_le _ _
      _ ≤ (Finset.range d).card + (Finset.range (16 * d)).card :=
        add_le_add Finset.card_image_le Finset.card_image_le
      _ = _ := by simp <;> omega
    exact (not_lt_of_ge (hc.trans hcap)) hmany
  refine ⟨n, (show N ≤ k by omega).trans (selfBound k), ?_⟩
  have h₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk₁
  have h₀ : (0 : ℝ) ≤ k := by positivity
  have h₂ : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_left h₁ h₀]
  have h₃ : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith only [mul_le_mul_of_nonneg_left h₂ h₀]
  have hε : (45 : ℝ) ≤ ε * k := by
    have hKk : (K : ℝ) ≤ k := by exact_mod_cast (show K ≤ k by omega)
    simpa only [mul_comm] using ((div_lt_iff₀ he).mp (hK.trans_le hKk)).le
  have h₄ : ε * (k : ℝ) ^ 4 ≤ ε * ((k : ℝ) + 1) ^ 4 := by gcongr <;> linarith only [he, h₀]
  calc
    (3 - ε) * (n : ℝ) ≤ 3 * (v : ℝ) := by
      simp only [n, v, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      nlinarith only [h₁, h₂, h₃, h₄, mul_le_mul_of_nonneg_right hε (show 0 ≤ (k : ℝ) ^ 3 by positivity)]
    _ ≤ (h n : ℝ) := by exact_mod_cast lower

end Erdos860
