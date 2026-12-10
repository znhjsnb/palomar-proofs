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

public import Mathlib

/-!
# Erdős Problem 1100

*References:*
- [erdosproblems.com/1100](https://www.erdosproblems.com/1100)
- [ErHa78] Erdős, P. and Hall, R. R., *On some unconventional problems on the divisors of
  integers*. J. Austral. Math. Soc. Ser. A 25 (1978), 479-485.
  [PDF](https://www.renyi.hu/~p_erdos/1978-26.pdf)
- [Er81h] Erdős, P., *Some problems and results on additive and multiplicative number theory*.
  Analytic number theory (Philadelphia, Pa., 1980) (1981), 171-182.
  [PDF](https://www.renyi.hu/~p_erdos/1981-33.pdf)
- [ErTe89] Erdős, P. and Tenenbaum, G., *Sur les fonctions arithmétiques liées aux diviseurs
  consécutifs*. J. Number Theory 31 (1989), 285-311.
  [PDF](https://www.renyi.hu/~p_erdos/1989-37.pdf)

The function $\tau_\perp(n)$ is called $\tau_r(n)$ in [Er81h] and $f(n)$ in [ErHa78] and [ErTe89].
-/

@[expose] public section

open Filter Asymptotics
open scoped ArithmeticFunction.omega

namespace Erdos1100

/-- $\tau_\perp(n)$ is the number of indices $i$ such that the divisors $d_i<d_{i+1}$ of $n$ that
are consecutive in increasing order are coprime. As in `Erdos1099`, `Nat.nth (· ∣ n) i` is the
$(i+1)$-th smallest divisor of `n` (counting from $0$), and `i` runs over the $\tau(n)-1$ pairs of
consecutive divisors. For $n = 0$ and $n = 1$ there are no such pairs and the value is $0$. -/

noncomputable def tauPerp (n : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin (n.divisors.card - 1) ↦
    Nat.Coprime (Nat.nth (· ∣ n) i) (Nat.nth (· ∣ n) ((i : ℕ) + 1))).card

/-- $g(k)$ is the maximum of $\tau_\perp(n)$ over the squarefree $n$ with $\omega(n)=k$. The set of
values is nonempty (take $n$ a product of $k$ distinct primes) and bounded by $2^k$, because
$\tau_\perp(n)<\tau(n)=2^k$, so `sSup` is a true maximum. -/
noncomputable def g (k : ℕ) : ℕ :=
  sSup {t : ℕ | ∃ n : ℕ, Squarefree n ∧ ω n = k ∧ tauPerp n = t}

/--
It is trivial that $\tau_\perp(n)\geq \omega(n)$ [ErHa78, p. 480], [ErTe89, (1.9), p. 288]: each
prime divisor of $n$ is the larger member of a coprime pair of consecutive divisors.
-/
theorem erdos_1100.variants.omega_le : ∀ n : ℕ, 0 < n → ω n ≤ tauPerp n := by
  intro n hn
  have hf : (Set.ofPred (· ∣ n)).Finite :=
    (Set.finite_Iic n).subset fun d hd => Nat.le_of_dvd hn hd
  have hcard : hf.toFinset.card = n.divisors.card := by
    congr 1
    ext d
    simp [hn.ne']
  have hω : ω n = n.primeFactors.card := by
    rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset]
    rfl
  rw [hω]
  -- Each prime factor `p` is the upper member of a coprime pair of consecutive divisors: the
  -- divisor just below `p` is smaller than `p`, hence coprime to it.
  let S := Finset.univ.filter fun i : Fin (n.divisors.card - 1) ↦
    Nat.Coprime (Nat.nth (· ∣ n) i) (Nat.nth (· ∣ n) ((i : ℕ) + 1))
  have hsub : n.primeFactors ⊆
      S.image fun i : Fin (n.divisors.card - 1) => Nat.nth (· ∣ n) ((i : ℕ) + 1) := by
    intro p hp
    obtain ⟨hpp, hpn, -⟩ := Nat.mem_primeFactors.mp hp
    set j := Nat.count (· ∣ n) p with hj
    have h1 : 1 ≤ j := by
      have := Nat.count_strict_mono (p := (· ∣ n)) (one_dvd n) hpp.one_lt
      omega
    have hlt : j < hf.toFinset.card := Nat.count_lt_card hf hpn
    have hnth : Nat.nth (· ∣ n) (j - 1 + 1) = p := by
      rw [Nat.sub_add_cancel h1, hj, Nat.nth_count (p := (· ∣ n)) hpn]
    have hbelow : Nat.nth (· ∣ n) (j - 1) < p := by
      have := Nat.nth_lt_nth_of_lt_card hf (Nat.sub_lt h1 one_pos) hlt
      rwa [hj, Nat.nth_count (p := (· ∣ n)) hpn, ← hj] at this
    have hdvd : Nat.nth (· ∣ n) (j - 1) ∣ n := Nat.nth_mem_of_lt_card hf (by omega)
    have hpos : 0 < Nat.nth (· ∣ n) (j - 1) := Nat.pos_of_dvd_of_pos hdvd hn
    refine Finset.mem_image.mpr ⟨⟨j - 1, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hnth⟩
    show Nat.Coprime (Nat.nth (· ∣ n) (j - 1)) (Nat.nth (· ∣ n) (j - 1 + 1))
    rw [hnth]
    exact ((Nat.Prime.coprime_iff_not_dvd hpp).mpr (Nat.not_dvd_of_pos_of_lt hpos hbelow)).symm
  calc n.primeFactors.card
      ≤ (S.image fun i : Fin (n.divisors.card - 1) => Nat.nth (· ∣ n) ((i : ℕ) + 1)).card :=
        Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le
    _ = tauPerp n := rfl

/--
Erdős and Hall [ErHa78, Theorem 1, p. 480] prove, for all $\epsilon>0$ and sufficiently large $x$,
$$\max_{n<x} \tau_\perp(n) > \exp((\log\log x)^{2-\epsilon}).$$
We write the maximum as: some $n<x$ has $\tau_\perp(n)$ above the bound.
-/
theorem erdos_1100.variants.erdos_hall : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    ∃ n : ℕ, (n : ℝ) < x ∧ Real.exp (Real.log (Real.log x) ^ (2 - ε)) < (tauPerp n : ℝ) := by
  classical
  have choose_lb (b j : ℕ) : ∀ z : ℕ, b ^ j ≤ (b * j + z).choose j := by
    induction j with
    | zero => simp
    | succ j ih =>
      intro z
      have h (v : ℕ) : b ^ j * v ≤ (b * j + z + v).choose (j + 1) := by
        induction v with
        | zero => simp
        | succ v hv =>
          rw [Nat.mul_succ, Nat.add_succ, Nat.choose_succ_succ]
          have hbase := ih (z + v)
          rw [← Nat.add_assoc] at hbase
          simpa only [Nat.succ_eq_add_one, Nat.add_comm] using (add_le_add hv hbase)
      simpa only [pow_succ, Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        using h b
  have factors (p : ℕ) (hp : p.Prime) (s : Finset ℕ) (hs : ∀ q ∈ s, Nat.Prime q) :
      p ∣ (∏ q ∈ s, q) ↔ p ∈ s := by
    induction s using Finset.induction_on with
    | empty => simp [hp.ne_one]
    | @insert q s hq ih =>
      have hq' := hs q (Finset.mem_insert_self _ _)
      have ht (r : ℕ) (hr : r ∈ s) := hs r (Finset.mem_insert_of_mem hr)
      rw [Finset.prod_insert hq, hp.dvd_mul, Nat.dvd_prime hq', ih ht, Finset.mem_insert]
      simp [hp.ne_one]
  have gaps (n R j : ℕ) (hf : (Set.ofPred (· ∣ n)).Finite) (hn : 0 < n)
      (hj : j < hf.toFinset.card) (hr : ∀ p : ℕ, p.Prime → p ∣ n → R ≤ p) :
      j * R ≤ Nat.nth (· ∣ n) j + tauPerp n * R := by
    let d := Nat.nth (· ∣ n)
    let c (i : ℕ) := Nat.Coprime (d i) (d (i + 1))
    have hcard : hf.toFinset.card = n.divisors.card := by
      congr 1
      ext u
      simp [hn.ne']
    have h (i : ℕ) (hi : i < hf.toFinset.card) :
        i * R ≤ d i + ((Finset.range i).filter c).card * R := by
      induction i with
      | zero => simp
      | succ i ih =>
        have hprev := ih (show i < hf.toFinset.card by omega)
        have hlt : d i < d (i + 1) := Nat.nth_lt_nth_of_lt_card hf (by omega) hi
        have hrange : Finset.range (i + 1) = insert i (Finset.range i) := by
          ext t
          simp only [Finset.mem_range, Finset.mem_insert]
          omega
        change (i + 1) * R ≤ d (i + 1) + ((Finset.range (i + 1)).filter c).card * R
        by_cases hc : c i
        · have hmiss : i ∉ (Finset.range i).filter c := by
            intro hmem
            exact (Nat.lt_irrefl i) (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1)
          have hcount : ((Finset.range (i + 1)).filter c).card =
              ((Finset.range i).filter c).card + 1 := by
            rw [hrange]
            simp [Finset.filter_insert, hc, hmiss]
          simp only [hcount, Nat.add_mul, one_mul]
          omega
        · obtain ⟨p, hp, hg⟩ := Nat.exists_prime_and_dvd
            (show Nat.gcd (d i) (d (i + 1)) ≠ 1 from hc)
          have ha := dvd_trans hg (Nat.gcd_dvd_left (d i) (d (i + 1)))
          have hb := dvd_trans hg (Nat.gcd_dvd_right (d i) (d (i + 1)))
          have hR := hr p hp (dvd_trans hb (Nat.nth_mem_of_lt_card hf hi))
          have := Nat.le_of_dvd (show 0 < d (i + 1) - d i by omega) (Nat.dvd_sub hb ha)
          have hcount : ((Finset.range (i + 1)).filter c).card =
              ((Finset.range i).filter c).card := by
            rw [hrange]
            simp [Finset.filter_insert, hc]
          simp only [hcount, Nat.add_mul, one_mul]
          omega
    let G := Finset.univ.filter fun i : Fin (n.divisors.card - 1) => c i
    have hc : ((Finset.range j).filter c).card ≤ G.card := calc
      _ ≤ (G.image Fin.val).card := Finset.card_le_card (by
        intro i hi
        obtain ⟨hij, hci⟩ := Finset.mem_filter.mp hi
        have := Finset.mem_range.mp hij
        exact Finset.mem_image.mpr ⟨⟨i, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩, rfl⟩)
      _ ≤ _ := Finset.card_image_le
    exact (h j hj).trans (Nat.add_le_add_left (Nat.mul_le_mul_right R hc) _)
  have build (k : ℕ) (hk : 16 ≤ k) :
      ∃ n : ℕ, n ≤ 2 ^ (2 * k ^ (8 * k + 4)) ∧ k ^ (k ^ 2) ≤ tauPerp n := by
    let B := k ^ (8 * k)
    let A := B * k ^ 4
    let b := (2 * A).choose A
    let P := b.primeFactors
    let S := P.filter (B ≤ ·)
    let n := ∏ p ∈ S, p
    have hk0 : 0 < k := by omega
    have hB : 0 < B := pow_pos hk0 _
    have hA : 0 < A := Nat.mul_pos hB (pow_pos hk0 _)
    have hb₂ : 2 ^ A ≤ b := by simpa [b] using choose_lb 2 A 0
    have hb : b ≠ 0 := by
      exact (lt_of_lt_of_le (by positivity : 0 < 2 ^ A) hb₂).ne'
    have hprod : (∏ p ∈ P, p ^ b.factorization p) = b := by
      simpa only [P] using (Nat.prod_primeFactors_pow_factorization hb).symm
    have primeP (p : ℕ) (hp : p ∈ P) : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have primeS (p : ℕ) (hp : p ∈ S) := primeP p (Finset.mem_filter.mp hp).1
    have pw (p : ℕ) (hp : p ∈ P) :
        p ≤ p ^ b.factorization p ∧ p ^ b.factorization p ≤ 2 * A := by
      have pp := primeP p hp
      have hp₁ := pp.one_lt
      have hv : b.factorization p ≠ 0 := Finsupp.mem_support_iff.mp
        (show p ∈ b.factorization.support by simpa [P] using hp)
      constructor
      · simpa using Nat.pow_le_pow_right pp.pos (show 1 ≤ b.factorization p by omega)
      · apply le_trans (b := p ^ Nat.log p (2 * A))
        · apply Nat.pow_le_pow_right pp.pos
          dsimp only [b]
          apply Nat.factorization_choose_le_log <;> grind
        · apply Nat.pow_log_le_self <;> omega
    let E := 1 + k * (8 * k + 4)
    have hm : 2 * A ≤ 2 ^ E := calc
      2 * A = 2 * k ^ (8 * k + 4) := by simp [A, B, pow_add]
      _ ≤ 2 * (2 ^ k) ^ (8 * k + 4) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by apply le_of_lt; apply Nat.lt_two_pow_self) _)
      _ = 2 ^ E := by simp [E, pow_add, pow_mul]
    have he : A ≤ E * P.card := by
      have h : 2 ^ A ≤ 2 ^ (E * P.card) := calc
        _ ≤ b := hb₂
        _ = _ := hprod.symm
        _ ≤ ∏ _p ∈ P, (2 * A) := Finset.prod_le_prod' fun p hp => (pw p hp).2
        _ = (2 * A) ^ P.card := by simp
        _ ≤ (2 ^ E) ^ P.card := Nat.pow_le_pow_left hm _
        _ = _ := (pow_mul _ _ _).symm
      by_contra! hh
      exact (not_lt_of_ge h) (Nat.pow_lt_pow_right (by decide) hh)
    have hlarge : (k + 1) * B ≤ P.card := by
      have h₁ : E * (k + 1) < k ^ 4 := by
        dsimp [E]
        obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hk
        rw [hz]
        ring_nf <;> omega
      have h₂ : E * ((k + 1) * B) < A := by
        simpa only [A, ← Nat.mul_assoc, Nat.mul_comm B (k ^ 4)] using
          Nat.mul_lt_mul_of_pos_right h₁ hB
      by_contra! hh
      exact (not_lt_of_ge he) ((Nat.mul_le_mul_left E hh.le).trans_lt h₂)
    have cover : P ⊆ S ∪ Finset.range B := by
      intro p hp
      by_cases h : B ≤ p
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_range.mpr (lt_of_not_ge h))
    have hsize : B * k ≤ S.card := by
      have h := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
      simp only [Finset.card_range] at h
      rw [Nat.add_mul, one_mul, Nat.mul_comm k B] at hlarge
      omega
    have hn : 0 < n := Finset.prod_pos fun p hp => (primeS p hp).pos
    have hnle : n ≤ b := calc
      n = ∏ p ∈ P, (if B ≤ p then p else 1) := by simp only [n, S, Finset.prod_filter]
      _ ≤ ∏ p ∈ P, p ^ b.factorization p := by
        apply Finset.prod_le_prod'
        intro p hp
        split_ifs
        · exact (pw p hp).1
        · exact (primeP p hp).one_lt.le.trans (pw p hp).1
      _ = b := hprod
    refine ⟨n, ?_, ?_⟩
    · have h : ((Finset.range (2 * A)).powersetCard A).card ≤
          (Finset.range (2 * A)).powerset.card := Finset.card_le_card fun T hT =>
            Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hT).1
      have hu : b ≤ 2 ^ (2 * A) := by simpa [b] using h
      simpa only [A, B, pow_add] using hnle.trans hu
    · let F := S.powersetCard k
      let v (T : Finset ℕ) := ∏ p ∈ T, p
      let rank (T : Finset ℕ) := Nat.count (· ∣ n) (v T)
      have sub {T : Finset ℕ} (hT : T ∈ F) : T ⊆ S := (Finset.mem_powersetCard.mp hT).1
      have hd {T : Finset ℕ} (hT : T ∈ F) : v T ∣ n := by
        dsimp only [v, n]
        apply Finset.prod_dvd_prod_of_subset
        exact sub hT
      have incl {T W : Finset ℕ} (hT : T ∈ F) (hW : W ∈ F) (h : v T = v W) : T ⊆ W := by
        intro p hp
        have pp := primeS p (sub hT hp)
        apply (factors p pp W fun q hq => primeS q (sub hW hq)).mp
        change p ∣ v W
        rw [← h]
        exact (factors p pp T fun q hq => primeS q (sub hT hq)).mpr hp
      have hinj : Set.InjOn rank (↑F : Set (Finset ℕ)) := by
        intro T hT W hW h
        have hv : v T = v W := by
          simpa only [rank, Nat.nth_count (p := (· ∣ n)) (hd hT),
            Nat.nth_count (p := (· ∣ n)) (hd hW)] using congrArg (Nat.nth (· ∣ n)) h
        exact le_antisymm (incl hT hW hv) (incl hW hT hv.symm)
      have hF : B ^ k ≤ F.card := by
        obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hsize
        rw [show F.card = S.card.choose k by simp [F], hz]
        exact choose_lb B k z
      have hex : ∃ T ∈ F, B ^ k ≤ rank T + 1 := by
        by_contra! hall
        have h : F.card ≤ (Finset.range (B ^ k - 1)).card := by
          refine Finset.card_le_card_of_injOn rank ?_ hinj
          intro T hT
          have := hall T hT
          exact Finset.mem_range.mpr (by omega)
        simp only [Finset.card_range] at h
        have := pow_pos hB k
        omega
      obtain ⟨T, hT, hj⟩ := hex
      have hf : (Set.ofPred (· ∣ n)).Finite :=
        (Set.finite_Iic n).subset fun u hu => Nat.le_of_dvd hn hu
      have hg := gaps n B (rank T) hf hn (Nat.count_lt_card hf (hd hT))
        (fun p pp hpn => (Finset.mem_filter.mp ((factors p pp S primeS).mp hpn)).2)
      rw [show Nat.nth (· ∣ n) (rank T) = v T from Nat.nth_count (p := (· ∣ n)) (hd hT)] at hg
      have hv : v T ≤ (2 * A) ^ k := calc
        _ ≤ ∏ _p ∈ T, (2 * A) := Finset.prod_le_prod' fun p hp => by
          have h := pw p (Finset.mem_filter.mp (sub hT hp)).1
          exact h.1.trans h.2
        _ = _ := by simp [(Finset.mem_powersetCard.mp hT).2]
      have hk₅ : 2 * k ^ 4 ≤ k ^ 5 := by
        rw [pow_succ k 4, mul_comm (k ^ 4) k]
        exact Nat.mul_le_mul_right _ (by omega)
      have hR : 2 * (2 * k ^ 4) ^ k ≤ B := calc
        _ ≤ k * (k ^ 5) ^ k := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hk₅ k)
        _ = k ^ (5 * k + 1) := by rw [pow_succ k (5 * k), pow_mul k 5 k]; ac_rfl
        _ ≤ B := Nat.pow_le_pow_right hk0 (by omega : 5 * k + 1 ≤ 8 * k)
      have hU : 2 * (2 * A) ^ k ≤ B ^ k * B := by
        rw [show 2 * A = B * (2 * k ^ 4) by dsimp [A]; ring, mul_pow]
        simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using
          Nat.mul_le_mul_left (B ^ k) hR
      have hL : 2 * k ^ (k ^ 2) < B ^ k := calc
        _ < k * k ^ (k ^ 2) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
        _ = k ^ (k ^ 2 + 1) := by rw [pow_succ k (k ^ 2)]; ac_rfl
        _ ≤ B ^ k := by
          change k ^ (k ^ 2 + 1) ≤ (k ^ (8 * k)) ^ k
          rw [← pow_mul]
          apply Nat.pow_le_pow_right hk0
          nlinarith only [show 1 ≤ k ^ 2 from Nat.succ_le_of_lt (pow_pos hk0 2)]
      by_contra! hbad
      nlinarith only [hg, hv, hU, Nat.mul_le_mul_right B hj, Nat.mul_lt_mul_of_pos_right hL hB,
        Nat.mul_le_mul_right B (show tauPerp n + 1 ≤ k ^ (k ^ 2) from hbad)]
  intro ε hε
  let a := min ε 1 / 4
  let s := 1 - a
  have ha : 0 < a := div_pos (lt_min hε zero_lt_one) (by norm_num)
  have ha₁ : a ≤ 1 / 4 := by dsimp [a]; linarith [min_le_right ε (1 : ℝ)]
  have haε : 4 * a ≤ ε := by dsimp [a]; linarith [min_le_left ε (1 : ℝ)]
  have hs : 0 < s := by dsimp [s]; linarith
  have grow (t C : ℝ) (ht : 0 < t) : ∀ᶠ y : ℝ in atTop, C < y ^ t := by
    filter_upwards [eventually_gt_atTop (Real.exp (C / t))] with y hy
    have hy₀ := (Real.exp_pos _).trans hy
    have h := (Real.lt_log_iff_exp_lt hy₀).mpr hy
    rw [Real.rpow_def_of_pos hy₀]
    linarith [(div_lt_iff₀ ht).mp h, Real.add_one_le_exp (Real.log y * t)]
  have small : ∀ᶠ y : ℝ in atTop, 13 * Real.log y < y ^ a := by
    filter_upwards [grow (a / 2) (26 / a) (by positivity), eventually_ge_atTop (1 : ℝ)] with y h hy
    have hy₀ := zero_lt_one.trans_le hy
    have h₁ : Real.log y * (a / 2) + 1 ≤ y ^ (a / 2) := by
      rw [Real.rpow_def_of_pos hy₀]
      exact Real.add_one_le_exp _
    calc
      13 * Real.log y ≤ (26 / a) * y ^ (a / 2) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ha]
        nlinarith only [h₁]
      _ < y ^ (a / 2) * y ^ (a / 2) := mul_lt_mul_of_pos_right h (Real.rpow_pos_of_pos hy₀ _)
      _ = y ^ a := by rw [← Real.rpow_add hy₀, show a / 2 + a / 2 = a by ring]
  have hY : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (1 : ℝ), hY.eventually_ge_atTop 1,
    hY.eventually (grow s (32 + 2 * Real.exp 1) hs),
    hY.eventually (grow (2 * a) 4 (by positivity)), hY.eventually small] with x hx hy₁ hK h₄ hsmall
  let y := Real.log (Real.log x)
  change 1 ≤ y at hy₁
  change 32 + 2 * Real.exp 1 < y ^ s at hK
  change 4 < y ^ (2 * a) at h₄
  change 13 * Real.log y < y ^ a at hsmall
  have hy₀ := zero_lt_one.trans_le hy₁
  have hys := Real.rpow_pos_of_pos hy₀ s
  let k := ⌊y ^ s⌋₊
  have hklo : (k : ℝ) ≤ y ^ s := Nat.floor_le hys.le
  have hkhi : y ^ s < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk : (16 : ℝ) ≤ k := by linarith [Real.exp_pos 1]
  have hk₀ : 0 < (k : ℝ) := by linarith
  have hlog : 1 ≤ Real.log k := (Real.le_log_iff_exp_le hk₀).mpr (by linarith [Real.exp_pos 1])
  obtain ⟨n, hn, ht⟩ := build k (by exact_mod_cast hk)
  have npow (z : ℝ) (hz : 0 < z) (m : ℕ) :
      z ^ m = Real.exp ((m : ℝ) * Real.log z) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hz, mul_comm]
  refine ⟨n, ?_, ?_⟩
  · have hsy : y ^ s ≤ y := by
      simpa using Real.rpow_le_rpow_of_exponent_le hy₁ (show s ≤ 1 by dsimp [s]; linarith)
    have hbudget : (8 * (k : ℝ) + 5) * Real.log k < y := calc
      _ ≤ (13 * y ^ s) * Real.log y := mul_le_mul (by linarith)
        (Real.log_le_log hk₀ (hklo.trans hsy)) (by linarith) (by positivity)
      _ = y ^ s * (13 * Real.log y) := by ring
      _ < y ^ s * y ^ a := mul_lt_mul_of_pos_left hsmall hys
      _ = y := by rw [← Real.rpow_add hy₀, show s + a = 1 by dsimp [s]; ring, Real.rpow_one]
    have hkpow : (k : ℝ) ^ (8 * k + 5) < Real.exp y := by
      rw [npow _ hk₀]
      apply Real.exp_lt_exp.mpr
      push_cast
      exact hbudget
    have hc : ((2 * k ^ (8 * k + 4) : ℕ) : ℝ) ≤ (k : ℝ) ^ (8 * k + 5) := by
      push_cast
      rw [pow_succ (k : ℝ) (8 * k + 4)]
      nlinarith only [mul_nonneg (show 0 ≤ (k : ℝ) - 2 by linarith)
        (show 0 ≤ (k : ℝ) ^ (8 * k + 4) by positivity)]
    have h₂ : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      (n : ℝ) ≤ (2 : ℝ) ^ (2 * k ^ (8 * k + 4)) := by exact_mod_cast hn
      _ = Real.exp (((2 * k ^ (8 * k + 4) : ℕ) : ℝ) * Real.log 2) := npow _ (by norm_num) _
      _ < Real.exp (Real.exp y) := by
        apply Real.exp_lt_exp.mpr
        calc
          _ ≤ ((2 * k ^ (8 * k + 4) : ℕ) : ℝ) := mul_le_of_le_one_right (by positivity) h₂
          _ < _ := hc.trans_lt hkpow
      _ = x := by dsimp [y]; rw [Real.exp_log (Real.log_pos hx), Real.exp_log (by linarith : 0 < x)]
  · have hsq : y ^ (2 - 4 * a) * y ^ (2 * a) = (y ^ s) ^ 2 := by
      rw [← Real.rpow_add hy₀, show 2 - 4 * a + 2 * a = s * 2 by dsimp [s]; ring,
        Real.rpow_mul hy₀.le, Real.rpow_two]
    have h := mul_lt_mul_of_pos_left h₄ (Real.rpow_pos_of_pos hy₀ (2 - 4 * a))
    rw [hsq] at h
    have hhalf : y ^ s ≤ 2 * (k : ℝ) := by linarith
    have hlt : y ^ (2 - ε) < (k : ℝ) ^ 2 := by
      have hε' := Real.rpow_le_rpow_of_exponent_le hy₁ (show 2 - ε ≤ 2 - 4 * a by linarith)
      nlinarith only [hε', h, mul_nonneg (sub_nonneg.mpr hhalf)
        (show 0 ≤ 2 * (k : ℝ) + y ^ s by positivity)]
    calc
      Real.exp (y ^ (2 - ε)) < Real.exp ((k : ℝ) ^ 2) := Real.exp_lt_exp.mpr hlt
      _ ≤ Real.exp (((k ^ 2 : ℕ) : ℝ) * Real.log k) := by
        apply Real.exp_le_exp.mpr
        push_cast
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog (sq_nonneg (k : ℝ))
      _ = (k : ℝ) ^ (k ^ 2) := (npow _ hk₀ _).symm
      _ ≤ (tauPerp n : ℝ) := by exact_mod_cast ht

/--
Erdős and Tenenbaum [ErTe89, Theorem 4, p. 289] improved this considerably: for $x\geq 3$,
$$\max_{n\leq x}\tau_\perp(n)\geq \exp\Bigl(\bigl((\log 2)^2+o(1)\bigr)
\frac{\log x}{(\log\log x)^2}\Bigr).$$
We write $o(1)$ as an arbitrarily small $\delta>0$ and the maximum as: some $n\leq x$ has
$\tau_\perp(n)$ above the bound.
-/
theorem erdos_1100.variants.erdos_tenenbaum_max : ∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ in atTop,
    ∃ n : ℕ, (n : ℝ) ≤ x ∧
      Real.exp (((Real.log 2) ^ 2 - δ) * Real.log x / (Real.log (Real.log x)) ^ 2) ≤
        (tauPerp n : ℝ) := by
  classical
  let D (n t : ℕ) := n.divisors.filter (· ≤ t)
  let nextDiv (n i : ℕ) := Nat.nth (· ∣ n) (i + 1)
  let starts (n : ℕ) : Finset ℕ :=
    (Finset.range (n.divisors.card - 1)).filter fun i =>
      Nat.Coprime (Nat.nth (· ∣ n) i) (nextDiv n i)
  let U (n : ℕ) : Finset ℕ := (starts n).image (nextDiv n)
  have hU (n : ℕ) : (U n).card ≤ tauPerp n := by
    have himage : ((starts n).image (nextDiv n)).card ≤ (starts n).card :=
      Finset.card_image_le
    refine himage.trans ?_
    by_cases hn : n = 0
    · subst n
      simp [starts]
    let bounded (i : ↥(starts n)) : Fin (n.divisors.card - 1) :=
      ⟨i.val, Finset.mem_range.mp (Finset.mem_filter.mp i.property).1⟩
    have divPred : (fun d : ℕ => d ∈ n.divisors) = (fun d : ℕ => d ∣ n) := by
      funext d
      simp [Nat.mem_divisors, hn]
    have hcard : (starts n).attach.card ≤ tauPerp n := by
      unfold tauPerp
      refine Finset.card_le_card_of_injOn ?index ?_ ?_
      case index => exact fun i => bounded i
      · intro i _
        have hlt : (i : ℕ) < n.divisors.card - 1 := (bounded i).isLt
        have hc : Nat.Coprime (Nat.nth (· ∣ n) (i : ℕ)) (nextDiv n i) :=
          (Finset.mem_filter.mp i.property).2
        simp [bounded, nextDiv, divPred, Finset.mem_filter, Nat.mem_divisors, hn,
          Nat.Coprime, Nat.gcd_comm] at hc ⊢ <;> omega
      · intro i _ j _ hij
        apply Subtype.ext
        simpa only [bounded, Fin.ext_iff] using hij
    simpa only [Finset.card_attach] using hcard
  have good {m a b : ℕ} (hm : 0 < m) (ha : a ∣ m) (hb : b ∣ m) (hab : a < b)
      (gap : ∀ c, c ∣ m → a < c → c < b → False) (hc : a.Coprime b) : b ∈ U m := by
    have hf : (Set.ofPred (· ∣ m)).Finite :=
      (Set.finite_Iic m).subset fun d hd => Nat.le_of_dvd hm hd
    have hcard : hf.toFinset.card = m.divisors.card := by
      congr 1
      ext d
      simp [hm.ne']
    let j := Nat.count (· ∣ m) a
    let k := Nat.count (· ∣ m) b
    have hj : j < k := Nat.count_strict_mono (p := (· ∣ m)) ha hab
    have hk : k < hf.toFinset.card := Nat.count_lt_card hf hb
    have ea : Nat.nth (· ∣ m) j = a := Nat.nth_count ha
    have eb : Nat.nth (· ∣ m) k = b := Nat.nth_count hb
    have e : j + 1 = k := by
      by_contra h
      have ht : j + 1 < hf.toFinset.card := by omega
      exact gap _ (Nat.nth_mem_of_lt_card hf ht)
        (ea.symm.trans_lt (Nat.nth_lt_nth_of_lt_card hf (Nat.lt_succ_self j) ht))
        ((Nat.nth_lt_nth_of_lt_card hf (show j + 1 < k by omega) hk).trans_eq eb)
    have eb' : nextDiv m j = b := by
      change Nat.nth (· ∣ m) (j + 1) = b
      rw [e, eb]
    have hjmem : j ∈ starts m := by
      change j ∈ (Finset.range (m.divisors.card - 1)).filter
        (fun i : ℕ => Nat.Coprime (Nat.nth (· ∣ m) i) (nextDiv m i))
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by simpa only [ea, eb'] using hc⟩
    rw [← eb']
    exact Finset.mem_image_of_mem (nextDiv m) hjmem
  have step (n M X Y : ℕ) (hn : 0 < n) (hY : 0 < Y)
      (hM : ∀ m ≤ n, tauPerp m ≤ M) :
      (D n X).card ≤ X / Y + 1 + (D n Y).card * M := by
    let I := (D n X).filter fun d => ¬ ∃ a ∈ n.divisors, a < d ∧ a / Y = d / Y
    let C := (D n Y).biUnion fun g => (U (n / g)).image (g * ·)
    have hI : I.card ≤ X / Y + 1 := calc
      _ ≤ (Finset.range (X / Y + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun d => d / Y)
        · intro d hd
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
            (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2))
        · intro a ha b hb e
          obtain ⟨ha, h₁⟩ := Finset.mem_filter.mp ha
          obtain ⟨hb, h₂⟩ := Finset.mem_filter.mp hb
          rcases lt_trichotomy a b with h | h | h
          · exact (h₂ ⟨a, (Finset.mem_filter.mp ha).1, h, e⟩).elim
          · exact h
          · exact (h₁ ⟨b, (Finset.mem_filter.mp hb).1, h, e.symm⟩).elim
      _ = _ := Finset.card_range _
    have hC : C.card ≤ (D n Y).card * M := calc
      _ ≤ ∑ g ∈ D n Y, ((U (n / g)).image (g * ·)).card := by
        apply Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ D n Y, M := by
        apply Finset.sum_le_sum
        intro g _
        calc
          ((U (n / g)).image (g * ·)).card ≤ (U (n / g)).card := Finset.card_image_le
          _ ≤ M := (hU _).trans (hM _ (Nat.div_le_self n g))
      _ = _ := by simp
    have cover : D n X ⊆ I ∪ C := by
      intro d hd
      by_cases h : ∃ r ∈ n.divisors, r < d ∧ r / Y = d / Y
      · apply Finset.mem_union_right
        obtain ⟨r, hr, hrd, he⟩ := h
        let F := n.divisors.filter (· < d)
        have hrF : r ∈ F := Finset.mem_filter.mpr ⟨hr, hrd⟩
        let a := F.max' ⟨r, hrF⟩
        have haF : a ∈ F := Finset.max'_mem _ _
        obtain ⟨ha, had⟩ := Finset.mem_filter.mp haF
        have hra : r ≤ a := Finset.le_max' _ _ hrF
        have near : d - a ≤ Y := by
          have h₁ := Nat.mod_add_div d Y
          have h₂ := Nat.mod_add_div r Y
          rw [he] at h₂
          have h₃ := Nat.mod_lt d hY
          omega
        let g := a.gcd d
        have ga : g ∣ a := Nat.gcd_dvd_left _ _
        have gd : g ∣ d := Nat.gcd_dvd_right _ _
        have dn := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
        have gn := gd.trans dn
        have gp := Nat.pos_of_dvd_of_pos gn hn
        have gy : g ≤ Y :=
          (Nat.le_of_dvd (Nat.sub_pos_of_lt had) (Nat.dvd_sub gd ga)).trans near
        refine Finset.mem_biUnion.mpr ⟨g,
          Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨gn, hn.ne'⟩, gy⟩, ?_⟩
        obtain ⟨A, eA⟩ := ga
        obtain ⟨B, eB⟩ := gd
        obtain ⟨m, em⟩ := gn
        have hm : m ≠ 0 := fun h => hn.ne' (by simpa [h] using em)
        have ed : n / g = m := by rw [em, Nat.mul_div_cancel_left _ gp]
        change d ∈ (U (n / g)).image (g * ·)
        rw [ed]
        refine Finset.mem_image.mpr ⟨B, ?_, eB.symm⟩
        have cancel {c : ℕ} (h : g * c ∣ n) : c ∣ m :=
          (Nat.mul_dvd_mul_iff_left gp).mp (em ▸ h)
        apply good (Nat.pos_of_ne_zero hm)
          (cancel (show g * A ∣ n by rw [← eA]; exact (Nat.mem_divisors.mp ha).1))
          (cancel (show g * B ∣ n by rwa [← eB]))
          ((Nat.mul_lt_mul_left gp).mp (by simpa only [← eA, ← eB] using had))
        · intro c hcm hAc hcB
          have hgc : g * c ∈ F := Finset.mem_filter.mpr
            ⟨Nat.mem_divisors.mpr ⟨by rw [em]; exact Nat.mul_dvd_mul_left g hcm, hn.ne'⟩,
              by rw [eB]; exact mul_lt_mul_of_pos_left hcB gp⟩
          exact (not_lt_of_ge (show g * c ≤ a from Finset.le_max' _ _ hgc))
            (by rw [eA]; exact mul_lt_mul_of_pos_left hAc gp)
        · change A.gcd B = 1
          have eg : a.gcd d = g := rfl
          rw [eA, eB, Nat.gcd_mul_left] at eg
          exact Nat.eq_of_mul_eq_mul_left gp (by simpa [Nat.mul_comm] using eg)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hd, h⟩)
    exact (Finset.card_le_card cover).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add hI hC))
  have join (a b c d : ℕ) : a.choose b * c.choose d ≤ (a + c).choose (b + d) := by
    induction c generalizing d with
    | zero => cases d <;> simp
    | succ c ih =>
      cases d with
      | zero => simpa using Nat.choose_le_choose b (show a ≤ a + c.succ by omega)
      | succ d =>
        simp only [Nat.add_succ, Nat.choose_succ_succ, Nat.mul_add]
        exact Nat.add_le_add (ih d) (ih (d + 1))
  have blocks (a b t : ℕ) : (a.choose b)^t ≤ (a * t).choose (b * t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, Nat.mul_succ, Nat.mul_succ]
      exact (Nat.mul_le_mul_right _ ih).trans (join _ _ _ _)
  have pow2 {i j : ℕ} (h : i ≤ j) : (2 : ℕ)^i ≤ 2^j :=
    Nat.pow_le_pow_right (by decide) h
  have large (z u : ℕ) (hz : 0 < z) (hu : 0 < u)
      (hk : 1152 * z^2 * u ≤ 2^(3*z-1)) :
      ∃ m : ℕ, m ≤ 2^(1152*z^2*u) ∧ 2^(140*u) ≤ tauPerp m := by
    let q := 2^(3*z-1)
    let v := (2*q).choose q
    let b := 3*z*u
    have hq₀ : 0 < q := pow_pos (by decide : 0 < 2) _
    have hq : 2*q = 2^(3*z) := calc
      _ = 2^((3*z-1)+1) := by simp [q, pow_succ, Nat.mul_comm]
      _ = _ := by congr 1 <;> omega
    have hv : v ≠ 0 := (Nat.choose_pos (show q ≤ 2*q by omega)).ne'
    have fac (p : ℕ) (hp : p.Prime) : p ^ v.factorization p ≤ 2*q := by
      letI : Fact p.Prime := ⟨hp⟩
      dsimp only [v]
      apply Nat.pow_factorization_choose_le <;> grind
    have primes (p : ℕ) (hp : p ∈ v.primeFactors) : p.Prime :=
      (Nat.mem_primeFactors.mp hp).1
    have hcount : (2 : ℕ)^q ≤ 2^(3*z*v.primeFactors.card) := calc
      _ ≤ v := by
        simpa only [v, show Nat.choose 2 1 = 2 by decide, one_mul] using blocks 2 1 q
      _ = ∏ p ∈ v.primeFactors, p ^ v.factorization p := by
        simpa [Finsupp.prod] using (Nat.factorization_prod_pow_eq_self hv).symm
      _ ≤ ∏ _p ∈ v.primeFactors, 2^(3*z) :=
        Finset.prod_le_prod' fun p hp => (fac p (primes p hp)).trans_eq hq
      _ = _ := by simp [pow_mul]
    have need : 128*b ≤ v.primeFactors.card := by
      have h₁ := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcount
      have h₂ : 3*z*(128*b) ≤ q := by
        rwa [show 3*z*(128*b) = 1152*z^2*u by dsimp [b]; ring]
      by_contra! h
      have h₃ := mul_lt_mul_of_pos_left h (show 0 < 3*z by omega)
      omega
    obtain ⟨T, hTv, hT⟩ : ∃ T ⊆ v.primeFactors, T.card = 128*b :=
      Finset.exists_subset_card_eq need
    let P (s : Finset ℕ) := ∏ p ∈ s, p
    have nz (s : Finset ℕ) (hs : s ⊆ T) : P s ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => (primes p (hTv (hs hp))).ne_zero
    have recover (s : Finset ℕ) : s ⊆ T → (P s).primeFactors = s := by
      induction s using Finset.induction_on with
      | empty => simp [P]
      | @insert p s hp ih =>
        intro hs
        have ht : s ⊆ T := fun _ h => hs (Finset.mem_insert_of_mem h)
        have h := primes p (hTv (hs (Finset.mem_insert_self _ _)))
        have e : P (insert p s) = p * P s := Finset.prod_insert hp
        simp [e, Nat.primeFactors_mul h.ne_zero (nz s ht), h.primeFactors, ih ht]
    have bound (s : Finset ℕ) (hs : s ⊆ T) : P s ≤ 2^(3*z*s.card) := calc
      _ ≤ ∏ _p ∈ s, (2 : ℕ)^(3*z) := by
        apply Finset.prod_le_prod'
        intro p hp
        have h := hTv (hs hp)
        have h' : p ∈ v.factorization.support := by simpa using h
        obtain ⟨j, ej⟩ := Nat.exists_eq_succ_of_ne_zero (Finsupp.mem_support_iff.mp h')
        have he := fac p (primes p h)
        rw [ej, pow_succ, hq] at he
        have hpj : 0 < p^j := pow_pos (primes p h).pos _
        calc
          p = 1*p := (one_mul p).symm
          _ ≤ p^j*p := Nat.mul_le_mul_right p hpj
          _ ≤ _ := he
      _ = _ := by simp [pow_mul]
    have hn := nz T (fun _ h => h)
    have hsize := bound T (fun _ h => h)
    rw [hT, show 3*z*(128*b) = 1152*z^2*u by dsimp [b]; ring] at hsize
    have many : 2^(291*z*u) ≤ (D (P T) (2^(288*z^2*u))).card := calc
      _ = ((2 : ℕ)^97)^b := by rw [← pow_mul]; congr 1 <;> dsimp [b] <;> ring
      _ ≤ (Nat.choose 128 32)^b := by
        apply Nat.pow_le_pow_left
        have hbin : 3 * 2^47 ≤ Nat.choose 64 16 := by
          rw [Nat.choose_eq_factorial_div_factorial (by decide : 16 ≤ 64)]
          apply (Nat.le_div_iff_mul_le
            (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))).mpr
          norm_num [Nat.factorial]
        calc
          (2 : ℕ)^97 ≤ (3 * 2^47)^2 := by norm_num
          _ ≤ (Nat.choose 64 16)^2 := by
            apply Nat.pow_le_pow_left
            exact hbin
          _ ≤ _ := blocks 64 16 2
      _ ≤ (128*b).choose (32*b) := blocks _ _ _
      _ = (T.powersetCard (32*b)).card := by rw [Finset.card_powersetCard, hT]
      _ ≤ _ := by
        apply Finset.card_le_card_of_injOn P
        · intro s hs
          obtain ⟨ht, hc⟩ := Finset.mem_powersetCard.mp hs
          have hd : P s ∣ P T := ⟨P (T \ s), by
            change (∏ p ∈ T, p) = (∏ p ∈ s, p) * ∏ p ∈ T \ s, p
            rw [mul_comm, Finset.prod_sdiff ht]⟩
          have he := bound s ht
          rw [hc, show 3*z*(32*b) = 288*z^2*u by dsimp [b]; ring] at he
          exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, hn⟩, he⟩
        · intro s hs t ht e
          simpa only [recover s (Finset.mem_powersetCard.mp hs).1,
            recover t (Finset.mem_powersetCard.mp ht).1] using congrArg Nat.primeFactors e
    by_contra none
    let M := 2^(140*u)
    let Q := 2^(144*u)
    let X (i : ℕ) := 2^(72*u*i*(i+1))
    have hM (m : ℕ) (hm : m ≤ P T) : tauPerp m ≤ M := by
      by_contra! h
      exact none ⟨m, hm.trans hsize, h.le⟩
    have small : 3*M ≤ Q := calc
      _ ≤ 2^2*M := Nat.mul_le_mul_right _ (by decide : 3 ≤ 2^2)
      _ = 2^(2+140*u) := (pow_add _ _ _).symm
      _ ≤ Q := pow2 (by omega)
    have upper (i : ℕ) : (D (P T) (X i)).card ≤ 3*Q^i := by
      induction i with
      | zero =>
        have hs : D (P T) 1 ⊆ Finset.range 2 := fun d hd =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hd).2)
        simpa [X] using (Finset.card_le_card hs).trans (show (Finset.range 2).card ≤ 3 by decide)
      | succ i ih =>
        have hp : 0 < X i := pow_pos (by decide : 0 < 2) _
        have he : X (i+1) = Q^(i+1)*X i := by
          simp only [X, Q, ← pow_mul, ← pow_add]
          congr 1 <;> ring
        have hr : X (i+1) / X i = Q^(i+1) := by rw [he, Nat.mul_div_cancel _ hp]
        have hs := step (P T) M (X (i+1)) (X i) (Nat.pos_of_ne_zero hn) hp hM
        rw [hr] at hs
        have hm : (D (P T) (X i)).card * M ≤ Q^(i+1) := calc
          _ ≤ (3*Q^i)*M := Nat.mul_le_mul_right _ ih
          _ = Q^i*(3*M) := by ring
          _ ≤ Q^i*Q := Nat.mul_le_mul_left _ small
          _ = _ := (pow_succ _ _).symm
        have hpos : 0 < Q^(i+1) := pow_pos (pow_pos (by decide : 0 < 2) _) _
        omega
    have hi : 2^(288*z^2*u) ≤ X (2*z) := pow2 (by ring_nf <;> omega)
    have hs : D (P T) (2^(288*z^2*u)) ⊆ D (P T) (X (2*z)) := fun d hd =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1, (Finset.mem_filter.mp hd).2.trans hi⟩
    have bad := many.trans ((Finset.card_le_card hs).trans (upper (2*z)))
    apply not_lt_of_ge bad
    calc
      3*Q^(2*z) < 4*Q^(2*z) := mul_lt_mul_of_pos_right (by decide)
        (pow_pos (pow_pos (by decide : 0 < 2) _) _)
      _ = 2^(2+288*z*u) := by
        change 2^2 * ((2 : ℕ)^(144*u))^(2*z) = _
        rw [← pow_mul, ← pow_add]
        congr 1 <;> ring
      _ ≤ _ := pow2 (by nlinarith only [show 1 ≤ z*u from Nat.mul_pos hz hu])
  intro δ hδ
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop (Real.exp ((8 : ℝ)^200 * Real.log 2))] with x hx
  have hx₀ := (Real.exp_pos _).trans_le hx
  have hx₁ : (8 : ℝ)^200 * Real.log 2 ≤ Real.log x := by
    rwa [← Real.exp_le_exp, Real.exp_log hx₀]
  have hx₂ : 0 < Real.log x := (mul_pos (by positivity) h₂).trans_le hx₁
  let L := ⌊Real.log x / Real.log 2⌋₊
  have hL : 8^200 ≤ L := Nat.le_floor ((le_div_iff₀ h₂).mpr (by exact_mod_cast hx₁))
  have hL₁ : (L : ℝ)*Real.log 2 ≤ Real.log x :=
    (le_div_iff₀ h₂).mp (Nat.floor_le (div_nonneg hx₂.le h₂.le))
  have hL₂ : Real.log x < ((L : ℝ)+1)*Real.log 2 :=
    (div_lt_iff₀ h₂).mp (Nat.lt_floor_add_one _)
  let z := Nat.log 8 L + 2
  have lo : 8^(z-2) ≤ L := by
    simpa [z] using Nat.pow_log_le_self 8 (show L ≠ 0 by omega)
  have hi : L < 8^(z-1) := by
    simpa [z] using Nat.lt_pow_succ_log_self (by decide : 1 < 8) L
  have hz : 200 ≤ z := by
    by_contra! h
    have hp : (8 : ℕ)^(z-1) ≤ 8^200 :=
      Nat.pow_le_pow_right (by decide : 0 < 8) (by omega)
    exact (not_lt_of_ge (hp.trans hL)) hi
  let u := L / (1152*z^2)
  have hzpos : 0 < z := by omega
  have hp : 0 < 1152*z^2 := Nat.mul_pos (by decide) (pow_pos hzpos _)
  have he := Nat.mod_add_div L (1152*z^2)
  have hr := Nat.mod_lt L hp
  have hfloor : 1152*z^2*u ≤ L := by
    change 1152*z^2*(L / (1152*z^2)) ≤ L
    omega
  have hceil : L + 1 ≤ 1152*z^2*(u+1) := calc
    L + 1 ≤ 1152*z^2*u + 1152*z^2 := by
      change L + 1 ≤ 1152*z^2*(L / (1152*z^2)) + 1152*z^2
      omega
    _ = _ := (Nat.mul_succ _ _).symm
  have grow (i : ℕ) : 230400*(i+200)^2 ≤ 8^(i+198) := by
    induction i with
    | zero =>
      calc
        230400*(0+200)^2 ≤ (8 : ℕ)^12 := by norm_num
        _ ≤ 8^(0+198) := Nat.pow_le_pow_right (by decide) (by decide)
    | succ i ih =>
      calc
        230400*(i+1+200)^2 ≤ (230400*(i+200)^2)*8 := by
          nlinarith only [Nat.zero_le i, Nat.zero_le (i^2)]
        _ ≤ 8^(i+198)*8 := Nat.mul_le_mul_right 8 ih
        _ = 8^((i+198)+1) := (pow_succ _ _).symm
        _ = 8^(i+1+198) := by congr 1 <;> omega
  have hg : 230400*z^2 ≤ 8^(z-2) := by
    simpa only [Nat.sub_add_cancel hz, show z-200+198 = z-2 by omega] using grow (z-200)
  have hu200 : 200 ≤ u := by
    change 200 ≤ L / (1152*z^2)
    apply (Nat.le_div_iff_mul_le hp).mpr
    nlinarith only [hg.trans lo]
  have hu : 0 < u := by omega
  have hk : 1152*z^2*u ≤ 2^(3*z-1) := calc
    _ ≤ L := hfloor
    _ ≤ 8^(z-1) := hi.le
    _ = (2 : ℕ)^(3*(z-1)) := (pow_mul (2 : ℕ) 3 (z-1)).symm
    _ ≤ _ := pow2 (by omega)
  obtain ⟨m, hm, ht⟩ := large z u hzpos hu hk
  have expTwo (i : ℕ) : Real.exp ((i : ℝ)*Real.log 2) = (2 : ℝ)^i := by
    rw [← Real.log_pow, Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 2) i)]
  refine ⟨m, ?_, ?_⟩
  · calc
      (m : ℝ) ≤ (2 : ℝ)^L := by exact_mod_cast hm.trans (pow2 hfloor)
      _ = Real.exp ((L : ℝ)*Real.log 2) := (expTwo L).symm
      _ ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr hL₁
      _ = x := Real.exp_log hx₀
  · have hzr : (200 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    have hur : (200 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu200
    have half : (2 : ℝ)⁻¹ ≤ Real.log 2 := by
      have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr (by norm_num : (0 : ℝ) < 2))
      rw [Real.log_inv] at hh
      calc
        (2 : ℝ)⁻¹ = 1 - (2 : ℝ)⁻¹ := by norm_num
        _ ≤ Real.log 2 := by linarith only [hh]
    have hloR : (8 : ℝ)^(z-2) ≤ (L : ℝ) := by exact_mod_cast lo
    have hlowX : (8 : ℝ)^(z-2) * (2 : ℝ)⁻¹ ≤ Real.log x :=
      (mul_le_mul hloR half (by norm_num) (Nat.cast_nonneg L)).trans hL₁
    have log8 : Real.log 8 = 3 * Real.log 2 := calc
      Real.log 8 = Real.log ((2 : ℝ)^3) := congrArg Real.log (by norm_num)
      _ = _ := by rw [Real.log_pow] <;> norm_num
    have low : (29/10 : ℝ)*(z : ℝ)*Real.log 2 ≤ Real.log (Real.log x) := calc
      _ ≤ (3*(z : ℝ)-7)*Real.log 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hzr]) h₂.le
      _ = Real.log ((8 : ℝ)^(z-2) * (2 : ℝ)⁻¹) := by
        rw [Real.log_mul (pow_ne_zero (z-2) (by norm_num : (8 : ℝ) ≠ 0))
              (by norm_num : (2 : ℝ)⁻¹ ≠ 0),
          Real.log_pow, Real.log_inv, log8, Nat.cast_sub (show 2 ≤ z by omega)]
        ring
      _ ≤ _ := Real.log_le_log
        (mul_pos (pow_pos (by norm_num : (0 : ℝ) < 8) (z-2))
          (by norm_num : 0 < (2 : ℝ)⁻¹)) hlowX
    have lowpos : 0 < (29/10 : ℝ)*(z : ℝ)*Real.log 2 :=
      mul_pos (mul_pos (by norm_num) (by exact_mod_cast hzpos)) h₂
    have hll := lowpos.trans_le low
    have hsquare : ((29/10 : ℝ)*(z : ℝ)*Real.log 2)^2 ≤ (Real.log (Real.log x))^2 := by
      simpa only [pow_two] using mul_le_mul low low lowpos.le hll.le
    have hscale : (1152 : ℝ)*((u : ℝ)+1) ≤ 140*(u : ℝ)*(29/10 : ℝ)^2 := by
      linarith only [hur]
    have hsize : (L : ℝ)+1 ≤ 140*(u : ℝ)*((29/10 : ℝ)*(z : ℝ))^2 := calc
      _ ≤ 1152*(z : ℝ)^2*((u : ℝ)+1) := by exact_mod_cast hceil
      _ = (1152*((u : ℝ)+1))*(z : ℝ)^2 := by ring
      _ ≤ (140*(u : ℝ)*(29/10 : ℝ)^2)*(z : ℝ)^2 :=
        mul_le_mul_of_nonneg_right hscale (sq_nonneg _)
      _ = _ := by ring
    have hb : ((Real.log 2)^2-δ)*Real.log x/(Real.log (Real.log x))^2 ≤
        140*(u : ℝ)*Real.log 2 := by
      apply (div_le_iff₀ (pow_pos hll 2)).mpr
      calc
        _ ≤ (Real.log 2)^2*Real.log x :=
          mul_le_mul_of_nonneg_right (sub_le_self _ hδ.le) hx₂.le
        _ ≤ (Real.log 2)^2*(((L : ℝ)+1)*Real.log 2) :=
          mul_le_mul_of_nonneg_left hL₂.le (sq_nonneg _)
        _ = ((L : ℝ)+1)*(Real.log 2)^3 := by ring
        _ ≤ (140*(u : ℝ)*((29/10 : ℝ)*(z : ℝ))^2)*(Real.log 2)^3 :=
          mul_le_mul_of_nonneg_right hsize (pow_nonneg h₂.le 3)
        _ = (140*(u : ℝ)*Real.log 2)*((29/10 : ℝ)*(z : ℝ)*Real.log 2)^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsquare
          (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg u)) h₂.le)
    calc
      _ ≤ Real.exp (140*(u : ℝ)*Real.log 2) := Real.exp_le_exp.mpr hb
      _ = (2 : ℝ)^(140*u) := by simpa [Nat.cast_mul] using expTwo (140*u)
      _ ≤ _ := by exact_mod_cast ht

/--
For squarefree $n$ with $\omega(n)=k$ the bound $f(n)\leq 3\tau(n)B_1^{\omega_1(n)}$ of
[ErTe89, Theorem 1, (1.3), p. 287], with $B_1=3\cdot 2^{-5/3}$, gives
$$g(k)\leq 3\left(3\cdot 2^{-2/3}\right)^k,$$
and $3\cdot 2^{-2/3}=1.88988\ldots<2$.
-/
theorem erdos_1100.variants.erdos_tenenbaum_g (k : ℕ) :
    (g k : ℝ) ≤ 3 * (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ k := by
  let q : ℝ := 2 ^ ((2 : ℝ) / 3)
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
  suffices hg : g k ≤ Nat.floor (3 * (3 / q) ^ k) by
    calc
      (g k : ℝ) ≤ (Nat.floor (3 * (3 / q) ^ k) : ℝ) := by exact_mod_cast hg
      _ ≤ _ := Nat.floor_le (show 0 ≤ 3 * (3 / q) ^ k by positivity)
  unfold g
  apply csSup_le'
  rintro t ⟨n, hs, hk, rfl⟩
  apply Nat.le_floor
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hq k)]
  have hn : n ≠ 0 := by
    rintro rfl
    have hu : IsUnit (0 : ℕ) := by apply hs; exact dvd_zero _
    simpa using hu
  have hf : (Set.ofPred (· ∣ n)).Finite :=
    (Set.finite_Iic n).subset fun d hd => Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
  have hc : hf.toFinset.card = n.divisors.card := by
    congr 1
    ext d
    simp [hn]
  let d := Nat.nth (· ∣ n)
  let T := Finset.univ.filter fun i : Fin (n.divisors.card - 1) =>
    Nat.Coprime (d i) (d ((i : ℕ) + 1))
  classical
  let a (i : ↥T) := d (i.1 : ℕ)
  let b (i : ↥T) := d ((i.1 : ℕ) + 1)
  have hj (i : ↥T) : (i.1 : ℕ) + 1 < hf.toFinset.card := by
    have h := i.1.isLt
    omega
  have ha (i : ↥T) : a i ∣ n :=
    Nat.nth_mem_of_lt_card hf ((Nat.lt_succ_self _).trans (hj i))
  have hb (i : ↥T) : b i ∣ n := Nat.nth_mem_of_lt_card hf (hj i)
  have ma : StrictMono a := by
    intro i j h
    exact Nat.nth_lt_nth_of_lt_card hf (show (i.1 : ℕ) < (j.1 : ℕ) from h)
      ((Nat.lt_succ_self _).trans (hj j))
  have mb : StrictMono b := by
    intro i j h
    exact Nat.nth_lt_nth_of_lt_card hf
      (Nat.succ_lt_succ (show (i.1 : ℕ) < (j.1 : ℕ) from h)) (hj j)
  have mab : StrictMono (fun i : ↥T => a i * b i) := by
    intro i j h
    have h' := ma h
    exact (Nat.mul_le_mul_right (b i) h'.le).trans_lt
      (Nat.mul_lt_mul_of_pos_left (mb h) (by omega))
  let s := n.primeFactors
  have sk : s.card = k := by
    rw [← hk, ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset] <;> rfl
  have sub {m : ℕ} (hm : m ∣ n) : m.primeFactors ⊆ s := by
    intro p hp
    obtain ⟨hpp, hpm, -⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hpp, hpm.trans hm, hn⟩
  have prod {m : ℕ} (hm : m ∣ n) : m.primeFactors.prod id = m := by
    apply Nat.prod_primeFactors_of_squarefree
    intro p hp
    apply hs
    exact hp.trans hm
  let A (i : ↥T) := (a i).primeFactors
  let B (i : ↥T) := (b i).primeFactors
  let X (i : ↥T) := s \ A i
  let Y (i : ↥T) := s \ B i
  let Z (i : ↥T) := A i ∪ B i
  have dis (i : ↥T) : Disjoint (A i) (B i) := by
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    obtain ⟨hpp, hpa, -⟩ := Nat.mem_primeFactors.mp hp
    have hpd := Nat.dvd_gcd hpa (Nat.mem_primeFactors.mp hp').2.1
    have cop : (a i).gcd (b i) = 1 := (Finset.mem_filter.mp i.2).2
    rw [cop] at hpd
    exact (not_le_of_gt hpp.one_lt) (Nat.le_of_dvd (by decide) hpd)
  have recover {u : Finset ℕ} (hu : u ⊆ s) : s \ (s \ u) = u := by
    ext p
    have h : p ∈ u → p ∈ s := fun hp => hu hp
    simp only [Finset.mem_sdiff]
    tauto
  have inj (f : ↥T → ℕ) (hd : ∀ i, f i ∣ n) (hm : StrictMono f) :
      Function.Injective (fun i => s \ (f i).primeFactors) := by
    intro i j e
    have e' : (f i).primeFactors = (f j).primeFactors := by
      rw [← recover (sub (hd i)), ← recover (sub (hd j))]
      exact congrArg (fun u : Finset ℕ => s \ u) e
    apply hm.injective
    rw [← prod (hd i), ← prod (hd j), e']
  have prodZ (i : ↥T) : (Z i).prod id = a i * b i := by
    dsimp only [Z]
    rw [Finset.prod_union (dis i)]
    exact congrArg₂ Nat.mul (prod (ha i)) (prod (hb i))
  have iz : Function.Injective Z := by
    intro i j e
    apply mab.injective
    change a i * b i = a j * b j
    rw [← prodZ i, ← prodZ j, e]
  let W (u : Finset ℕ) : ℝ := 2 ^ u.card
  have w0 (u : Finset ℕ) : 0 ≤ W u := by dsimp [W]; positivity
  let I : Finset ↥T := Finset.univ
  have total (f : ↥T → Finset ℕ) (hi : Function.Injective f) (hsub : ∀ i, f i ⊆ s) :
      I.sum (fun i => W (f i)) ≤ 3 ^ k := by
    calc
      _ = (I.image f).sum W := by
        rw [Finset.sum_image]
        intro i _ j _ e
        exact hi e
      _ ≤ s.powerset.sum W := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro u hu
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
          exact Finset.mem_powerset.mpr (hsub i)
        · intro u _ _
          exact w0 u
      _ = s.prod (fun _ => (2 : ℝ) + 1) := by
        rw [Finset.prod_add]
        simp [W]
      _ = _ := by norm_num [Finset.prod_const, sk]
  have large (u : Finset ℕ) (h : 2 * k ≤ 3 * u.card) : q ^ k ≤ W u := by
    have hr : 2 * (k : ℝ) ≤ 3 * (u.card : ℝ) := by exact_mod_cast h
    calc
      q ^ k = (2 : ℝ) ^ (((2 : ℝ) / 3) * (k : ℝ)) := by
        rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ (u.card : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hr])
      _ = W u := Real.rpow_natCast _ _
  -- Each prime belongs to exactly two of X, Y and Z.
  have point (i : ↥T) : q ^ k ≤ W (X i) + W (Y i) + W (Z i) := by
    have hx : (X i).card = s.card - (A i).card := Finset.card_sdiff_of_subset (sub (ha i))
    have hy : (Y i).card = s.card - (B i).card := Finset.card_sdiff_of_subset (sub (hb i))
    have hz : (Z i).card = (A i).card + (B i).card := Finset.card_union_of_disjoint (dis i)
    have h : 2 * k ≤ 3 * (X i).card ∨ 2 * k ≤ 3 * (Y i).card ∨
        2 * k ≤ 3 * (Z i).card := by omega
    rcases h with h | h | h
    · linarith only [large (X i) h, w0 (Y i), w0 (Z i)]
    · linarith only [large (Y i) h, w0 (X i), w0 (Z i)]
    · linarith only [large (Z i) h, w0 (X i), w0 (Y i)]
  have bx := total X (inj a ha ma) (fun _ => Finset.sdiff_subset)
  have by' := total Y (inj b hb mb) (fun _ => Finset.sdiff_subset)
  have bz := total Z iz (by
    intro i p hp
    exact (Finset.mem_union.mp hp).elim (fun h => sub (ha i) h) (fun h => sub (hb i) h))
  calc
    _ = I.sum (fun _ => q ^ k) := by
      change (T.card : ℝ) * q ^ k = _
      simp [I, nsmul_eq_mul]
    _ ≤ I.sum (fun i => W (X i) + W (Y i) + W (Z i)) := Finset.sum_le_sum fun i _ => point i
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib]
      linarith only [bx, by', bz]

end Erdos1100
