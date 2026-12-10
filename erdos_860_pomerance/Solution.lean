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
# Erdős Problem 860

*References:*
- [erdosproblems.com/860](https://www.erdosproblems.com/860)
- [ErPo80] Erdős, P. and Pomerance, C., *Matching the natural numbers up to $n$ with distinct
  multiples in another interval*. Nederl. Akad. Wetensch. Indag. Math. 42 (1980), 147-161.
  [PDF](https://www.renyi.hu/~p_erdos/1980-13.pdf)
- [Er92c] Erdős, P., *Some of my forgotten problems in number theory*. Hardy-Ramanujan J. 15
  (1992), 34-50. [PDF](https://hrj.episciences.org/125/pdf)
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

/-- Any $L$ that works for every $m \geq 1$ is an upper bound for $h(n)$. -/
theorem h_le {n L : ℕ} (hL : ∀ m, 1 ≤ m → HasPrimeMultiples n m L) : h n ≤ L :=
  Nat.sInf_le hL

/--
Erdős and Pomerance [ErPo80] proved that
$$h(n) \ll \frac{n^{3/2}}{(\log n)^{1/2}}.$$
-/
theorem erdos_860.variants.erdos_pomerance_upper :
    (fun n : ℕ ↦ (h n : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt (Real.log n) := by
  classical
  refine Asymptotics.IsBigO.of_bound 32 ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < n := lt_trans zero_lt_one hn1
  let x := Real.sqrt n
  let y := Real.sqrt (Real.log n)
  have hl := Real.log_pos hn1
  have hx : 0 < x := Real.sqrt_pos.2 hn0
  have hy : 0 < y := Real.sqrt_pos.2 hl
  have hx2 : x ^ 2 = n := Real.sq_sqrt hn0.le
  have hy2 : y ^ 2 = Real.log n := Real.sq_sqrt hl.le
  let k := Nat.ceil (4 * x / y)
  have hk : 4 * x ≤ (k : ℝ) * y := (div_le_iff₀ hy).mp (Nat.le_ceil _)
  have hk2 : 16 * (n : ℝ) ≤ (k : ℝ) ^ 2 * Real.log n := calc
    _ = (4 * x) ^ 2 := by norm_num [mul_pow, hx2]
    _ ≤ ((k : ℝ) * y) ^ 2 := pow_le_pow_left₀ (by positivity) hk _
    _ = _ := by rw [mul_pow, hy2]
  have hn4 : n ≤ k ^ 4 := by
    have he : 2 * Real.log x = Real.log n := by
      simpa only [Real.log_pow, Nat.cast_ofNat] using congrArg Real.log hx2
    have hlog : Real.log n ≤ 2 * x := by
      linarith only [he, Real.log_le_sub_one_of_pos hx]
    have h : x ≤ (k : ℝ) ^ 2 := by
      have hm : x * x ≤ (k : ℝ) ^ 2 * x := by
        nlinarith only [hx2, hk2, sq_nonneg x,
          mul_le_mul_of_nonneg_left hlog (sq_nonneg (k : ℝ))]
      exact le_of_not_gt fun hr =>
        (not_lt_of_ge hm) (mul_lt_mul_of_pos_right hr hx)
    exact_mod_cast (calc
      (n : ℝ) = x ^ 2 := hx2.symm
      _ ≤ ((k : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ hx.le h _
      _ = (k : ℝ) ^ 4 := by ring)
  let I := Fin (Nat.primeCounting n)
  let p (i : I) := Nat.nth Nat.Prime i.val
  have hp (i : I) : (p i).Prime := Nat.prime_nth_prime _
  have cnt (i : I) : Nat.count Nat.Prime (p i) = i.val := by
    apply Nat.count_nth_of_infinite <;> exact Nat.infinite_setOfPred_prime
  have pinj : Function.Injective p := fun i j e =>
    Fin.ext ((cnt i).symm.trans ((congrArg (Nat.count Nat.Prime) e).trans (cnt j)))
  have pn (i : I) : p i < n + 1 := by
    have mono : Monotone (Nat.count Nat.Prime) := by
      apply monotone_nat_of_le_succ
      intro j
      by_cases hj : j.Prime <;> simp [Nat.count_succ, hj]
    by_contra! h
    exact (show i.val < Nat.count Nat.Prime (n + 1) from i.isLt).not_ge
      ((mono h).trans (cnt i).le)
  let D := 2 * k * (n + 1)
  have bound : h n ≤ D + 1 := by
    apply h_le
    intro m _
    let t (i : I) := (Finset.Ioc m (m + D)).filter fun z => p i ∣ z
    let a (i : I) (j : ℕ) := (m / p i + (j + 1)) * p i
    have am (i : I) : StrictMono (a i) := fun _ _ h =>
      Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left (Nat.succ_lt_succ h) _) (hp i).pos
    have a0 (i : I) : m < a i 0 := by
      dsimp only [a]
      nlinarith only [Nat.mod_add_div m (p i), Nat.mod_lt m (hp i).pos]
    have hall (s : Finset I) : s.card ≤ (s.biUnion t).card := by
      let U := s.biUnion t
      let R := s.image p
      change s.card ≤ U.card
      have hit {i : I} (hi : i ∈ s) {j : ℕ} (hj : (j + 1) * p i ≤ D) : a i j ∈ U := by
        refine Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
          ⟨(a0 i).trans_le ((am i).monotone (Nat.zero_le j)), ?_⟩, dvd_mul_left _ _⟩⟩
        dsimp only [a]
        rw [Nat.add_mul]
        exact Nat.add_le_add (Nat.div_mul_le_self _ _) hj
      have hR : R ⊆ (Finset.range (n + 1)).filter Nat.Prime := by
        intro q hq
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (pn i), hp i⟩
      have hRc : R.card = s.card := Finset.card_image_of_injective _ pinj
      by_cases hs : ∃ i ∈ s, p i ≤ k
      · obtain ⟨i, hi, hik⟩ := hs
        rw [← hRc]
        refine (Finset.card_le_card (hR.trans (Finset.filter_subset _ _))).trans ?_
        apply Finset.card_le_card_of_injOn (a i)
        · intro j hj
          apply hit hi
          rw [Nat.mul_comm (j + 1) (p i)]
          exact Nat.mul_le_mul (show p i ≤ 2 * k by omega) (Finset.mem_range.mp hj)
        · exact (am i).injective.injOn
      · have large {i : I} (hi : i ∈ s) : k < p i := lt_of_not_ge fun h => hs ⟨i, hi, h⟩
        have prodBound : R.prod id ≤ 4 ^ n := by
          refine le_trans ?_ (open Nat in primorial_le_four_pow n)
          exact Finset.prod_le_prod_of_subset_of_one_le hR fun q hq _ =>
            (Finset.mem_filter.mp hq).2.pos
        have hpow : n ^ s.card ≤ (4 ^ n) ^ 4 := calc
          _ = R.prod (fun _ => n) := by simp [hRc]
          _ ≤ R.prod (fun q => q ^ 4) := by
            apply Finset.prod_le_prod
            intro q hq
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
            exact hn4.trans (Nat.pow_le_pow_left (large hi).le _)
          _ = (R.prod id) ^ 4 := by simp [Finset.prod_pow]
          _ ≤ _ := Nat.pow_le_pow_left prodBound _
        have hs2 : s.card ≤ k * k := by
          have H := Real.log_le_log (pow_pos hn0 s.card)
            (show (n : ℝ) ^ s.card ≤ ((4 : ℝ) ^ n) ^ 4 by exact_mod_cast hpow)
          simp only [Real.log_pow, Nat.cast_ofNat] at H
          have h4 : Real.log 4 ≤ 3 := by
            linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
          have h : (s.card : ℝ) ≤ (k : ℝ) * k := by
            have hm : (s.card : ℝ) * Real.log n ≤ ((k : ℝ) * k) * Real.log n := by
              nlinarith only [H, hk2, mul_le_mul_of_nonneg_left h4 hn0.le, hn0.le]
            exact le_of_not_gt fun hr =>
              (not_lt_of_ge hm) (mul_lt_mul_of_pos_right hr hl)
          exact_mod_cast h
        have mem {i : I} (hi : i ∈ s) {j : ℕ} (hj : j < 2 * k) : a i j ∈ U :=
          hit hi (Nat.mul_le_mul hj (pn i).le)
        let F : (↥s × Fin k × Fin k) → ↥U × ↥U := fun ⟨i, r, d⟩ =>
          (⟨a i.val r.val, mem i.property (by have hr := r.isLt; omega)⟩,
           ⟨a i.val (r.val + d.val + 1), mem i.property (by
             have hr := r.isLt
             have hd := d.isLt
             omega)⟩)
        have step (i : I) (r d : ℕ) :
            a i (r + d + 1) = a i r + (d + 1) * p i := by dsimp only [a]; ring
        have hF : Function.Injective F := by
          rintro ⟨⟨i, hi⟩, r, d⟩ ⟨⟨j, hj⟩, u, v⟩ H
          have e₁ : a i r.val = a j u.val := congrArg (fun z : ↥U × ↥U => z.1.val) H
          have e₂ : a i (r.val + d.val + 1) = a j (u.val + v.val + 1) :=
            congrArg (fun z : ↥U × ↥U => z.2.val) H
          have e : (d.val + 1) * p i = (v.val + 1) * p j := by
            rw [step i, step j, e₁] at e₂
            exact Nat.add_left_cancel e₂
          have hd : p i ∣ (v.val + 1) * p j := by rw [← e]; exact dvd_mul_left _ _
          have hdj : p i ∣ p j := ((hp i).dvd_mul.mp hd).resolve_left (by
            intro H'
            have := Nat.le_of_dvd (Nat.succ_pos v.val) H'
            have hv := v.isLt
            have hki := large hi
            omega)
          have hij := pinj ((Nat.prime_dvd_prime_iff_eq (hp i) (hp j)).mp hdj)
          subst j
          have hru : r = u := Fin.ext ((am i).injective e₁)
          subst u
          have he := (am i).injective e₂
          have hdv : d = v := Fin.ext (by omega)
          subst v
          rfl
        have H : s.card * (k * k) ≤ U.card * U.card := by
          simpa [Fintype.card_prod] using Fintype.card_le_of_injective F hF
        by_contra! hlt
        exact (not_lt_of_ge H) ((Nat.mul_self_lt_mul_self hlt).trans_le
          (Nat.mul_le_mul_left _ hs2))
    let reps (b : Finset I) (g : I → Finset ℕ) : Prop :=
      ∃ f : I → ℕ, (∀ i ∈ b, ∀ j ∈ b, f i = f j → i = j) ∧
        ∀ i ∈ b, f i ∈ g i
    have splitSize (b a s : Finset I) (ha : a ⊆ b) (hs : s ⊆ b \ a) :
        (s ∪ a).card = s.card + a.card ∧ s ∪ a ⊆ b := by
      constructor
      · apply Finset.card_union_of_disjoint
        apply Finset.disjoint_left.mpr
        intro i hi hia
        exact (Finset.mem_sdiff.mp (hs hi)).2 hia
      · intro i hi
        rcases Finset.mem_union.mp hi with h | h
        · exact (Finset.mem_sdiff.mp (hs h)).1
        · exact ha h
    have cutBound (u v : Finset I) (g : I → Finset ℕ) (c : Finset ℕ)
        (hcov : ∀ i ∈ u, i ∉ v → g i ⊆ c) :
        (u.biUnion g).card ≤ (v.biUnion (fun i => g i \ c)).card + c.card := by
      have hsub : u.biUnion g ⊆ (v.biUnion (fun i => g i \ c)) ∪ c := by
        intro z hz
        obtain ⟨i, hi, hzi⟩ := Finset.mem_biUnion.mp hz
        by_cases hzc : z ∈ c
        · exact Finset.mem_union.mpr (Or.inr hzc)
        · have hiv : i ∈ v := by
            by_contra h
            exact hzc (hcov i hi h hzi)
          exact Finset.mem_union.mpr (Or.inl
            (Finset.mem_biUnion.mpr ⟨i, hiv, Finset.mem_sdiff.mpr ⟨hzi, hzc⟩⟩))
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have selectReps (N : ℕ) :
        ∀ (b : Finset I) (g : I → Finset ℕ), b.card ≤ N →
          (∀ s : Finset I, s ⊆ b → s.card ≤ (s.biUnion g).card) → reps b g := by
      induction N with
      | zero =>
        intro b g hb _
        have he : b = ∅ := Finset.card_eq_zero.mp (by omega)
        subst b
        exact ⟨fun _ => 0, by simp, by simp⟩
      | succ N ih =>
        intro b g hb hg
        by_cases hsmall : b.card ≤ N
        · exact ih b g hsmall hg
        have glue (a : Finset I) (c : Finset ℕ) (f₁ : I → ℕ)
            (ha : a ⊆ b) (hpos : 0 < a.card)
            (inj₁ : ∀ i ∈ a, ∀ j ∈ a, f₁ i = f₁ j → i = j)
            (val₁ : ∀ i ∈ a, f₁ i ∈ g i ∧ f₁ i ∈ c)
            (rest : ∀ s : Finset I, s ⊆ b \ a →
              s.card ≤ (s.biUnion (fun i => g i \ c)).card) : reps b g := by
          obtain ⟨he, hsub⟩ := splitSize b a (b \ a) ha (by intro i hi; exact hi)
          have hrem := Finset.card_le_card hsub
          rw [he] at hrem
          obtain ⟨f₂, inj₂, val₂⟩ := ih (b \ a) (fun i => g i \ c) (by omega) rest
          let f (i : I) := if i ∈ a then f₁ i else f₂ i
          have part (i : I) (hi : i ∈ b) : f i ∈ c ↔ i ∈ a := by
            by_cases hia : i ∈ a
            · simp [f, hia, (val₁ i hia).2]
            · have hnot := (Finset.mem_sdiff.mp
                (val₂ i (Finset.mem_sdiff.mpr ⟨hi, hia⟩))).2
              simp [f, hia, hnot]
          refine ⟨f, ?_, ?_⟩
          · intro i hi j hj e
            have same : i ∈ a ↔ j ∈ a := calc
              i ∈ a ↔ f i ∈ c := (part i hi).symm
              _ ↔ f j ∈ c := by rw [e]
              _ ↔ j ∈ a := part j hj
            by_cases hia : i ∈ a
            · have hja := same.mp hia
              exact inj₁ i hia j hja (by simpa only [f, if_pos hia, if_pos hja] using e)
            · have hja : j ∉ a := fun h => hia (same.mpr h)
              exact inj₂ i (Finset.mem_sdiff.mpr ⟨hi, hia⟩)
                j (Finset.mem_sdiff.mpr ⟨hj, hja⟩)
                (by simpa only [f, if_neg hia, if_neg hja] using e)
          · intro i hi
            by_cases hia : i ∈ a
            · simpa only [f, if_pos hia] using (val₁ i hia).1
            · simpa only [f, if_neg hia] using (Finset.mem_sdiff.mp
                (val₂ i (Finset.mem_sdiff.mpr ⟨hi, hia⟩))).1
        by_cases tight : ∃ a : Finset I, a ⊆ b ∧ 0 < a.card ∧
            a.card < b.card ∧ (a.biUnion g).card = a.card
        · obtain ⟨a, ha, hap, halt, heq⟩ := tight
          obtain ⟨f, hf, hmem⟩ :=
            ih a g (by omega) (fun s hs => hg s (hs.trans ha))
          apply glue a (a.biUnion g) f ha hap hf
          · intro i hi
            exact ⟨hmem i hi, Finset.mem_biUnion.mpr ⟨i, hi, hmem i hi⟩⟩
          · intro s hs
            obtain ⟨hcard, hsub⟩ := splitSize b a s ha hs
            have hleft := hg (s ∪ a) hsub
            rw [hcard] at hleft
            have hright := cutBound (s ∪ a) s g (a.biUnion g) (by
              intro i hi hni z hz
              exact Finset.mem_biUnion.mpr
                ⟨i, (Finset.mem_union.mp hi).resolve_left hni, hz⟩)
            rw [heq] at hright
            omega
        · obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (show 0 < b.card by omega)
          have ha : ({i₀} : Finset I) ⊆ b := by
            intro i hi
            rcases Finset.mem_singleton.mp hi with rfl
            exact hi₀
          have hone := hg {i₀} ha
          rw [Finset.card_singleton] at hone
          obtain ⟨z, hzU⟩ := Finset.card_pos.mp hone
          obtain ⟨j, hj, hzj⟩ := Finset.mem_biUnion.mp hzU
          have hz : z ∈ g i₀ := (Finset.mem_singleton.mp hj) ▸ hzj
          apply glue {i₀} {z} (fun _ => z) ha (by simp)
          · intro i hi j hj _
            exact (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
          · intro i hi
            rcases Finset.mem_singleton.mp hi with rfl
            exact ⟨hz, by simp⟩
          · intro s hs
            obtain ⟨hcard, hsub⟩ := splitSize b {i₀} s ha hs
            have hsize := Finset.card_le_card hsub
            rw [hcard, Finset.card_singleton] at hsize
            have hslt : s.card < b.card := by omega
            have hsb : s ⊆ b := by
              intro i hi
              exact (Finset.mem_sdiff.mp (hs hi)).1
            by_cases hs0 : s.card = 0
            · omega
            have hspos : 0 < s.card := by omega
            have hne : (s.biUnion g).card ≠ s.card :=
              fun e => tight ⟨s, hsb, hspos, hslt, e⟩
            have hleft := hg s hsb
            have hright := cutBound s s g {z} (by
              intro i hi hni
              exact (hni hi).elim)
            rw [Finset.card_singleton] at hright
            omega
    obtain ⟨f, hinj, ht⟩ := selectReps (Finset.univ : Finset I).card
      Finset.univ t (le_refl _) (fun s _ => hall s)
    have hf : Function.Injective f := fun i j e =>
      hinj i (Finset.mem_univ i) j (Finset.mem_univ j) e
    refine ⟨f, hf, fun i => ?_⟩
    obtain ⟨hi, hd⟩ := Finset.mem_filter.mp (ht i (Finset.mem_univ i))
    have hI := Finset.mem_Ioc.mp hi
    have hw : m < f i ∧ f i < m + (D + 1) ∧ Nat.nth Nat.Prime i.val ∣ f i :=
      ⟨hI.1, Nat.lt_succ_of_le hI.2, hd⟩
    simpa only [Set.mem_Ioo, Finset.mem_Ioo, and_assoc, and_left_comm, and_comm] using hw
  have hyx : y ≤ x := Real.sqrt_le_sqrt (by linarith only [Real.log_le_sub_one_of_pos hn0])
  have hky : (k : ℝ) * y ≤ 5 * x := by
    have hc : (k : ℝ) < 4 * x / y + 1 := Nat.ceil_lt_add_one (by positivity)
    have H := mul_lt_mul_of_pos_right hc hy
    rw [add_mul, div_mul_cancel₀ _ hy.ne', one_mul] at H
    linarith only [H, hyx]
  have hb : (h n : ℝ) ≤ 2 * (k : ℝ) * ((n : ℝ) + 1) + 1 := by
    dsimp only [D] at bound
    exact_mod_cast bound
  have he : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * x := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn0,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  change ‖(h n : ℝ)‖ ≤ 32 * ‖(n : ℝ) ^ (3 / 2 : ℝ) / y‖
  simp only [he, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (h n : ℝ) by positivity),
    abs_of_nonneg (div_nonneg (mul_nonneg hn0.le hx.le) hy.le)]
  rw [← mul_div_assoc, le_div_iff₀ hy]
  have hby := mul_le_mul_of_nonneg_right hb hy.le
  have hky' := mul_le_mul_of_nonneg_right hky (show 0 ≤ (n : ℝ) + 1 by positivity)
  have hnx := mul_le_mul_of_nonneg_right hn1.le hx.le
  nlinarith only [hby, hky', hnx, hyx, hx.le]

end Erdos860
