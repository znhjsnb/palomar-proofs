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
# Erdős Problem 1046

*References:*
- [erdosproblems.com/1046](https://www.erdosproblems.com/1046)
- [EHP58] Erdős, P. and Herzog, F. and Piranian, G., *Metric properties of polynomials*. J.
  Analyse Math. (1958), 125-148.
- [Po59] Pommerenke, Ch., *On some problems by Erdős, Herzog and Piranian*. Michigan Math. J.
  (1959), 221-225.
- [BPS02] Barnard, Roger W. and Pearce, Kent and Solynin, Alexander Yu., *An isoperimetric
  inequality for logarithmic capacity*. Ann. Acad. Sci. Fenn. Math. (2002), 419-436.
- [Po28] Pólya, G., *Beitrag zur Verallgemeinerung des Verzerrungssatzes auf mehrfach
  zusammenhängende Gebiete*. S.-B. Preuss. Akad. Wiss. (1928), 280-282.
- [Ra95] Ransford, Thomas, *Potential theory in the complex plane*. London Mathematical Society
  Student Texts 28, Cambridge University Press (1995).
-/

@[expose] public section

open Polynomial Metric

namespace Erdos1046

/-- The open unit lemniscate $E = \{z : \lvert f(z)\rvert < 1\}$ of a complex polynomial. -/

def lemniscate (f : ℂ[X]) : Set ℂ := {z | ‖f.eval z‖ < 1}

/-- The closed unit lemniscate $\{z : \lvert f(z)\rvert \leq 1\}$ of a complex polynomial. -/
def closedLemniscate (f : ℂ[X]) : Set ℂ := {z | ‖f.eval z‖ ≤ 1}

/--
Erdős, Herzog, and Piranian [EHP58] conjecture that if $\{ z: \lvert f(z)\rvert\leq 1\}$ is
connected then its diameter is at least $2$.

The answer is yes, and connectedness is not needed. For monic $f$ of degree $n \geq 1$ the set
$\{ z: \lvert f(z)\rvert\leq 1\}$ has logarithmic capacity $1$ [Ra95, Theorem 5.2.5], and Pólya
[Po28] proved $\mathrm{cap}(E) \leq \frac{1}{2}\operatorname{diam}(E)$ for every compact
$E \subseteq \mathbb{C}$, see [BPS02, (1.2)]. Hence the diameter is at least $2$.
-/
theorem erdos_1046.variants.diameter : ∀ f : ℂ[X], f.Monic →
    IsConnected (closedLemniscate f) → 2 ≤ Metric.ediam (closedLemniscate f) := by
  classical
  intro f hf _
  let E := closedLemniscate f
  let d := (Metric.ediam E).toReal
  change 2 ≤ Metric.ediam E
  apply le_of_not_gt
  intro hd
  have ht : Metric.ediam E ≠ ⊤ := ne_of_lt (hd.trans (by norm_num))
  have hd₂ : d < 2 := by
    simpa [d] using (ENNReal.toReal_lt_toReal ht (by norm_num : (2 : ENNReal) ≠ ⊤)).2 hd
  have hd₀ : 0 ≤ d := ENNReal.toReal_nonneg
  have bound {z w : ℂ} (hz : z ∈ E) (hw : w ∈ E) : ‖z - w‖ ≤ d := by
    have he : edist z w ≤ Metric.ediam E := by
      exact Metric.edist_le_ediam_of_mem hz hw
    simpa [d, edist_dist, dist_eq_norm] using ENNReal.toReal_mono ht he
  have coeffOne (i : ℕ) : (1 : ℂ[X]).coeff (i + 1) = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    simpa only [natDegree_one] using Nat.zero_lt_succ i
  have fn : 0 < f.natDegree := by
    by_contra! hz
    have hzero : f.natDegree = 0 := by omega
    have hone : f = 1 := by
      apply Polynomial.ext
      intro i
      cases i with
      | zero => simpa [Polynomial.leadingCoeff, hzero] using hf.leadingCoeff
      | succ i =>
        rw [coeff_eq_zero_of_natDegree_lt (show f.natDegree < i + 1 by omega)]
        exact (coeffOne i).symm
    have hb := bound (z := 0) (w := 2) (by change ‖f.eval 0‖ ≤ 1; simp [hone])
      (by change ‖f.eval 2‖ ≤ 1; simp [hone])
    norm_num at hb
    linarith
  let P (s : Multiset ℂ) : ℂ[X] := (s.map fun a => X - C a).prod
  let S (s : Multiset ℂ) (j : ℕ) := (s.map fun a => a ^ j).sum
  have pc (a : ℂ) (s : Multiset ℂ) : P (Multiset.cons a s) = (X - C a) * P s := by
    simp [P]
  have sc (a : ℂ) (s : Multiset ℂ) (j : ℕ) :
      S (Multiset.cons a s) j = a ^ j + S s j := by simp [S]
  have s₀ (s : Multiset ℂ) : S s 0 = (s.card : ℂ) := by
    induction s using Multiset.induction_on with
    | empty => simp [S]
    | cons a s ih => simp [sc, ih, add_comm]
  have pcoeff (s : Multiset ℂ) (i : ℕ) :
      (P s).coeff (s.card + i) = if i = 0 then 1 else 0 := by
    induction s using Multiset.induction_on generalizing i with
    | empty =>
      cases i with
      | zero => simp [P]
      | succ i => simpa [P] using coeffOne i
    | cons a s ih =>
      rw [pc, Multiset.card_cons, show s.card + 1 + i = (s.card + i) + 1 by omega, sub_mul]
      simp only [coeff_sub, coeff_X_mul, coeff_C_mul]
      simp [Nat.add_assoc, ih]
  let T (s : Multiset ℂ) : ℕ → ℂ[X] := Nat.rec (X * (P s).derivative)
    (fun j q => X * (q - C (S s j) * P s))
  have tc (a : ℂ) (s : Multiset ℂ) (j : ℕ) :
      T (Multiset.cons a s) j = (X - C a) * T s j + X * (C (a ^ j) * P s) := by
    induction j with
    | zero => simp [T, pc, derivative_mul] <;> ring
    | succ j ih =>
      change X * (T (Multiset.cons a s) j - C (S (Multiset.cons a s) j) *
        P (Multiset.cons a s)) = (X - C a) * (X * (T s j - C (S s j) * P s)) +
        X * (C (a ^ (j + 1)) * P s)
      rw [ih, sc, pc, pow_succ, map_add, map_mul]
      ring
  have tcoeff (s : Multiset ℂ) (j i : ℕ) :
      (T s j).coeff (s.card + i) = if i = 0 then S s j else 0 := by
    induction s using Multiset.induction_on generalizing i with
    | empty =>
      have hz : T 0 j = 0 := by
        induction j with
        | zero => simp [T, P]
        | succ j ih =>
          change X * (T 0 j - C (S 0 j) * P 0) = 0
          simp [ih, S]
      simp [hz, S]
    | cons a s ih =>
      rw [tc, Multiset.card_cons, show s.card + 1 + i = (s.card + i) + 1 by omega, sub_mul]
      simp only [coeff_add, coeff_sub, coeff_X_mul, coeff_C_mul]
      simp only [Nat.add_assoc, ih, pcoeff, sc]
      by_cases hi : i = 0 <;> simp [hi, add_comm]
  let A (s : Multiset ℂ) : (ℂ → ℂ) →ₗ[ℂ] ℂ :=
    (s.map fun z => (LinearMap.proj z : (ℂ → ℂ) →ₗ[ℂ] ℂ)).sum
  have av (s : Multiset ℂ) (p : ℂ → ℂ) : A s p = (s.map p).sum := by
    induction s using Multiset.induction_on with
    | empty => simp [A]
    | cons a s ih => simpa [A] using congrArg (fun w => p a + w) ih
  have anorm (s : Multiset ℂ) (p : ℂ → ℂ) (b : ℝ) :
      (∀ z ∈ s, ‖p z‖ ≤ b) → ‖A s p‖ ≤ (s.card : ℝ) * b := by
    rw [av]
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      intro hs
      calc
        _ ≤ ‖p a‖ + ‖(s.map p).sum‖ := by simpa using norm_add_le (p a) (s.map p).sum
        _ ≤ b + (s.card : ℝ) * b :=
          add_le_add (hs a (by simp)) (ih fun z hz => hs z (by simp [hz]))
        _ = _ := by simp <;> ring
  have binBound (k : ℕ) (hk : 0 < k) :
      (((2 * (f.natDegree * k)).choose (f.natDegree * k)) : ℝ) ≤
        d ^ (2 * (f.natDegree * k)) := by
    let g := f ^ k
    let n := f.natDegree * k
    have hn : 0 < n := Nat.mul_pos fn hk
    have hg : g.Monic := hf.pow k
    have dg : g.natDegree = n := by simp [g, n, natDegree_pow, Nat.mul_comm]
    have fibers (c : ℂ) : ∃ s : Multiset ℂ, P s = g + C c ∧ s.card = n ∧
        ∀ z ∈ s, g.eval z = -c := by
      let p := g + C c
      have hc : (C c : ℂ[X]).natDegree < g.natDegree := by simpa [dg] using hn
      have dp : p.natDegree = g.natDegree := natDegree_add_eq_left_of_natDegree_lt hc
      have hp : p.Monic := by
        change p.coeff p.natDegree = 1
        rw [dp]
        change (g + C c).coeff g.natDegree = 1
        rw [coeff_add, coeff_eq_zero_of_natDegree_lt hc, add_zero, coeff_natDegree, hg.leadingCoeff]
      have card : p.roots.card = p.natDegree := by
        first
        | exact IsAlgClosed.card_roots_eq_natDegree p
        | exact (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
      refine ⟨p.roots, ?_, card.trans (dp.trans dg), ?_⟩
      · change (p.roots.map fun a => X - C a).prod = p
        first
        | exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp card
        | exact ((IsAlgClosed.splits p).eq_prod_roots_of_monic hp).symm
        | simpa [hp.leadingCoeff] using (IsAlgClosed.splits p).eq_prod_roots.symm
      · intro z hz
        have he : p.eval z = 0 := (mem_roots hp.ne_zero).1 hz
        change (g + C c).eval z = 0 at he
        rw [eval_add, eval_C] at he
        linear_combination he
    obtain ⟨u, hu, cu, gu⟩ := fibers (-1)
    obtain ⟨v, hv, cv, gv⟩ := fibers 1
    simp only [map_one, map_neg] at hu hv
    have inside (z c : ℂ) (hc : ‖c‖ = 1) (he : g.eval z = -c) : z ∈ E := by
      change ‖f.eval z‖ ≤ 1
      have he' : ‖f.eval z‖ ^ k = 1 := by
        simpa [g, norm_pow, hc] using congrArg (fun w : ℂ => ‖w‖) he
      by_contra! hgt
      exact (ne_of_gt (one_lt_pow₀ hgt hk.ne')) he'
    have topc (s : Multiset ℂ) (hs : s.card = n) (j : ℕ) :
        (T s j).coeff n = S s j := by simpa [hs] using tcoeff s j 0
    have diff : ∀ j : ℕ, j ≤ n → ∀ i : ℕ, (T u j - T v j).coeff (j + i) =
        if i = 0 ∧ j ≠ 0 then (2 : ℂ) * n else 0 := by
      intro j
      induction j with
      | zero => intro _ i; simp [T, hu, hv, derivative_add]
      | succ j ih =>
        intro hj i
        have he : S u j = S v j := by
          have e := ih (by omega) (n - j)
          rw [show j + (n - j) = n by omega, coeff_sub, topc u cu, topc v cv,
            if_neg (by omega)] at e
          exact sub_eq_zero.mp e
        have rec' : T u (j + 1) - T v (j + 1) =
            X * ((T u j - T v j) + C (2 * S u j)) := by
          change X * (T u j - C (S u j) * P u) - X * (T v j - C (S v j) * P v) = _
          simp only [← he, hu, hv, two_mul, map_add]
          ring
        rw [rec', show j.succ + i = (j + i) + 1 by omega, coeff_X_mul, coeff_add,
          ih (by omega) i]
        by_cases hsum : j + i = 0
        · have hj₀ : j = 0 := by omega
          have hi₀ : i = 0 := by omega
          have hprev : ¬ (i = 0 ∧ j ≠ 0) := fun h' => h'.2 hj₀
          have hnext : i = 0 ∧ j.succ ≠ 0 := ⟨hi₀, Nat.succ_ne_zero _⟩
          rw [if_neg hprev, if_pos hnext, hsum, zero_add, hj₀, s₀ u, cu] <;>
            simp only [coeff_C] <;> exact if_pos (by trivial)
        · have hcoeff : (C (2 * S u j)).coeff (j + i) = 0 := by
            apply coeff_eq_zero_of_natDegree_lt
            simpa only [natDegree_C] using (show 0 < j + i by omega)
          rw [hcoeff, add_zero]
          by_cases hi : i = 0
          · have hprev : i = 0 ∧ j ≠ 0 := ⟨hi, by omega⟩
            have hnext : i = 0 ∧ j.succ ≠ 0 := ⟨hi, Nat.succ_ne_zero _⟩
            rw [if_pos hprev, if_pos hnext]
          · simp only [hi, false_and, if_false]
    let L := A u - A v
    have moment (j : ℕ) (hj : j ≤ n) :
        L (fun z => z ^ j) = if j = n then (2 : ℂ) * n else 0 := by
      change A u _ - A v _ = _
      rw [av, av]
      change S u j - S v j = _
      have e := diff j hj (n - j)
      rw [show j + (n - j) = n by omega, coeff_sub, topc u cu, topc v cv] at e
      by_cases he : j = n
      · subst j; simpa [hn.ne'] using e
      · simpa [he, show n - j ≠ 0 by omega] using e
    have ln (p : ℂ → ℂ) (b : ℝ) (hb : ∀ z ∈ E, ‖p z‖ ≤ b) :
        ‖L p‖ ≤ (2 * (n : ℝ)) * b := by
      calc
        _ ≤ ‖A u p‖ + ‖A v p‖ := norm_sub_le _ _
        _ ≤ (u.card : ℝ) * b + (v.card : ℝ) * b := add_le_add
          (anorm u p b fun z hz => hb z (inside z (-1) (by simp) (gu z hz)))
          (anorm v p b fun z hz => hb z (inside z 1 (by simp) (gv z hz)))
        _ = _ := by rw [cu, cv]; ring
    let B : (ℂ → ℂ → ℂ) →ₗ[ℂ] ℂ :=
      L.comp (LinearMap.pi fun a => L.comp (LinearMap.proj a))
    have sep (i j : ℕ) (c : ℂ) : B (fun a b => (a ^ i * c) * b ^ j) =
        L (fun a => a ^ i) * (c * L (fun b => b ^ j)) := by
      change L (fun a => L ((a ^ i * c) • (fun b : ℂ => b ^ j))) = _
      simp only [map_smul, smul_eq_mul]
      have e : (fun a : ℂ => a ^ i * c * L (fun b => b ^ j)) =
          (c * L (fun b => b ^ j)) • (fun a : ℂ => a ^ i) := by
        funext a
        change _ = (c * L (fun b => b ^ j)) * a ^ i
        ring
      rw [e, map_smul, smul_eq_mul, mul_comm]
    let m := 2 * n
    have expansion : (fun a b : ℂ => (a - b) ^ m) =
        ∑ i ∈ Finset.range (m + 1), fun a b : ℂ =>
          (a ^ i * ((-1 : ℂ) ^ (m - i) * (m.choose i : ℂ))) * b ^ (m - i) := by
      funext a b
      simp only [Finset.sum_apply]
      rw [sub_eq_add_neg, add_pow]
      apply Finset.sum_congr rfl
      intro i _
      rw [show -b = (-1 : ℂ) * b by ring, mul_pow]
      ring
    have value : B (fun a b : ℂ => (a - b) ^ m) =
        ((2 : ℂ) * n) ^ 2 * ((-1 : ℂ) ^ n * (m.choose n : ℂ)) := by
      rw [expansion, map_sum, Finset.sum_eq_single n]
      · rw [sep, show m - n = n by dsimp only [m]; omega]
        simp [moment n le_rfl] <;> ring
      · intro i _ hi
        by_cases hil : i < n
        · rw [sep, moment i hil.le]
          simp [hil.ne]
        · have hj : m - i < n := by dsimp only [m]; omega
          rw [sep, moment (m - i) hj.le]
          simp [hj.ne]
      · intro hmem
        exact (hmem (Finset.mem_range.mpr (by dsimp only [m]; omega))).elim
    have upper : ‖B (fun a b : ℂ => (a - b) ^ m)‖ ≤
        (2 * (n : ℝ)) * ((2 * (n : ℝ)) * d ^ m) := by
      change ‖L (fun a : ℂ => L (fun b : ℂ => (a - b) ^ m))‖ ≤ _
      apply ln
      intro a ha
      apply ln
      intro b hb
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (bound ha hb) m
    have hscaled : (2 * (n : ℝ)) ^ 2 * (m.choose n : ℝ) ≤
        (2 * (n : ℝ)) ^ 2 * d ^ m := by
      calc
        _ = ‖B (fun a b : ℂ => (a - b) ^ m)‖ := by
          rw [value]
          norm_num [norm_mul, norm_pow] <;> ring
        _ ≤ _ := upper
        _ = _ := by ring
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    change (m.choose n : ℝ) ≤ d ^ m
    apply le_of_not_gt
    intro hgt
    exact (not_lt_of_ge hscaled) (mul_lt_mul_of_pos_left hgt (by positivity))
  have central (n : ℕ) : (2 : ℝ) ^ (2 * n) ≤
      (2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ) := by
    calc
      _ = ∑ i ∈ Finset.range (2 * n + 1), ((2 * n).choose i : ℝ) := by
        simpa only [one_add_one_eq_two, one_pow, mul_one, one_mul] using
          (add_pow (1 : ℝ) 1 (2 * n))
      _ ≤ ∑ _i ∈ Finset.range (2 * n + 1), ((2 * n).choose n : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have hm : (2 * n).choose i ≤ (2 * n).choose ((2 * n) / 2) :=
          Nat.choose_le_middle _ _
        rw [show 2 * n / 2 = n by omega] at hm
        exact_mod_cast hm
      _ = _ := by simp [nsmul_eq_mul]
  let r : ℝ := (2 - d) / 2
  have hr : 0 < r := div_pos (sub_pos.mpr hd₂) (by norm_num)
  have hdr : d * (1 + r) ≤ 2 := by
    dsimp only [r]
    nlinarith only [sq_nonneg (d - 2)]
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / r ^ 2)
  let n := f.natDegree * (k + 1)
  have hkn : k + 1 ≤ n := calc
    k + 1 = 1 * (k + 1) := by simp
    _ ≤ n := Nat.mul_le_mul_right _ fn
  have hknR : (k : ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs : 2 < (n : ℝ) * r ^ 2 :=
    (div_lt_iff₀ (show 0 < r ^ 2 by positivity)).mp (lt_of_lt_of_le hk hknR)
  have bern (j : ℕ) : 1 + (j : ℝ) * r ≤ (1 + r) ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, pow_succ]
      calc
        _ ≤ (1 + (j : ℝ) * r) * (1 + r) := by
          nlinarith only [show 0 ≤ (j : ℝ) * r ^ 2 by positivity]
        _ ≤ _ := mul_le_mul_of_nonneg_right ih (by positivity)
  have hlarge : 2 * (n : ℝ) + 1 < (1 + r) ^ (2 * n) := calc
    _ < (1 + (n : ℝ) * r) ^ 2 := by
      nlinarith only [mul_lt_mul_of_pos_left hs hnR, mul_nonneg hnR.le hr.le]
    _ ≤ ((1 + r) ^ n) ^ 2 := pow_le_pow_left₀ (by positivity) (bern n) 2
    _ = _ := by rw [← pow_mul, Nat.mul_comm n 2]
  have hbd : (2 : ℝ) ^ (2 * n) ≤ (2 * (n : ℝ) + 1) * d ^ (2 * n) :=
    (central n).trans
      (mul_le_mul_of_nonneg_left (binBound (k + 1) (by omega)) (by positivity))
  have hup : (1 + r) ^ (2 * n) * (2 : ℝ) ^ (2 * n) ≤
      (2 * (n : ℝ) + 1) * (2 : ℝ) ^ (2 * n) := calc
    _ ≤ (1 + r) ^ (2 * n) * ((2 * (n : ℝ) + 1) * d ^ (2 * n)) :=
      mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = (2 * (n : ℝ) + 1) * (d * (1 + r)) ^ (2 * n) := by
      rw [mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (show 0 ≤ d * (1 + r) by positivity) hdr (2 * n)) (by positivity)
  exact (not_lt_of_ge hup)
    (mul_lt_mul_of_pos_right hlarge (show 0 < (2 : ℝ) ^ (2 * n) by positivity))

end Erdos1046
