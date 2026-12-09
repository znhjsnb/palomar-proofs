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
# Erdos Problem 1195: Infinite-Measure Integer-Ratio-Free Set (Solution)

*Reference:*
- `FormalConjectures/ErdosProblems/1195.lean`
-/

@[expose] public section

open Filter MeasureTheory

namespace Erdos1195

/-- `IntegerRatioFree S` says that $x/y$ is not an integer for all distinct $x,y\in S$. Negative
integers are included. Since `x / 0 = 0` in Lean, a set with at least two points cannot contain
`0`; this does not affect measures. -/
def IntegerRatioFree (S : Set ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → x ≠ y → ∀ z : ℤ, x / y ≠ z

/--
Schmidt [Sc69] asked whether such a set exists. Haight [Ha70] constructed a measurable set
$E\subset(0,\infty)$ of infinite Lebesgue measure such that $x_1/x_2$ is never an integer for
distinct $x_1,x_2\in E$, and Szemerédi [Sz71] independently constructed such a set.
-/
theorem erdos_1195.variants.exists_set :
    ∃ S : Set ℝ, MeasurableSet S ∧ S ⊆ Set.Ioi 0 ∧ volume S = ⊤ ∧ IntegerRatioFree S := by
  classical
  have hprimes : ¬ Summable (fun p : Nat.Primes ↦ 1 / (p.val : ℝ)) := by
    first
    | simpa only [one_div] using Nat.Primes.not_summable_one_div
  have block (n b : ℕ) : ∃ (c : ℕ) (U V : Set ℝ),
      b < c ∧ MeasurableSet U ∧ MeasurableSet V ∧
      (∀ x ∈ U, (b : ℝ) + 1 < x ∧ x ≤ c) ∧
      (n : ENNReal) ≤ volume U ∧ volume V ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) ∧
      ∀ x ∈ U, ∀ y : ℝ, 1 ≤ y → ∀ k : ℕ, x = y * k →
        y ∈ U ∨ y ≤ b → x = y ∨ y ∈ V := by
    let e := (1 / 2 : ℝ) ^ n
    let d := e / ((b : ℝ) + 3)
    have hb0 : 0 ≤ (b : ℝ) := Nat.cast_nonneg _
    have hb3 : 0 < (b : ℝ) + 3 := by positivity
    have he : 0 < e := by dsimp [e]; positivity
    have he1 : e ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hd : 0 < d := div_pos he hb3
    have hd1 : d ≤ 1 := (div_le_iff₀ hb3).2 (by linarith only [he1, hb0])
    have hbound : ¬ ∀ P : Finset Nat.Primes,
        (∑ p ∈ P, 1 / (p.val : ℝ)) ≤ (n : ℝ) / d := by
      intro h
      exact hprimes (summable_of_sum_le (fun _ ↦ by positivity) h)
    simp only [not_forall, not_le] at hbound
    obtain ⟨P, hP⟩ := hbound
    let N := P.sup (fun p ↦ p.val) + 1
    have hN : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (0 : ℝ) < N := by linarith only [hNr]
    let L := ((b : ℝ) + 2) * N
    let c := (b + 3) * N
    have hc : (c : ℝ) = ((b : ℝ) + 3) * N := by simp [c]
    have hup : L + d ≤ c := by
      rw [hc]
      dsimp only [L]
      nlinarith only [hd1, hNr]
    let A (p : Nat.Primes) := Set.Ioo (L / (p.val : ℝ)) ((L + d) / (p.val : ℝ))
    have hA {p : Nat.Primes} {x : ℝ} :
        x ∈ A p ↔ L < x * p.val ∧ x * p.val < L + d := by
      have h : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
      exact and_congr (div_lt_iff₀ h) (lt_div_iff₀ h)
    have hAb {p : Nat.Primes} (hp : p ∈ P) {x : ℝ} (hx : x ∈ A p) :
        (b : ℝ) + 1 < x ∧ x ≤ c := by
      have hs : p.val ≤ P.sup (fun q ↦ q.val) := Finset.le_sup hp
      have hpN : (p.val : ℝ) ≤ N := by
        exact_mod_cast (show p.val ≤ N by dsimp only [N]; omega)
      have hp1 : (1 : ℝ) ≤ p.val := by exact_mod_cast (show 1 ≤ p.val from p.property.pos)
      have hx0 : 0 ≤ x :=
        (show 0 ≤ L / (p.val : ℝ) by dsimp only [L]; positivity).trans hx.1.le
      obtain ⟨hl, hu⟩ := hA.mp hx
      constructor
      · by_contra! h
        have hm := mul_le_mul h hpN (Nat.cast_nonneg _) (show 0 ≤ (b : ℝ) + 1 by positivity)
        dsimp only [L] at hl
        nlinarith only [hm, hl, hN0]
      · linarith only [mul_le_mul_of_nonneg_left hp1 hx0, hu, hup]
    have uniq {x : ℝ} (hx : 1 ≤ x) {i j : ℕ}
        (hi : L < x * i ∧ x * i < L + d) (hj : L < x * j ∧ x * j < L + d) : i = j := by
      have aux {r s : ℕ} (h : r < s) (hr : L < x * r) (hs : x * s < L + d) : False := by
        have hh : (r : ℝ) + 1 ≤ s := by exact_mod_cast (Nat.succ_le_of_lt h)
        have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ x by linarith only [hx])
        nlinarith only [hm, hr, hs, hx, hd1]
      by_contra h
      exact (lt_or_gt_of_ne h).elim (fun h ↦ aux h hi.1 hj.2) (fun h ↦ aux h hj.1 hi.2)
    let U := ⋃ p ∈ P, A p
    let W (i : Fin c) := Set.Ioo (L / (i.val : ℝ)) (L / (i.val : ℝ) + d / N)
    let V := ⋃ i, W i
    have memU {x : ℝ} : x ∈ U ↔ ∃ p ∈ P, x ∈ A p := by simp [U]
    have disj : Set.PairwiseDisjoint (↑P : Set Nat.Primes) A := by
      intro p hp q hq hne
      apply Set.disjoint_left.mpr
      intro x hx hy
      exact hne (Subtype.ext (uniq (by linarith only [(hAb hp hx).1, hb0])
        (hA.mp hx) (hA.mp hy)))
    have hsum : volume U = ∑ p ∈ P, volume (A p) := by
      change volume (⋃ p ∈ P, A p) = _
      have hm (p : Nat.Primes) (_ : p ∈ P) : MeasurableSet (A p) := measurableSet_Ioo
      first
      | exact measure_biUnion_finset disj hm
      | exact measure_biUnion_finset P disj hm
    have volA (p : Nat.Primes) : volume (A p) = ENNReal.ofReal (d * (1 / (p.val : ℝ))) := by
      simp only [A, Real.volume_Ioo]
      congr 1 <;> ring
    have hsize : (n : ENNReal) ≤ volume U := by
      calc
        (n : ENNReal) = ENNReal.ofReal (n : ℝ) := by simp
        _ ≤ ENNReal.ofReal (d * ∑ p ∈ P, 1 / (p.val : ℝ)) := ENNReal.ofReal_le_ofReal (by
          rw [mul_comm d]
          exact ((div_lt_iff₀ hd).mp hP).le)
        _ = ∑ p ∈ P, volume (A p) := by
          simp_rw [volA]
          rw [Finset.mul_sum]
          exact ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity
        _ = volume U := hsum.symm
    have hsmall : volume V ≤ ENNReal.ofReal e := by
      calc
        volume V ≤ ∑' i : Fin c, volume (W i) := measure_iUnion_le _
        _ = ENNReal.ofReal e := by
          have heq : (c : ℝ) * (d / N) = e := by
            rw [hc]
            dsimp only [d]
            field_simp [hb3.ne', hN0.ne'] <;> ring
          simpa [W, Real.volume_Ioo, tsum_fintype, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg c)] using congrArg ENNReal.ofReal heq
    refine ⟨c, U, V, ?_, MeasurableSet.iUnion (fun p ↦ MeasurableSet.iUnion
      (fun _ ↦ (measurableSet_Ioo : MeasurableSet (A p)))),
      MeasurableSet.iUnion (fun i ↦ (measurableSet_Ioo : MeasurableSet (W i))),
      ?_, hsize, hsmall, ?_⟩
    · have : b + 3 ≤ c := by simpa [c] using Nat.mul_le_mul_left (b + 3) hN
      omega
    · intro x hx
      obtain ⟨p, hp, h⟩ := memU.mp hx
      exact hAb hp h
    · intro x hx y hy k hxy h
      obtain ⟨p, hp, hxp⟩ := memU.mp hx
      let m := k * p.val
      have hm : L < y * m ∧ y * m < L + d := by
        simpa only [m, Nat.cast_mul, ← mul_assoc, ← hxy] using hA.mp hxp
      rcases h with h | h
      · obtain ⟨q, hq, hyq⟩ := memU.mp h
        have heq : k * p.val = q.val := uniq hy hm (hA.mp hyq)
        have hdvd : p.val ∣ q.val := ⟨k, heq.symm.trans (Nat.mul_comm _ _)⟩
        have hpq : p.val = q.val := ((Nat.dvd_prime q.property).mp hdvd).resolve_left p.property.ne_one
        have hk : k = 1 := mul_right_cancel₀ p.property.ne_zero
          (show k * p.val = 1 * p.val by simpa only [one_mul] using heq.trans hpq.symm)
        exact Or.inl (by simpa [hk] using hxy)
      · have hn : (N : ℝ) < m := by
          apply lt_of_not_ge
          intro hh
          have hm' := mul_le_mul h hh (Nat.cast_nonneg m) hb0
          have hlo := hm.1
          dsimp only [L] at hlo
          nlinarith only [hm', hlo, hN0]
        have hm0 := hN0.trans hn
        have hmc : m < c := by
          have hh := mul_le_mul_of_nonneg_right hy (show (0 : ℝ) ≤ m by positivity)
          exact_mod_cast (show (m : ℝ) < c by linarith only [hh, hm.2, hup])
        refine Or.inr (Set.mem_iUnion.mpr ⟨(⟨m, hmc⟩ : Fin c), ?_⟩)
        change L / (m : ℝ) < y ∧ y < L / (m : ℝ) + d / N
        refine ⟨(div_lt_iff₀ hm0).2 hm.1, ((lt_div_iff₀ hm0).2 hm.2).trans_le ?_⟩
        rw [add_div]
        exact add_le_add le_rfl (div_le_div_of_nonneg_left hd.le hN0 hn.le)
  choose c U V hbc hUm hVm hb hu hv hfree using block
  let t : ℕ → ℕ := Nat.rec 0 (fun n b ↦ c n b)
  have ht_succ (n : ℕ) : t (n + 1) = c n (t n) := rfl
  have ht : Monotone t := monotone_nat_of_le_succ fun n ↦ (hbc n (t n)).le
  let T (n : ℕ) : ℝ := (Nat.cast : ℕ → ℝ) (t n)
  have hT : Monotone T := by
    intro i j hij
    dsimp only [T]
    exact_mod_cast (ht hij)
  let B (n : ℕ) := U n (t n)
  let E := ⋃ n, V n (t n)
  let S := (⋃ n, B n) \ E
  have bounds {n : ℕ} {x : ℝ} (hx : x ∈ B n) :
      T n + 1 < x ∧ x ≤ T (n + 1) := by
    simpa only [T, ht_succ] using hb n (t n) x hx
  have mem {x : ℝ} (hx : x ∈ S) : ∃ n, x ∈ B n := Set.mem_iUnion.mp hx.1
  have pos {x : ℝ} (hx : x ∈ S) : 1 < x := by
    obtain ⟨i, hi⟩ := mem hx
    have h0 : 0 ≤ T i := Nat.cast_nonneg (t i)
    linarith only [h0, (bounds hi).1]
  have hE : volume E < ⊤ := by
    have hg : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hg0 (n : ℕ) : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    calc
      volume E ≤ ∑' n, volume (V n (t n)) := measure_iUnion_le _
      _ ≤ ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n) :=
        ENNReal.tsum_le_tsum fun n ↦ hv n (t n)
      _ = ENNReal.ofReal (∑' n : ℕ, (1 / 2 : ℝ) ^ n) := by
        first
        | exact (ENNReal.ofReal_tsum_of_nonneg hg0 hg).symm
        | exact ENNReal.ofReal_tsum_of_nonneg hg0 hg
      _ < ⊤ := by simp
  have hS : volume S = ⊤ := by
    by_contra hs
    have hf : volume S + volume E ≠ ⊤ := by
      first
      | exact ENNReal.add_ne_top.mpr ⟨hs, hE.ne⟩
      | simp [hs, hE.ne]
    obtain ⟨i, hi⟩ := exists_nat_gt (volume S + volume E).toReal
    have sub : B i ⊆ S ∪ E := by
      intro x hx
      by_cases h : x ∈ E
      · exact Or.inr h
      · exact Or.inl ⟨Set.mem_iUnion.mpr ⟨i, hx⟩, h⟩
    have hh : (i : ENNReal) ≤ volume S + volume E :=
      (hu i (t i)).trans ((measure_mono sub).trans (measure_union_le _ _))
    exact (not_le_of_gt hi) (by simpa using ENNReal.toReal_mono hf hh)
  have hratio (x : ℝ) (hx : x ∈ S) (y : ℝ) (hy : y ∈ S) (hne : x ≠ y)
      (z : ℤ) : x / y ≠ (z : ℝ) := by
    intro hz
    have hy0 := zero_lt_one.trans (pos hy)
    have hzpos : (0 : ℝ) < z := by
      rw [← hz]
      exact div_pos (zero_lt_one.trans (pos hx)) hy0
    have hz0 : 0 ≤ z := by exact_mod_cast hzpos.le
    lift z to ℕ using hz0 with k
    have hk : (1 : ℝ) ≤ k := by
      have hk' : 0 < k := by exact_mod_cast hzpos
      exact_mod_cast (show 1 ≤ k from hk')
    have hxy : x = y * k := by simpa [mul_comm] using (div_eq_iff hy0.ne').mp hz
    have hyx : y ≤ x := by
      rw [hxy]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hk hy0.le
    obtain ⟨i, hi⟩ := mem hx
    obtain ⟨j, hj⟩ := mem hy
    have hl : y ∈ B i ∨ y ≤ T i := by
      rcases lt_trichotomy j i with h | rfl | h
      · exact Or.inr ((bounds hj).2.trans (hT (show j + 1 ≤ i from h)))
      · exact Or.inl hj
      · have h' : T (i + 1) ≤ T j := hT (show i + 1 ≤ j from h)
        exfalso
        linarith only [h', hyx, (bounds hj).1, (bounds hi).2]
    exact (hfree i (t i) x hi y (pos hy).le k hxy hl).elim hne
      (fun h ↦ hy.2 (Set.mem_iUnion.mpr ⟨i, h⟩))
  refine ⟨S, (MeasurableSet.iUnion fun n ↦ hUm n (t n)).diff
    (MeasurableSet.iUnion fun n ↦ hVm n (t n)), ?_, hS, ?_⟩
  · intro x hx
    exact zero_lt_one.trans (pos hx)
  · first
    | exact hratio
    | simpa [IntegerRatioFree, eq_comm] using hratio
    | unfold IntegerRatioFree
      try simp only [Set.mem_range, not_exists]
      intros
      solve_by_elim [hratio, Eq.symm]

end Erdos1195
