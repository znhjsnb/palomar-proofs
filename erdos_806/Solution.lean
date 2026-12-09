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
# Erdos Problem 806: Erdos-Newman Basis Lower Bound (Solution)

*Reference:*
- `FormalConjectures/ErdosProblems/806.lean`
-/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos806

/--
Erdős and Newman [ErNe77] proved that there exist $A\subseteq\{1,\ldots,n\}$ with
$\lvert A\rvert\asymp n^{1/2}$ such that if $A\subseteq B+B$ then
$\lvert B\rvert \gg \frac{\log\log n}{\log n}n^{1/2}$.
-/
theorem erdos_806.variants.erdos_newman : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 n ∧ c * √n ≤ A.card ∧ (A.card : ℝ) ≤ √n ∧
      ∀ B : Finset ℤ, A.map Nat.castEmbedding ⊆ B + B →
        c * Real.log (Real.log n) / Real.log n * √n ≤ B.card := by
  classical
  refine ⟨1 / 4, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (16 : ℕ),
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_gt_atTop (1 : ℝ))] with n hn hL
  let s := Real.sqrt n
  let L := Real.log n
  change 1 < L at hL
  have hL0 : 0 < L := lt_trans zero_lt_one hL
  have hll := Real.log_pos hL
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  letI : NeZero n := ⟨by omega⟩
  have hs : 4 ≤ s := calc
    (4 : ℝ) = √(16 : ℝ) := by norm_num
    _ ≤ s := Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = n := Real.sq_sqrt hn0.le
  let m := Nat.floor (s / 2)
  let t := Nat.floor ((1 / 4 : ℝ) * Real.log L / L * s)
  have hm : (m : ℝ) ≤ s / 2 := Nat.floor_le (by positivity)
  have hm' : s / 4 < (m : ℝ) := by
    have h : s / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [h, hs]
  have ht : (t : ℝ) ≤ 1 / 4 * Real.log L / L * s := Nat.floor_le (by positivity)
  have htL : (t : ℝ) * L ≤ s / 4 * Real.log L := calc
    _ ≤ (1 / 4 * Real.log L / L * s) * L := mul_le_mul_of_nonneg_right ht hL0.le
    _ = _ := by field_simp [ne_of_gt hL0] <;> ring
  have hnL : (n : ℝ) ^ t < L ^ m := by
    apply (Real.log_lt_log_iff (pow_pos hn0 _) (pow_pos hL0 _)).mp
    simp only [Real.log_pow]
    exact htL.trans_lt (mul_lt_mul_of_pos_right hm' hll)
  have hlog : Real.log L ≤ 2 * √L := by
    have h : Real.log ((√L) ^ 2) = 2 * Real.log (√L) := by rw [Real.log_pow] <;> norm_num
    rw [Real.sq_sqrt hL0.le] at h
    linarith only [h, Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hL0)]
  have hts : (t : ℝ) * √L ≤ s := by
    apply (mul_le_mul_iff_of_pos_right (Real.sqrt_pos.2 hL0)).mp
    rw [mul_assoc, ← pow_two, Real.sq_sqrt hL0.le]
    nlinarith only [htL, mul_le_mul_of_nonneg_left hlog hs0, mul_nonneg hs0 (Real.sqrt_nonneg L)]
  have ht2 : (t : ℝ) * t * L ≤ n := calc
    _ = ((t : ℝ) * √L) ^ 2 := by rw [mul_pow, Real.sq_sqrt hL0.le, pow_two]
    _ ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) hts 2
    _ = n := hs2
  have hcount : n ^ t * (t * t) ^ m < n ^ m := by
    have h : (n : ℝ) ^ t * ((t : ℝ) * t) ^ m < (n : ℝ) ^ m := by
      apply (mul_lt_mul_iff_of_pos_right (pow_pos hL0 m)).mp
      calc
        _ = (n : ℝ) ^ t * ((t : ℝ) * t * L) ^ m := by simp only [mul_pow, mul_assoc]
        _ ≤ (n : ℝ) ^ t * (n : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht2 m) (by positivity)
        _ < (n : ℝ) ^ m * L ^ m := by
          simpa only [mul_comm] using mul_lt_mul_of_pos_right hnL (pow_pos hn0 m)
    exact_mod_cast h
  let f (p : (Fin t → ZMod n) × (Fin m → Fin t × Fin t)) (i : Fin m) : ZMod n :=
    p.1 (p.2 i).1 + p.1 (p.2 i).2 - 1
  have hf : ¬ Function.Surjective f := fun h => hcount.not_ge (by
    simpa only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card] using
      Fintype.card_le_of_surjective f h)
  obtain ⟨x, hx⟩ := not_forall.mp hf
  let U := Finset.univ.image fun i : Fin m => (x i).val + 1
  have hI : (Finset.Icc 1 m).card = m := by simp [Nat.card_Icc]
  have hmn : m ≤ n := by
    exact_mod_cast (show (m : ℝ) ≤ (n : ℝ) by nlinarith only [hm, hs, hs2, sq_nonneg (s - 1)])
  refine ⟨Finset.Icc 1 m ∪ U, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h).1, (Finset.mem_Icc.mp h).2.trans hmn⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le _), ZMod.val_lt (x i)⟩
  · have h : (Finset.Icc 1 m).card ≤ (Finset.Icc 1 m ∪ U).card :=
      Finset.card_le_card (by intro a ha; exact Finset.mem_union.mpr (.inl ha))
    rw [hI] at h
    exact (show (1 / 4 : ℝ) * s ≤ m by linarith only [hm']).trans (by exact_mod_cast h)
  · have hu : U.card ≤ m := calc
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := by simp
    have h := Finset.card_union_le (Finset.Icc 1 m) U
    rw [hI] at h
    calc
      _ ≤ (m : ℝ) + m := by exact_mod_cast h.trans (Nat.add_le_add_left hu m)
      _ ≤ s := by linarith only [hm]
  · intro B hB
    by_contra h
    have htB : Fintype.card ↥B ≤ t := by
      simpa using (show B.card ≤ t from Nat.le_floor (lt_of_not_ge h).le)
    let E := Fintype.equivFin ↥B
    let e (b : B) : Fin t := ⟨(E b).val, (E b).isLt.trans_le htB⟩
    let v (j : Fin t) : ZMod n :=
      if hj : j.val < Fintype.card ↥B then ((E.symm ⟨j.val, hj⟩).val : ZMod n) else 0
    have hv (b : B) : v (e b) = (b.val : ZMod n) := by
      dsimp only [v, e]
      rw [dif_pos (E b).isLt]
      exact congrArg (fun z : B => (z.val : ZMod n)) (E.symm_apply_apply b)
    have hp (i : Fin m) : ∃ q : Fin t × Fin t, v q.1 + v q.2 - 1 = x i := by
      have hi : (x i).val + 1 ∈ Finset.Icc 1 m ∪ U :=
        Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp (hB (Finset.mem_map_of_mem _ hi))
      change a + b = (((x i).val + 1 : ℕ) : ℤ) at hab
      refine ⟨(e ⟨a, ha⟩, e ⟨b, hb⟩), sub_eq_iff_eq_add.mpr ?_⟩
      change v (e ⟨a, ha⟩) + v (e ⟨b, hb⟩) = x i + 1
      simpa [hv, ZMod.natCast_zmod_val] using congrArg (fun z : ℤ => (z : ZMod n)) hab
    choose q hq using hp
    exact hx ⟨(v, q), funext hq⟩

end Erdos806
