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
# Erdős Problem 856 (Upper Bound) (Solution)

*Reference:*
- `FormalConjectures/ErdosProblems/856.lean`
-/

@[expose] public section

open Filter Asymptotics

namespace Erdos856

/-- A finite set `A` of natural numbers contains `k` distinct elements with the same pairwise least
common multiple: there is a subset `S ⊆ A` of size `k` and a number `L` such that
`lcm a b = L` for all distinct `a, b ∈ S`. -/
def HasEqualLcmTuple (k : ℕ) (A : Finset ℕ) : Prop :=
  ∃ S : Finset ℕ, S ⊆ A ∧ S.card = k ∧ ∃ L : ℕ, ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Nat.lcm a b = L

/-- $f_k(N)$ is the maximum of $\sum_{n \in A} 1/n$ over all $A \subseteq \{1, \ldots, N\}$ that
contain no `k` distinct elements with the same pairwise least common multiple. -/
noncomputable def f (k N : ℕ) : ℝ :=
  sSup {s : ℝ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ ¬ HasEqualLcmTuple k A ∧
    s = ∑ n ∈ A, (n : ℝ)⁻¹}

theorem erdos_856.variants.erdos_upper (k : ℕ) (hk : 3 ≤ k) :
    ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop, f k N ≤ C * (Real.log N / Real.log (Real.log N)) := by
  classical
  let H (s : Finset ℕ) : ℝ := ∑ n ∈ s, (n : ℝ)⁻¹
  have hpos (s : Finset ℕ) : 0 ≤ H s := Finset.sum_nonneg fun _ _ => by positivity
  have hmono {s t : Finset ℕ} (h : s ⊆ t) : H s ≤ H t :=
    Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity
  have hscale (p : ℕ) (hp : p ≠ 0) (s : Finset ℕ) :
      H (s.image (p * ·)) = (p : ℝ)⁻¹ * H s := by
    unfold H
    rw [Finset.sum_image]
    · rw [Finset.mul_sum]
      simp [mul_inv_rev, mul_comm]
    · intro a _ b _ h
      exact mul_left_cancel₀ hp h
  have hbounds (n : ℕ) : Real.log ((n : ℝ) + 1) ≤ H (Finset.Icc 1 n) ∧
      H (Finset.Icc 1 n) ≤ 1 + Real.log n := by
    have step (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
        Real.log x - Real.log y ≤ (x - y) * y⁻¹ := calc
      _ = Real.log (x / y) := (Real.log_div hx.ne' hy.ne').symm
      _ ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hx hy)
      _ = _ := by field_simp [hy.ne'] <;> ring
    have he : Finset.Icc 1 0 = (∅ : Finset ℕ) := by decide
    induction n with
    | zero => norm_num [H, he]
    | succ n ih =>
      have hi : Finset.Icc 1 n.succ = insert n.succ (Finset.Icc 1 n) := by
        ext i
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hn : n.succ ∉ Finset.Icc 1 n := by simp [Finset.mem_Icc]
      have hr : H (Finset.Icc 1 n.succ) = ((n : ℝ) + 1)⁻¹ + H (Finset.Icc 1 n) := by
        simp [H, hi, hn]
      have hp : 0 < (n : ℝ) + 1 := by positivity
      simp only [hr, Nat.cast_succ]
      constructor
      · linarith only [ih.1, step ((n : ℝ) + 1 + 1) _ (by positivity) hp]
      · by_cases hz : n = 0
        · subst n
          norm_num [H, he]
        · linarith only [ih.2, step (n : ℝ) _ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)) hp]
  have hk0 : 0 < k := by omega
  have ht : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨6 * (k : ℝ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), ht.eventually (eventually_gt_atTop (1 : ℝ))]
    with N hN hlog
  let U := Finset.Icc 1 N
  let P := U.filter Nat.Prime
  let R (s : Finset ℕ) := U.filter fun n => ∀ p ∈ s, ¬ p ∣ n
  have sieve (s : Finset ℕ) : s ⊆ P → H U ≤ Real.exp (2 * H s) * H (R s) := by
    induction s using Finset.induction_on with
    | empty => simp [H, R]
    | @insert p s hps ih =>
      intro hs
      have hp : p.Prime := (Finset.mem_filter.mp (hs (Finset.mem_insert_self p s))).2
      have hd : (R s).filter (fun n => p ∣ n) ⊆ (R s).image (p * ·) := by
        intro n hn
        obtain ⟨hn, d, rfl⟩ := Finset.mem_filter.mp hn
        obtain ⟨hu, hr⟩ := Finset.mem_filter.mp hn
        obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hu
        have hdiv : d ∣ p * d := ⟨p, mul_comm _ _⟩
        have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simpa using hl)
        exact Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hd0, (Nat.le_of_dvd hl hdiv).trans hu⟩,
           fun q hq h => hr q hq (dvd_trans h hdiv)⟩, rfl⟩
      have hf : R (insert p s) = (R s).filter (fun n => ¬ p ∣ n) := by
        ext n
        simp [R, and_assoc, and_left_comm, and_comm]
      have hm : H (R s) ≤ H (R (insert p s)) + (p : ℝ)⁻¹ * H (R s) := calc
        _ = H (R (insert p s)) + H ((R s).filter (fun n => p ∣ n)) := by
          rw [hf]
          simp only [H, Finset.sum_filter, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun n _ => by by_cases h : p ∣ n <;> simp [h]
        _ ≤ _ := by
          rw [← hscale p hp.ne_zero (R s)]
          exact add_le_add le_rfl (hmono hd)
      have hh : 2 * (p : ℝ)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (show 0 < (p : ℝ) from Nat.cast_pos.mpr hp.pos), one_mul]
        exact_mod_cast hp.two_le
      have htwo : H (R s) ≤ 2 * H (R (insert p s)) := by
        linarith only [hm, mul_le_mul_of_nonneg_right hh (hpos (R s))]
      have hstep : H (R s) ≤ Real.exp (2 * (p : ℝ)⁻¹) * H (R (insert p s)) := by
        linarith only [hm, mul_le_mul_of_nonneg_left htwo (show 0 ≤ (p : ℝ)⁻¹ by positivity),
          mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * (p : ℝ)⁻¹)) (hpos (R (insert p s)))]
      calc
        _ ≤ Real.exp (2 * H s) * H (R s) :=
          ih (by intro q hq; exact hs (Finset.mem_insert_of_mem hq))
        _ ≤ Real.exp (2 * H s) * (Real.exp (2 * (p : ℝ)⁻¹) * H (R (insert p s))) :=
          mul_le_mul_of_nonneg_left hstep (Real.exp_pos _).le
        _ = _ := by rw [← mul_assoc, ← Real.exp_add]; simp [H, hps, mul_add, add_comm]
  have hrough : R P ⊆ {1} := by
    intro n hn
    obtain ⟨hu, hr⟩ := Finset.mem_filter.mp hn
    rw [Finset.mem_singleton]
    by_contra h
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h
    have hb := Finset.mem_Icc.mp hu
    exact hr p (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hp.pos, (Nat.le_of_dvd hb.1 hd).trans hb.2⟩, hp⟩) hd
  have hN0 : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hLL : Real.log (Real.log N) ≤ 2 * H P := by
    rw [← Real.log_exp (2 * H P)]
    apply Real.log_le_log (lt_trans zero_lt_one hlog)
    calc
      Real.log (N : ℝ) ≤ Real.log ((N : ℝ) + 1) := Real.log_le_log hN0 (by linarith)
      _ ≤ H U := (hbounds N).1
      _ ≤ Real.exp (2 * H P) * H (R P) := sieve P (Finset.Subset.refl _)
      _ ≤ Real.exp (2 * H P) * H {1} := mul_le_mul_of_nonneg_left (hmono hrough) (Real.exp_pos _).le
      _ = _ := by simp [H]
  let V := Finset.Icc 1 (N * N)
  have hV : H V ≤ 3 * Real.log N := by
    change H (Finset.Icc 1 (N * N)) ≤ _
    have h := (hbounds (N * N)).2
    rw [Nat.cast_mul, Real.log_mul hN0.ne' hN0.ne'] at h
    linarith only [h, hlog]
  unfold f
  apply csSup_le
  · refine ⟨0, ∅, by simp, ?_, by simp⟩
    rintro ⟨s, hs, hc, -⟩
    have he : s = ∅ := by simpa using hs
    exact hk0.ne (by simpa [he] using hc)
  · rintro x ⟨A, hA, hfree, rfl⟩
    let B (m : ℕ) := A.filter fun a => m ∈ P.image (a * ·)
    have hcard (m : ℕ) : (B m).card ≤ k := by
      by_contra! h
      obtain ⟨s, hs, hc⟩ := Finset.exists_subset_card_eq h.le
      have hsA : s ⊆ A := by intro a ha; exact (Finset.mem_filter.mp (hs ha)).1
      have parent {a : ℕ} (ha : a ∈ s) : ∃ p : ℕ, p.Prime ∧ a * p = m := by
        obtain ⟨p, hp, he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (hs ha)).2
        exact ⟨p, (Finset.mem_filter.mp hp).2, he⟩
      refine hfree ⟨s, hsA, hc, m, ?_⟩
      intro a ha b hb hab
      obtain ⟨p, hp, hap⟩ := parent ha
      obtain ⟨q, hq, hbq⟩ := parent hb
      obtain ⟨t, ht⟩ := Nat.lcm_dvd (show a ∣ m from ⟨p, hap.symm⟩)
        (show b ∣ m from ⟨q, hbq.symm⟩)
      have hd {u r : ℕ} (hu : u ∈ s) (hr : u * r = m) (hdvd : u ∣ a.lcm b) : t ∣ r := by
        obtain ⟨z, hz⟩ := hdvd
        have hu0 : 0 < u := (Finset.mem_Icc.mp (hA (hsA hu))).1
        refine ⟨z, mul_left_cancel₀ hu0.ne' ?_⟩
        rw [hr, ht, hz]
        ac_rfl
      by_cases ht1 : t = 1
      · simpa [ht1] using ht.symm
      · have htp := ((Nat.dvd_prime hp).mp (hd ha hap (Nat.dvd_lcm_left a b))).resolve_left ht1
        have htq := ((Nat.dvd_prime hq).mp (hd hb hbq (Nat.dvd_lcm_right a b))).resolve_left ht1
        have he : a * q = b * q := by simpa only [htp.symm.trans htq] using hap.trans hbq.symm
        exact (hab (mul_right_cancel₀ hq.ne_zero he)).elim
    have him {a : ℕ} (ha : a ∈ A) : P.image (a * ·) ⊆ V := by
      intro m hm
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
      have hab := Finset.mem_Icc.mp (hA ha)
      have hpb := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hab.1 hpb.1, Nat.mul_le_mul hab.2 hpb.2⟩
    have hinc : H A * H P ≤ (k : ℝ) * H V := calc
      _ = ∑ a ∈ A, ∑ m ∈ V, if m ∈ P.image (a * ·) then (m : ℝ)⁻¹ else 0 := by
        change (∑ a ∈ A, (a : ℝ)⁻¹) * H P = _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a ha
        have he : V.filter (fun m => m ∈ P.image (a * ·)) = P.image (a * ·) := by
          ext m
          simp only [Finset.mem_filter]
          exact ⟨And.right, fun h => ⟨him ha h, h⟩⟩
        rw [← Finset.sum_filter, he]
        exact (hscale a (show 0 < a from (Finset.mem_Icc.mp (hA ha)).1).ne' P).symm
      _ = ∑ m ∈ V, ∑ a ∈ B m, (m : ℝ)⁻¹ := by
        rw [Finset.sum_comm]
        simp only [B, Finset.sum_filter]
      _ ≤ _ := by
        change _ ≤ (k : ℝ) * ∑ m ∈ V, (m : ℝ)⁻¹
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro m _
        simpa only [Finset.sum_const, nsmul_eq_mul] using mul_le_mul_of_nonneg_right
          (show ((B m).card : ℝ) ≤ k by exact_mod_cast hcard m) (show 0 ≤ (m : ℝ)⁻¹ by positivity)
    change H A ≤ 6 * (k : ℝ) * (Real.log N / Real.log (Real.log N))
    rw [← mul_div_assoc, le_div_iff₀ (Real.log_pos hlog)]
    linarith only [mul_le_mul_of_nonneg_left hLL (hpos A), hinc,
      mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

end Erdos856
