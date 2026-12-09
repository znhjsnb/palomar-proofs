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
# Erdős Problem 1047 (Goodman Simple-Roots Counterexample) (Solution)

*Reference:*
- `FormalConjectures/ErdosProblems/1047.lean`
-/

@[expose] public section

open Polynomial

namespace Erdos1047

/-- The sublevel set $\{ z: \lvert f(z)\rvert\leq c\}$ of a polynomial $f\in\mathbb{C}[x]$. -/
def sublevelSet (f : ℂ[X]) (c : ℝ) : Set ℂ := {z : ℂ | ‖f.eval z‖ ≤ c}

/-- The connected components of a set `s ⊆ ℂ`, viewed as subsets of `ℂ`. -/
def componentsIn (s : Set ℂ) : Set (Set ℂ) :=
  {t : Set ℂ | ∃ z ∈ s, t = connectedComponentIn s z}

theorem erdos_1047.variants.goodman_simple_roots :
    ∃ (f : ℂ[X]) (c : ℝ), f.Monic ∧ f.natDegree = 4 ∧ (f.rootSet ℂ).ncard = 4 ∧ 0 < c ∧
      (componentsIn (sublevelSet f c)).ncard = 4 ∧
      ∃ t ∈ componentsIn (sublevelSet f c), ¬ Convex ℝ t := by
  classical
  let f : ℂ[X] := (X - C (-31)) * (X - C (-17)) * (X - C 17) * (X - C 31)
  let R : Finset ℂ := {-31, -17, 17, 31}
  let c : ℝ := 112896 - 1 / 10000000
  let S := sublevelSet f c
  let K := connectedComponentIn S
  have mon : f.Monic := (((monic_X_sub_C _).mul (monic_X_sub_C _)).mul
    (monic_X_sub_C _)).mul (monic_X_sub_C _)
  have hc : 0 < c := by norm_num [c]
  have cardR : R.card = 4 := by norm_num [R, Finset.card_insert_of_notMem]
  refine ⟨f, c, mon, ?_, ?_, hc, ?_⟩
  · dsimp only [f]
    compute_degree <;> norm_num
  · have he : f.rootSet ℂ = (R : Set ℂ) := by
      ext z
      have hadd (n : ℂ) : z + n = 0 ↔ z = -n := by
        constructor <;> intro h <;> linear_combination h
      rw [mem_rootSet_of_ne] <;> first
        | simpa using mon.ne_zero
        | simp [f, R, mul_eq_zero, sub_eq_zero, hadd, or_assoc]
    simpa only [he, Set.ncard_coe_finset] using cardR
  change (componentsIn S).ncard = 4 ∧ ∃ t ∈ componentsIn S, ¬ Convex ℝ t
  let p (x : ℝ) := (x ^ 2 - 625) ^ 2 - 112896
  let P (x y : ℝ) := ((x + 31) ^ 2 + y ^ 2) * ((x + 17) ^ 2 + y ^ 2) *
    ((x - 17) ^ 2 + y ^ 2) * ((x - 31) ^ 2 + y ^ 2)
  have memS (z : ℂ) : z ∈ S ↔ P z.re z.im ≤ c ^ 2 := by
    change ‖f.eval z‖ ≤ c ↔ _
    have h : ‖f.eval z‖ ^ 2 = P z.re z.im := by
      norm_num [f, P, eval_mul, eval_sub, norm_mul, mul_pow, Complex.sq_norm,
        Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im] <;> ring
    rw [← h]
    exact (sq_le_sq₀ (norm_nonneg _) hc.le).symm
  have realmem (x : ℝ) : (x : ℂ) ∈ S ↔ |p x| ≤ c := by
    rw [memS]
    change P x 0 ≤ c ^ 2 ↔ _
    rw [show P x 0 = p x ^ 2 by dsimp only [P, p]; ring]
    simpa only [sq_abs] using sq_le_sq₀ (abs_nonneg (p x)) hc.le
  have down {z : ℂ} (hz : z ∈ S) {y : ℝ} (hy : y ^ 2 ≤ z.im ^ 2) :
      (⟨z.re, y⟩ : ℂ) ∈ S := by
    have hfac (t : ℝ) : t ^ 2 + y ^ 2 ≤ t ^ 2 + z.im ^ 2 :=
      add_le_add (le_refl _) hy
    refine (memS _).2 (le_trans ?_ ((memS _).1 hz))
    change P z.re y ≤ P z.re z.im
    dsimp only [P]
    exact mul_le_mul
      (mul_le_mul
        (mul_le_mul (hfac (z.re + 31)) (hfac (z.re + 17))
          (by positivity) (by positivity))
        (hfac (z.re - 17)) (by positivity) (by positivity))
      (hfac (z.re - 31)) (by positivity) (by positivity)
  have down0 {z : ℂ} (hz : z ∈ S) : (z.re : ℂ) ∈ S :=
    down hz (y := 0) (by simpa using sq_nonneg z.im)
  have join {a b : ℝ} (g : ℝ → ℂ) (hg : Continuous g)
      (h : ∀ u ∈ Set.uIcc a b, g u ∈ S) : K (g a) = K (g b) := by
    let T := g '' Set.uIcc a b
    have ht : IsPreconnected T := isPreconnected_Icc.image g hg.continuousOn
    have ha : g a ∈ T := ⟨a, by simp [Set.uIcc], rfl⟩
    have hb : g b ∈ T := ⟨b, by simp [Set.uIcc], rfl⟩
    have hs : T ⊆ S := by
      rintro _ ⟨u, hu, rfl⟩
      exact h u hu
    have hk : T ⊆ K (g a) := by apply ht.subset_connectedComponentIn <;> assumption
    first | exact connectedComponentIn_eq (hk hb) | exact (connectedComponentIn_eq (hk hb)).symm
  have inc {v w : ℝ} (hv : 0 ≤ v) (h : v ≤ w) : v ^ 2 ≤ w ^ 2 :=
    (sq_le_sq₀ hv (hv.trans h)).2 h
  have dec {v w : ℝ} (hw : w ≤ 0) (h : v ≤ w) : w ^ 2 ≤ v ^ 2 := by
    simpa [sq] using inc (neg_nonneg.mpr hw) (neg_le_neg h)
  have sqbet {a b u : ℝ} (hu : u ∈ Set.uIcc a b)
      (h : 0 ≤ a ∧ 0 ≤ b ∨ a ≤ 0 ∧ b ≤ 0) : u ^ 2 ∈ Set.uIcc (a ^ 2) (b ^ 2) := by
    rw [Set.mem_uIcc] at hu ⊢
    rcases hu with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨inc ha h₁, inc (ha.trans h₁) h₂⟩
    · exact Or.inr ⟨dec hb h₂, dec (h₂.trans hb) h₁⟩
    · exact Or.inr ⟨inc hb h₁, inc (hb.trans h₁) h₂⟩
    · exact Or.inl ⟨dec ha h₂, dec (h₂.trans ha) h₁⟩
  let r (x : ℝ) : ℝ := if x < 0 then (if x ^ 2 < 625 then -17 else -31)
    else (if x ^ 2 < 625 then 17 else 31)
  have sides (x : ℝ) :
      (0 ≤ x ∧ 0 ≤ r x ∨ x ≤ 0 ∧ r x ≤ 0) ∧
      (0 ≤ x ^ 2 - 625 ∧ 0 ≤ (r x) ^ 2 - 625 ∨
        x ^ 2 - 625 ≤ 0 ∧ (r x) ^ 2 - 625 ≤ 0) ∧ p (r x) = 0 := by
    by_cases h : x < 0 <;> by_cases k : x ^ 2 < 625 <;>
      norm_num [r, p, h, k] <;> first | (constructor <;> linarith) | linarith
  have reach {z : ℂ} (hz : z ∈ S) : K z = K (r z.re : ℂ) := by
    trans K (z.re : ℂ)
    · apply join (a := z.im) (b := 0) (fun y : ℝ => (⟨z.re, y⟩ : ℂ)) (by
        first | fun_prop |
          have e (y : ℝ) : (⟨z.re, y⟩ : ℂ) = (z.re : ℂ) + (y : ℂ) * Complex.I := by
            apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
          simp_rw [e]
          fun_prop)
      intro u hu
      apply down hz
      rcases Set.mem_uIcc.mp hu with h | h
      · exact dec h.2 h.1
      · exact inc h.1 h.2
    · apply join (a := z.re) (b := r z.re) (fun x : ℝ => (x : ℂ)) Complex.continuous_ofReal
      intro u hu
      obtain ⟨h₁, h₂, hr⟩ := sides z.re
      have ht : u ^ 2 - 625 ∈ Set.uIcc (z.re ^ 2 - 625) ((r z.re) ^ 2 - 625) := by
        simpa only [Set.mem_uIcc, sub_le_sub_iff_right] using sqbet hu h₁
      obtain ⟨hl, hh⟩ := abs_le.mp ((realmem _).1 (down0 hz))
      apply (realmem _).2
      apply abs_le.mpr
      dsimp only [p] at hl hh hr ⊢
      rcases Set.mem_uIcc.mp (sqbet ht h₂) with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;>
        constructor <;> linarith only [hl, hh, hr, h₃, h₄, hc]
  have barrier {z : ℂ} (hz : z ∈ S) : z.re ≠ 0 ∧ z.re ^ 2 - 625 ≠ 0 := by
    obtain ⟨hl, hh⟩ := abs_le.mp ((realmem _).1 (down0 hz))
    dsimp only [p] at hl hh
    constructor
    · intro h; rw [h] at hh; norm_num [c] at hh
    · intro h; rw [h] at hl; norm_num [c] at hl
  have ksub {z : ℂ} : K z ⊆ S := by apply connectedComponentIn_subset
  have kmem {z : ℂ} (hz : z ∈ S) : z ∈ K z := by apply mem_connectedComponentIn <;> assumption
  have sign_eq {z w : ℂ} (hz : z ∈ S) (hw : w ∈ K z) (g : ℂ → ℝ)
      (hg : Continuous g) (hn : ∀ x ∈ S, g x ≠ 0) : g z < 0 ↔ g w < 0 := by
    have hp : IsPreconnected (K z) := by apply isPreconnected_connectedComponentIn
    have cover : K z ⊆ {x | g x < 0} ∪ {x | 0 < g x} :=
      fun x hx => lt_or_gt_of_ne (hn x (ksub hx))
    have cut {u v : ℂ} (hu : u ∈ K z) (hv : v ∈ K z) (h : g u < 0) : g v < 0 := by
      by_contra! hv'
      obtain ⟨q, hq⟩ := hp {x | g x < 0} {x | 0 < g x}
        (isOpen_lt hg continuous_const) (isOpen_lt continuous_const hg)
        cover ⟨u, hu, h⟩ ⟨v, hv, lt_of_le_of_ne hv' (hn v (ksub hv)).symm⟩
      have hboth : g q < 0 ∧ 0 < g q := by
        first
        | exact hq.2
        | simp only [Set.mem_inter_iff, Set.mem_setOf_eq] at hq
          tauto
      linarith only [hboth.1, hboth.2]
    exact ⟨cut (kmem hz) hw, cut hw (kmem hz)⟩
  have rmem (x : ℝ) : (r x : ℂ) ∈ R := by
    by_cases h : x < 0 <;> by_cases k : x ^ 2 < 625 <;> norm_num [r, R, h, k]
  have fixed {z : ℂ} (hz : z ∈ R) : (r z.re : ℂ) = z ∧ z ∈ S := by
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> norm_num [r, memS, P, c]
  constructor
  · have he : componentsIn S = K '' (R : Set ℂ) := by
      ext t
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨_, rmem z.re, (reach hz).symm⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, (fixed hz).2, rfl⟩
    have inj : Set.InjOn K (R : Set ℂ) := by
      intro z hz w hw e
      have hw' : w ∈ K z := by rw [e]; exact kmem (fixed hw).2
      have h₁ := sign_eq (fixed hz).2 hw' Complex.re Complex.continuous_re
        (fun x hx => (barrier hx).1)
      have h₂ := sign_eq (fixed hz).2 hw' (fun x => x.re ^ 2 - 625) (by fun_prop)
        (fun x hx => (barrier hx).2)
      change (z.re ^ 2 - 625 < 0 ↔ w.re ^ 2 - 625 < 0) at h₂
      simp only [sub_neg] at h₂
      calc
        z = (r z.re : ℂ) := (fixed hz).1.symm
        _ = (r w.re : ℂ) := by simp only [r, h₁, h₂]
        _ = w := (fixed hw).1
    have hi : (K '' (R : Set ℂ)).ncard = (R : Set ℂ).ncard := inj.ncard_image
    simpa only [he, hi, Set.ncard_coe_finset] using cardR
  · let a : ℂ := ⟨25 - 1 / 100000, 0⟩
    let b : ℂ := ⟨249 / 10, 1003 / 10000⟩
    have ha : a ∈ S := (memS a).2 (by norm_num [a, P, c])
    have hb : b ∈ S := (memS b).2 (by norm_num [b, P, c])
    have he : K b = K a := by rw [reach hb, reach ha] <;> norm_num [r, a, b]
    refine ⟨K a, ⟨a, ha, rfl⟩, fun h => ?_⟩
    have hm : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ K a :=
      h (kmem ha) (he ▸ kmem hb) (by norm_num) (by norm_num) (by norm_num)
    have hout := (memS _).1 (ksub hm)
    first
    | norm_num [P, c, a, b, Complex.add_re, Complex.add_im, Complex.smul_re,
        Complex.smul_im, smul_eq_mul] at hout
      done
    | norm_num [P, c, a, b, Complex.real_smul, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.inv_re, Complex.inv_im,
        Complex.normSq_apply] at hout

end Erdos1047
