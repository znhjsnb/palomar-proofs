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

public import Mathlib

/-!
# Erdős Problem 1084

*References:*
- [erdosproblems.com/1084](https://www.erdosproblems.com/1084)
- [Ha74b] Harborth, Heiko, Lösung zu Problem 664A. Elem. Math. (1974), 14--15.

Let `f_2(n)` be the maximum number of pairs of points at distance exactly `1`
among any set of `n` points in `ℝ²`, under the condition that all pairwise
distances are at least `1`.

Estimate the growth of `f_2(n)`.

Status: open.
-/

@[expose] public section


namespace Metric

/-- A set `s` is `≥ ε`-separated if its elements are pairwise at distance greater or equal to
 `ε` from each other. -/
def IsSeparated' {X : Type*} [PseudoEMetricSpace X]
    (ε : ENNReal) (s : Set X) : Prop := s.Pairwise (ε ≤ edist · ·)

end Metric

open Finset Filter Metric Real
open scoped Classical

/-- The number of pairs of points of a finite set `s` in a metric space that are distance 1 apart. -/
noncomputable def unitDistNum {X : Type*} [MetricSpace X] (s : Finset X) : ℕ :=
  #{p ∈ s.sym2 | dist p.out.1 p.out.2 = 1}

scoped[EuclideanGeometry] notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)

open scoped EuclideanGeometry

namespace Erdos1084
variable {n : ℕ}

/-- The maximal number of pairs of points which are distance 1 apart that a set of `n` 1-separated
points in `ℝ^d` make. -/

noncomputable def f (d n : ℕ) : ℕ :=
  ⨆ (s : Finset (ℝ^ d)) (_ : s.card = n) (_ : IsSeparated' 1 (s : Set (ℝ^ d))), unitDistNum s

/-- Erdős showed that there is some constant $c > 0$ such that $f_2(n) < 3n - c n^{1/2}$. -/
theorem erdos_1084.variants.upper_d2 : ∃ c > (0 : ℝ), ∀ n > 0, f 2 n < 3 * n - c * sqrt n := by
  classical
  suffices bound : ∀ s : Finset (ℝ^ 2), IsSeparated' 1 (↑s : Set (ℝ^ 2)) →
      (unitDistNum s : ℝ) ≤ 3 * (s.card : ℝ) - sqrt s.card by
    refine ⟨1 / 2, by norm_num, ?_⟩
    intro n hn
    have hn₁ : (1 : ℝ) ≤ n := by
      exact_mod_cast (show 1 ≤ n by omega)
    have hp : 0 ≤ 3 * (n : ℝ) - sqrt n := by
      nlinarith only [hn₁, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ)),
        sq_nonneg (sqrt (n : ℝ) - 1)]
    have hf : f 2 n ≤ ⌊3 * (n : ℝ) - sqrt n⌋₊ := by
      unfold f
      refine ciSup_le' fun s => ciSup_le' fun e => ciSup_le' fun h => ?_
      apply Nat.le_floor
      simpa only [e] using bound s h
    have hr : (f 2 n : ℝ) ≤ (⌊3 * (n : ℝ) - sqrt n⌋₊ : ℝ) := by
      exact_mod_cast hf
    have ht : (f 2 n : ℝ) < 3 * (n : ℝ) - 1 / 2 * sqrt n := by
      linarith only [hr, Nat.floor_le hp,
        Real.sqrt_pos.2 (show 0 < (n : ℝ) by exact_mod_cast hn)]
    simpa [Nat.cast_mul] using ht
  have countBound {N e : ℕ} (u m : Fin 3 → ℕ)
      (he : e ≤ ∑ i : Fin 3, u i) (hsz : ∀ i, m i + u i = N)
      (ha : N ≤ m 0 * m 1) :
      (e : ℝ) ≤ 3 * (N : ℝ) - sqrt N := by
    rw [Fin.sum_univ_three] at he
    have h₀ := hsz 0
    have h₁ := hsz 1
    have h₂ := hsz 2
    have hE : e + m 0 + m 1 ≤ 3 * N := by omega
    have hE' : (e : ℝ) + (m 0 : ℝ) + (m 1 : ℝ) ≤ 3 * (N : ℝ) := by
      exact_mod_cast hE
    have hA : (N : ℝ) ≤ (m 0 : ℝ) * (m 1 : ℝ) := by
      exact_mod_cast ha
    have c₀ : 0 ≤ (m 0 : ℝ) := Nat.cast_nonneg _
    have c₁ : 0 ≤ (m 1 : ℝ) := Nat.cast_nonneg _
    have hsq : (N : ℝ) ≤ ((m 0 : ℝ) + (m 1 : ℝ)) ^ 2 := by
      rw [pow_two]
      exact hA.trans (mul_le_mul (le_add_of_nonneg_right c₁)
        (le_add_of_nonneg_left c₀) c₁ (add_nonneg c₀ c₁))
    have hroot := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (add_nonneg c₀ c₁)] at hroot
    linarith only [hE', hroot]
  intro s hs
  let V := ↥s
  let t : ℝ := sqrt (1 / 3)
  have ht : t ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  let X (a : V) : ℝ := a.1 0 - t * a.1 1
  let Y (a : V) : ℝ := 2 * t * a.1 1
  let U (i : Fin 3) (a : V) : ℝ := if i = 0 then X a else if i = 1 then -Y a else X a + Y a
  let W (i : Fin 3) (a : V) : ℝ := if i = 0 then Y a else if i = 1 then X a + Y a else -X a
  let Q (u v : ℝ) := u ^ 2 + u * v + v ^ 2
  have sqdist (i : Fin 3) (a b : V) :
      Q (U i b - U i a) (W i b - W i a) = dist a.1 b.1 ^ 2 := by
    have e : dist a.1 b.1 ^ 2 = (a.1 0 - b.1 0) ^ 2 + (a.1 1 - b.1 1) ^ 2 := by
      simp only [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.norm_eq_abs, sq_abs]
      exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    calc
      Q (U i b - U i a) (W i b - W i a) = Q (X b - X a) (Y b - Y a) := by
        fin_cases i <;> norm_num [U, W, Q] <;> ring
      _ = dist a.1 b.1 ^ 2 := by
        rw [e]
        dsimp only [Q, X, Y]
        linear_combination 3 * (a.1 1 - b.1 1) ^ 2 * ht
  have gap {a b : V} (h : a ≠ b) : 1 ≤ dist a.1 b.1 ^ 2 := by
    have d : (1 : ℝ) ≤ dist a.1 b.1 := by
      simpa [edist_dist, dist_nonneg] using
        ENNReal.toReal_mono (edist_ne_top a.1 b.1) (hs a.2 b.2 (fun e => h (Subtype.ext e)))
    simpa only [pow_two, one_mul] using (mul_le_mul d d zero_le_one dist_nonneg)
  have close {u v w z : ℝ} (hu : 0 < u) (hv : 0 ≤ v) (hw : 0 < w) (hz : 0 ≤ z)
      (e : Q u v = 1) (e' : Q w z = 1) : Q (u - w) (v - z) < 1 := by
    have lower {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (h : Q x y = 1) : 1 ≤ x + y := by
      by_contra! hl
      dsimp only [Q] at h
      nlinarith only [h, mul_nonneg hx.le hy,
        mul_pos (sub_pos.mpr hl) (show 0 < 1 + (x + y) by linarith only [hx, hy])]
    have h := mul_le_mul (lower hu hv e) (lower hw hz e') zero_le_one (add_nonneg hu.le hv)
    dsimp only [Q] at e e' ⊢
    nlinarith only [e, e', h, mul_pos hu hw, mul_nonneg hv hz]
  let R (i : Fin 3) (a b : V) := dist a.1 b.1 = 1 ∧ U i a < U i b ∧ W i a ≤ W i b
  have unit {i : Fin 3} {a b : V} (h : R i a b) :
      Q (U i b - U i a) (W i b - W i a) = 1 := by
    simp only [sqdist, h.1, one_pow]
  have uniq {i : Fin 3} {a b c d : V} (h : R i a b) (h' : R i c d) :
      (a = c → b = d) ∧ (b = d → a = c) := by
    have H := close (sub_pos.mpr h.2.1) (sub_nonneg.mpr h.2.2)
      (sub_pos.mpr h'.2.1) (sub_nonneg.mpr h'.2.2) (unit h) (unit h')
    have cancelRight (x y z : ℝ) : (x - z) - (y - z) = x - y := by ring
    have cancelLeft (x y z : ℝ) : (z - x) - (z - y) = y - x := by ring
    constructor <;> rintro rfl <;> by_contra hne
    · have g := gap (Ne.symm hne)
      rw [← sqdist i d b] at g
      exact (not_lt_of_ge g) (by simpa only [cancelRight] using H)
    · have g := gap hne
      rw [← sqdist i a c] at g
      exact (not_lt_of_ge g) (by simpa only [cancelLeft] using H)
  have orient (a b : V) (d : dist a.1 b.1 = 1) : ∃ i, R i a b ∨ R i b a := by
    have up (p q : V) (hy : Y p < Y q) (hd : dist p.1 q.1 = 1) : ∃ i, R i p q ∨ R i q p := by
      by_cases hx : X p < X q
      · exact ⟨0, Or.inl ⟨hd, hx, hy.le⟩⟩
      by_cases hz : X p + Y p < X q + Y q
      · exact ⟨2, Or.inl ⟨hd, hz, neg_le_neg (le_of_not_gt hx)⟩⟩
      · exact ⟨1, Or.inr ⟨(dist_comm _ _).trans hd, neg_lt_neg hy, le_of_not_gt hz⟩⟩
    rcases lt_trichotomy (Y a) (Y b) with hy | hy | hy
    · exact up a b hy d
    · have hx : X a ≠ X b := by
        intro h
        have e := sqdist 0 a b
        norm_num [U, W, Q, h, hy, d] at e
      rcases lt_or_gt_of_ne hx with h | h
      · exact ⟨0, Or.inl ⟨d, h, hy.le⟩⟩
      · exact ⟨0, Or.inr ⟨(dist_comm _ _).trans d, h, hy.ge⟩⟩
    · obtain ⟨i, h⟩ := up b a hy ((dist_comm _ _).trans d)
      exact ⟨i, h.elim Or.inr Or.inl⟩
  let used (i : Fin 3) : Finset V := Finset.univ.filter fun b => ∃ a, R i a b
  let miss (i : Fin 3) := (used i)ᶜ
  let pred (i : Fin 3) (b : V) := if h : ∃ a, R i a b then h.choose else b
  let edges : Fin 3 → Finset (Sym2 (ℝ^ 2)) := fun i =>
    (used i).image fun b => Sym2.mk ((pred i b).1) (b.1)
  have edge {i : Fin 3} {a b : V} (h : R i a b) : Sym2.mk a.1 b.1 ∈ edges i := by
    have ex : ∃ v, R i v b := ⟨a, h⟩
    have ep : pred i b = a := by
      simpa only [pred, dif_pos ex] using (uniq ex.choose_spec h).2 rfl
    refine Finset.mem_image.mpr ⟨b, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ex⟩
    · change Sym2.mk ((pred i b).1) b.1 = Sym2.mk a.1 b.1
      rw [ep]
  have ec : unitDistNum s ≤ ∑ i : Fin 3, (used i).card := by
    have endpoints (x y : ℝ^ 2) (h : Sym2.mk x y ∈ s.sym2) : x ∈ s ∧ y ∈ s := by
      simpa using h
    calc
      unitDistNum s ≤ (Finset.univ.biUnion edges).card := by
        unfold unitDistNum
        apply Finset.card_le_card
        intro p hp
        obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hp
        let x : ℝ^ 2 := p.out.1
        let y : ℝ^ 2 := p.out.2
        have he : Sym2.mk x y = p := Quot.out_eq p
        have hxy : Sym2.mk x y ∈ s.sym2 := by
          rw [he]
          exact hm
        obtain ⟨hx, hy⟩ := endpoints x y hxy
        let a : V := ⟨x, hx⟩
        let b : V := ⟨y, hy⟩
        obtain ⟨i, hi⟩ := orient a b hd
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
        rw [← he]
        rcases hi with hi | hi
        · exact edge hi
        · rw [Sym2.eq_swap]
          exact edge hi
      _ ≤ ∑ i : Fin 3, (edges i).card := by apply Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_sum fun i _ => by apply Finset.card_image_le
  let O (i : Fin 3) (a b : V) := a = b ∨ X a < X b ∧ (if i = 0 then Y a ≤ Y b else Y b < Y a)
  have adv {i : Fin 3} {a b : V} (hi : i = 0 ∨ i = 1) (h : R i a b) :
      X a < X b ∧ (if i = 0 then Y a ≤ Y b else Y b < Y a) := by
    rcases hi with rfl | rfl
    · exact h.2
    · have e : -Y a < -Y b ∧ X a + Y a ≤ X b + Y b := h.2
      exact ⟨by linarith only [e.1, e.2], neg_lt_neg_iff.mp e.1⟩
  have transO {i : Fin 3} {a b c : V} : O i a b → O i b c → O i a c := by
    rintro (rfl | ⟨hx, hy⟩) h
    · exact h
    rcases h with rfl | ⟨hx', hy'⟩
    · exact Or.inr ⟨hx, hy⟩
    refine Or.inr ⟨hx.trans hx', ?_⟩
    by_cases e : i = 0
    · simp only [if_pos e] at hy hy' ⊢
      exact hy.trans hy'
    · simp only [if_neg e] at hy hy' ⊢
      exact hy'.trans hy
  let step (i : Fin 3) (a : V) := if h : ∃ b, R i a b then h.choose else a
  have step_eq {i : Fin 3} {a b : V} (h : R i a b) : step i a = b := by
    have ex : ∃ v, R i a v := ⟨b, h⟩
    simpa only [step, dif_pos ex] using (uniq ex.choose_spec h).1 rfl
  have walk (i : Fin 3) (hi : i = 0 ∨ i = 1) (k : ℕ) (a : V) : O i a ((step i)^[k] a) := by
    have one (v : V) : O i v (step i v) := by
      by_cases h : ∃ b, R i v b
      · rw [step_eq h.choose_spec]
        exact Or.inr (adv hi h.choose_spec)
      · exact Or.inl (by simp only [step, dif_neg h])
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact transO ih (one _)
  have origin (i : Fin 3) (hi : i = 0 ∨ i = 1) (b : V) :
      ∃ a ∈ miss i, ∃ k : ℕ, (step i)^[k] a = b := by
    let S := Finset.univ.filter fun a : V => ∃ k : ℕ, (step i)^[k] a = b
    have hb : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, rfl⟩
    obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image S X ⟨b, hb⟩
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp ha).2
    refine ⟨a, ?_, k, hk⟩
    apply (show a ∈ miss i ↔ ¬ ∃ v, R i v a by simp [miss, used]).2
    rintro ⟨v, hv⟩
    have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, k + 1, by
      rw [Function.iterate_succ_apply, step_eq hv, hk]⟩
    exact (not_lt_of_ge (hmin v hvS)) (adv hi hv).1
  let root (i : Fin 3) (hi : i = 0 ∨ i = 1) (a : V) : ↥(miss i) :=
    ⟨(origin i hi a).choose, (origin i hi a).choose_spec.1⟩
  have cmp {i : Fin 3} (hi : i = 0 ∨ i = 1) {a b : V} (h : root i hi a = root i hi b) :
      O i a b ∨ O i b a := by
    obtain ⟨j, hj⟩ := (origin i hi a).choose_spec.2
    obtain ⟨k, hk⟩ := (origin i hi b).choose_spec.2
    have e : (origin i hi a).choose = (origin i hi b).choose := congrArg Subtype.val h
    rw [← e] at hk
    have inc (m n : ℕ) (hmn : m ≤ n) (v : V) : O i ((step i)^[m] v) ((step i)^[n] v) := by
      rw [← Nat.sub_add_cancel hmn, Function.iterate_add_apply]
      exact walk i hi _ _
    rw [← hj, ← hk]
    exact (le_total j k).imp (fun l => inc _ _ l _) (fun l => inc _ _ l _)
  let code (a : V) := (root 0 (Or.inl rfl) a, root 1 (Or.inr rfl) a)
  have inj : Function.Injective code := by
    intro a b h
    have h₀ := cmp (i := 0) (a := a) (b := b) (Or.inl rfl) (congrArg Prod.fst h)
    have h₁ := cmp (i := 1) (a := a) (b := b) (Or.inr rfl) (congrArg Prod.snd h)
    by_contra hn
    change (a = b ∨ X a < X b ∧ Y a ≤ Y b) ∨ (b = a ∨ X b < X a ∧ Y b ≤ Y a) at h₀
    change (a = b ∨ X a < X b ∧ Y b < Y a) ∨ (b = a ∨ X b < X a ∧ Y a < Y b) at h₁
    simp only [hn, Ne.symm hn, false_or] at h₀ h₁
    rcases h₀ with u | u <;> rcases h₁ with v | v
    · exact (not_lt_of_ge u.2) v.2
    · exact (not_lt_of_ge u.1.le) v.1
    · exact (not_lt_of_ge u.1.le) v.1
    · exact (not_lt_of_ge u.2) v.2
  have area : s.card ≤ (miss 0).card * (miss 1).card := by
    simpa [V] using Fintype.card_le_of_injective code inj
  have size (i : Fin 3) : (miss i).card + (used i).card = s.card := by
    simpa [miss, V, Finset.card_compl] using Nat.sub_add_cancel (Finset.card_le_univ (used i))
  exact countBound (fun i => (used i).card) (fun i => (miss i).card) ec size area

end Erdos1084
