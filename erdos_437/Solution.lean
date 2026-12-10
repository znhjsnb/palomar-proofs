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
# Erdős Problem 437

*References:*
- [erdosproblems.com/437](https://www.erdosproblems.com/437)
- [ErGr80] Erdős, P. and Graham, R., _Old and new problems and results in combinatorial number
  theory_. Monographies de L'Enseignement Mathematique (1980).
- [BPZ24] Bui, Hung M. and Pratt, Kyle and Zaharescu, Alexandru, _A problem of
  Erdős-Graham-Granville-Selfridge on integral points on hyperelliptic curves_. Math. Proc.
  Cambridge Philos. Soc. (2024), 309--323.
- [Ta24] Tao, Terence, _A result of Bui–Pratt–Zaharescu, and Erdős problem #437_. Blog post
  (2024).
-/

@[expose] public section

open Filter Real

namespace Erdos437

/-- The number of partial products $a_1, a_1a_2, \ldots, a_1\cdots a_k$ of a finite sequence
`a = [a₁, …, a_k]` which are squares. -/

def squarePartialProducts (a : List ℕ) : ℕ :=
  ((Finset.range a.length).filter fun i ↦ IsSquare (a.take (i + 1)).prod).card

/-- `L x` is the maximal number of square partial products of a sequence
$1\leq a_1<\cdots<a_k\leq x$. -/
noncomputable def L (x : ℕ) : ℕ :=
  sSup {m | ∃ a : List ℕ, a.Pairwise (· < ·) ∧ (∀ n ∈ a, n ∈ Finset.Icc 1 x) ∧
    squarePartialProducts a = m}

/--
Erdős and Graham write it is 'trivial' that there are $o(x)$ many such squares, although this is
not quite trivial, using Siegel's theorem.
-/
theorem erdos_437.variants.little_o :
    (fun x : ℕ ↦ (L x : ℝ)) =o[atTop] fun x : ℕ ↦ (x : ℝ) := by
  let C (k : ℕ) := (Finset.range (k + 1)).prod fun p => p + 1
  have decomp {n k : ℕ} (hn : n ≠ 0)
      (he : ∀ p : ℕ, k < p → n.factorization p % 2 = 0) :
      ∃ d ≤ C k, ∃ u : ℕ, n = d * u ^ 2 := by
    let s := n.factorization.support ∪ Finset.range (k + 1)
    let d := (Finset.range (k + 1)).prod fun p => p ^ (n.factorization p % 2)
    let u := s.prod fun p => p ^ (n.factorization p / 2)
    have hn' : s.prod (fun p => p ^ n.factorization p) = n := by
      calc
        _ = n.factorization.support.prod (fun p => p ^ n.factorization p) := by
          symm
          apply Finset.prod_subset
          · intro p hp
            exact Finset.mem_union.mpr (.inl hp)
          · intro p _ hp
            have hz : n.factorization p = 0 := by
              simpa only [Finsupp.mem_support_iff, not_not] using hp
            simp [hz]
        _ = n := Nat.factorization_prod_pow_eq_self hn
    have hd : s.prod (fun p => p ^ (n.factorization p % 2)) = d := by
      symm
      apply Finset.prod_subset
      · intro p hp
        exact Finset.mem_union.mpr (.inr hp)
      · intro p _ hp
        have hkp : k < p := by
          simp only [Finset.mem_range, not_lt] at hp
          omega
        simp [he p hkp]
    refine ⟨d, ?_, u, ?_⟩
    · apply Finset.prod_le_prod'
      intro p _
      have h : n.factorization p % 2 = 0 ∨ n.factorization p % 2 = 1 := by omega
      rcases h with h | h <;> simp only [h, pow_zero, pow_one] <;> omega
    · calc
        n = s.prod (fun p => p ^ n.factorization p) := hn'.symm
        _ = s.prod (fun p => p ^ (n.factorization p % 2) *
              (p ^ (n.factorization p / 2) * p ^ (n.factorization p / 2))) := by
          apply Finset.prod_congr rfl
          intro p _
          simp only [← pow_add]
          congr 1 <;> omega
        _ = d * u ^ 2 := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hd, pow_two]
  have takeStep (a : List ℕ) (i : ℕ) (hi : i < a.length) :
      (a.take (i + 1)).prod = (a.take i).prod * a[i] := by
    induction a generalizing i with
    | nil => simp at hi
    | cons b a ih =>
      cases i with
      | zero => simp
      | succ i =>
        have h : i < a.length := by simpa using hi
        simpa [Nat.mul_assoc] using congrArg (fun t : ℕ => b * t) (ih i h)
  have evenSq {n : ℕ} (hn : n ≠ 0) (hs : IsSquare n) (p : ℕ) :
      n.factorization p % 2 = 0 := by
    obtain ⟨t, rfl⟩ := hs
    have ht : t ≠ 0 := by rintro rfl; simp at hn
    simp only [pow_two, Nat.factorization_mul ht ht, Finsupp.add_apply]
    omega
  have count {s t : Finset ℕ} (f : ℕ → ℕ) (hf : ∀ i ∈ s, f i ∈ t)
      (hi : Set.InjOn f (s : Set ℕ)) : s.card ≤ t.card := by
    calc
      _ = (s.image f).card := (Finset.card_image_of_injOn hi).symm
      _ ≤ _ := Finset.card_le_card (by
        intro y hy
        obtain ⟨i, his, rfl⟩ := Finset.mem_image.mp hy
        exact hf i his)
  have bound (x k r : ℕ) (hk : 0 < k) (hr : 0 < r) (hrx : r * r ≤ x) :
      L x ≤ x / k + 1 + (C k + 1) * (x / r + 1) := by
    unfold L
    apply csSup_le
    · refine ⟨0, [], by simp, by simp, by dsimp only [squarePartialProducts]; simp⟩
    · rintro m ⟨a, ha, hb, rfl⟩
      let S := (Finset.range a.length).filter fun i => IsSquare (a.take (i + 1)).prod
      change S.card ≤ _
      classical
      let v (i : ℕ) := if h : i < a.length then a[i]'h else 0
      let P (i : ℕ) := (a.take i).prod
      have idx {i : ℕ} (h : i ∈ S) : i < a.length ∧ IsSquare (P (i + 1)) := by
        simpa only [S, P, Finset.mem_filter, Finset.mem_range] using h
      have vb {i : ℕ} (hi : i < a.length) : 1 ≤ v i ∧ v i ≤ x := by
        simpa [v, hi] using Finset.mem_Icc.mp (hb a[i] (List.getElem_mem hi))
      have vn {i : ℕ} (hi : i < a.length) : v i ≠ 0 := Nat.ne_of_gt (vb hi).1
      have inc {i j : ℕ} (hij : i < j) (hj : j < a.length) : v i < v j := by
        simp only [v, dif_pos (hij.trans hj), dif_pos hj]
        apply List.pairwise_iff_getElem.mp ha <;> omega
      have step {i : ℕ} (hi : i < a.length) : P (i + 1) = P i * v i := by
        simpa [P, v, hi] using takeStep a i hi
      have nz (i : ℕ) (hi : i ≤ a.length) : P i ≠ 0 := by
        induction i with
        | zero => simp [P]
        | succ i ih =>
          have ht : i < a.length := hi
          rw [step ht]
          exact mul_ne_zero (ih ht.le) (vn ht)
      let good (i : ℕ) := ∀ p : ℕ, k < p → (v i).factorization p % 2 = 0
      have close {i j : ℕ} (his : i ∈ S) (hjs : j ∈ S) (hij : i < j)
          (hc : v i / k = v j / k) : good j := by
        obtain ⟨hi, si⟩ := idx his
        obtain ⟨hj, sj⟩ := idx hjs
        have gap : v j < v i + k := by
          have h₁ := Nat.mod_add_div (v i) k
          have h₂ := Nat.mod_add_div (v j) k
          have hm := Nat.mod_lt (v j) hk
          rw [hc] at h₁
          omega
        intro p hp
        by_cases hd : p ∣ v j
        · have avoid (t : ℕ) (hit : i < t) (htj : t < j) : ¬ p ∣ v t := by
            intro ht
            have h₁ := inc hit (htj.trans hj)
            have h₂ := inc htj hj
            have h₃ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₂) (Nat.dvd_sub hd ht)
            omega
          have shift (t : ℕ) (lo : i + 1 ≤ t) (up : t ≤ j) :
              (P t).factorization p = (P (i + 1)).factorization p := by
            induction t with
            | zero => omega
            | succ t ih =>
              by_cases h : t = i
              · subst t
                rfl
              · have hit : i < t := by omega
                have htj : t < j := up
                have ht := htj.trans hj
                rw [step ht, Nat.factorization_mul (nz t ht.le) (vn ht), Finsupp.add_apply,
                  Nat.factorization_eq_zero_of_not_dvd (avoid t hit htj), Nat.add_zero]
                exact ih hit htj.le
          have ei := evenSq (nz (i + 1) hi) si p
          have ej := evenSq (nz (j + 1) hj) sj p
          rw [step hj, Nat.factorization_mul (nz j hj.le) (vn hj), Finsupp.add_apply,
            shift j hij le_rfl] at ej
          omega
        · simp [Nat.factorization_eq_zero_of_not_dvd hd]
      let E := S.filter good
      let B := S.filter fun i => ¬ good i
      let U := (Finset.range (C k + 1)).product (Finset.range (x / r + 1))
      let T := U.image (fun z : ℕ × ℕ => z.1 * z.2 ^ 2)
      have hE : E.card ≤ T.card := by
        apply count v
        · intro i hi
          obtain ⟨hs, hg⟩ := Finset.mem_filter.mp hi
          have hidx := (idx hs).1
          obtain ⟨d, hd, u, hu⟩ := decomp (vn hidx) hg
          have hd₁ : 1 ≤ d := Nat.pos_of_ne_zero (fun h => vn hidx (by simpa [h] using hu))
          have hsq : u * u ≤ x := calc
            _ ≤ d * u ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_right (u * u) hd₁
            _ = v i := hu.symm
            _ ≤ x := (vb hidx).2
          have hmul : u * r ≤ x := by
            rcases le_total u r with h | h
            · exact (Nat.mul_le_mul_right r h).trans hrx
            · exact (Nat.mul_le_mul_left u h).trans hsq
          have hur := (Nat.le_div_iff_mul_le hr).2 hmul
          exact Finset.mem_image.mpr ⟨(d, u), Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hd),
             Finset.mem_range.mpr (Nat.lt_succ_of_le hur)⟩, hu.symm⟩
        · intro i hi j hj he
          have hi' := (idx (Finset.mem_filter.mp hi).1).1
          have hj' := (idx (Finset.mem_filter.mp hj).1).1
          rcases lt_trichotomy i j with h | h | h
          · exact (ne_of_lt (inc h hj') he).elim
          · exact h
          · exact (ne_of_lt (inc h hi') he.symm).elim
      have hT : T.card ≤ (C k + 1) * (x / r + 1) := calc
        _ ≤ U.card := Finset.card_image_le
        _ = _ := by simp [U]
      have hB : B.card ≤ (Finset.range (x / k + 1)).card := by
        apply count (fun i => v i / k)
        · intro i hi
          refine Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
          apply Nat.div_le_div_right
          exact (vb (idx (Finset.mem_filter.mp hi).1).1).2
        · intro i hi j hj he
          obtain ⟨his, hni⟩ := Finset.mem_filter.mp hi
          obtain ⟨hjs, hnj⟩ := Finset.mem_filter.mp hj
          rcases lt_trichotomy i j with h | h | h
          · exact (hnj (close his hjs h he)).elim
          · exact h
          · exact (hni (close hjs his h he.symm)).elim
      calc
        S.card ≤ (B ∪ E).card := Finset.card_le_card (by
          intro i hi
          by_cases hg : good i
          · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hi, hg⟩))
          · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hi, hg⟩)))
        _ ≤ B.card + E.card := by apply Finset.card_union_le
        _ ≤ _ := Nat.add_le_add (by simpa using hB) (hE.trans hT)
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm₀ : 0 < m := by
    have h : (0 : ℝ) < m := (one_div_pos.mpr hε).trans hm
    exact_mod_cast h
  let k := 3 * m
  let r := k * (C k + 1)
  have hk : 0 < k := by dsimp [k]; positivity
  have hr : 0 < r := Nat.mul_pos hk (Nat.succ_pos _)
  filter_upwards [eventually_ge_atTop (max (r * r) (k + r))] with x hx
  have hrx := (le_max_left (r * r) (k + r)).trans hx
  have hkx := (le_max_right (r * r) (k + r)).trans hx
  have hL : m * L x ≤ x := by
    have h : k * L x ≤ x + x + x := calc
      _ ≤ k * (x / k + 1 + (C k + 1) * (x / r + 1)) :=
        Nat.mul_le_mul_left k (bound x k r hk hr hrx)
      _ = x / k * k + x / r * r + (k + r) := by dsimp only [r]; ring
      _ ≤ x + x + x := Nat.add_le_add
        (Nat.add_le_add (Nat.div_mul_le_self x k) (Nat.div_mul_le_self x r)) hkx
    change 3 * m * L x ≤ x + x + x at h
    rw [Nat.mul_assoc] at h
    omega
  have hL' : (m : ℝ) * (L x : ℝ) ≤ (x : ℝ) := by exact_mod_cast hL
  change ‖(L x : ℝ)‖ ≤ ε * ‖(x : ℝ)‖
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  calc
    (L x : ℝ) = 1 * (L x : ℝ) := (one_mul _).symm
    _ ≤ ((m : ℝ) * ε) * (L x : ℝ) :=
      mul_le_mul_of_nonneg_right ((div_lt_iff₀ hε).mp hm).le (Nat.cast_nonneg _)
    _ = ε * ((m : ℝ) * (L x : ℝ)) := by ring
    _ ≤ ε * (x : ℝ) := mul_le_mul_of_nonneg_left hL' hε.le

end Erdos437
