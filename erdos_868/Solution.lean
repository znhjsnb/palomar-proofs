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
# Erdős Problem 868

*References:*
- [erdosproblems.com/868](https://www.erdosproblems.com/868)
- [LaLa26] Larsen and Larsen, [Erdős problem 868](https://github.com/Larsen-Daniel/Erdos-868/blob/main/868.pdf) (2026)
-/

@[expose] public section

open Filter

open scoped Pointwise

namespace Set

/-- A set is an asymptotic additive basis of order `n` if cofinitely many elements
can be expressed as sums of `n` elements of the set. -/
def IsAsymptoticAddBasisOfOrder {M : Type*} [AddCommMonoid M] (A : Set M) (n : ℕ) : Prop :=
  ∀ᶠ a in cofinite, a ∈ n • A

end Set

namespace Erdos868

/-- The number of ways in which a natural `n` can be written as the sum of
`o` members of the set `A`. Representations are counted as nondecreasing tuples, so that
two representations differing only in the order of their summands are counted once. -/

noncomputable
def ncard_add_repr (A : Set ℕ) (o : ℕ) (n : ℕ) : ℕ :=
  { a : Fin o → ℕ | Monotone a ∧ Set.range a ⊆ A ∧ ∑ i, a i = n }.ncard

/-- Erdős and Nathanson proved that this is true if $f(n) > c \log n$ for all large $n$, for
some fixed constant $c > (\log \frac{4}{3})^{-1}$. -/
theorem erdos_868.variants.fixed_ε :
    ∀ᵉ (A : Set ℕ) (c > (Real.log (4 / 3))⁻¹), A.IsAsymptoticAddBasisOfOrder 2 →
      (∀ᶠ (n : ℕ) in atTop, c * Real.log n < ncard_add_repr A 2 n) → ∃ B ⊆ A,
      B.IsAsymptoticAddBasisOfOrder 2 ∧ ∀ b ∈ B, ¬(B \ {b}).IsAsymptoticAddBasisOfOrder 2 := by
  classical
  intro A c hc hA hg
  let R (S : Set ℕ) (n : ℕ) := (Finset.range (n + 1)).filter
    fun a => a < n - a ∧ a ∈ S ∧ n - a ∈ S
  have memR {S : Set ℕ} {n a : ℕ} :
      a ∈ R S n ↔ a ≤ n ∧ a < n - a ∧ a ∈ S ∧ n - a ∈ S := by
    simp [R, Nat.lt_succ_iff]
  have repr_le (n : ℕ) : ncard_add_repr A 2 n ≤ (R A n).card + 1 := by
    let I := insert (n / 2) (R A n)
    let v (a : ℕ) : Fin 2 → ℕ := ![a, n - a]
    have hsub : {f : Fin 2 → ℕ | Monotone f ∧ Set.range f ⊆ A ∧ ∑ i, f i = n} ⊆
        (↑(I.image v) : Set (Fin 2 → ℕ)) := by
      rintro f ⟨hf, hr, hs⟩
      rw [Fin.sum_univ_two] at hs
      have hle := hf (show (0 : Fin 2) ≤ 1 by decide)
      refine Finset.mem_image.mpr ⟨f 0, Finset.mem_insert.mpr ?_, ?_⟩
      · by_cases he : f 0 = f 1
        · exact Or.inl (by omega)
        · refine Or.inr (memR.mpr ⟨by omega, by omega, hr ⟨0, rfl⟩, ?_⟩)
          rw [show n - f 0 = f 1 by omega]
          exact hr ⟨1, rfl⟩
      · funext i
        fin_cases i <;> simp [v] <;> omega
    calc
      _ ≤ (↑(I.image v) : Set (Fin 2 → ℕ)).ncard :=
        Set.ncard_le_ncard hsub (I.image v).finite_toSet
      _ = (I.image v).card := Set.ncard_coe_finset (I.image v)
      _ ≤ I.card := Finset.card_image_le
      _ ≤ _ := by by_cases h : n / 2 ∈ R A n <;> simp [I, h]
  let q : ℝ := 3 / 4
  let w (S : Set ℕ) (n : ℕ) := q ^ (R S n).card
  have hq : 0 < q := by norm_num [q]
  have hq' : q ≤ 1 := by norm_num [q]
  have hsumA : Summable (w A) := by
    let L := Real.log (4 / 3)
    have hL : 0 < L := Real.log_pos (by norm_num)
    have hcl : 1 < c * L := calc
      1 = L⁻¹ * L := (inv_mul_cancel₀ hL.ne').symm
      _ < _ := mul_lt_mul_of_pos_right hc hL
    have hp : Summable (fun n : ℕ => (n : ℝ) ^ (-(c * L))) :=
      Real.summable_nat_rpow.mpr (by linarith)
    have hlog : Real.log q = -L := by
      rw [show q = (4 / 3 : ℝ)⁻¹ by norm_num [q], Real.log_inv]
    have hbound : ∀ᶠ n : ℕ in atTop, w A n ≤ (4 / 3 : ℝ) * (n : ℝ) ^ (-(c * L)) := by
      filter_upwards [hg, eventually_ge_atTop 1] with n hn hn₁
      have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hd : (ncard_add_repr A 2 n : ℝ) ≤ ((R A n).card : ℝ) + 1 := by
        exact_mod_cast repr_le n
      change q ^ (R A n).card ≤ _
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq, Real.rpow_def_of_pos hn', hlog]
      calc
        _ ≤ Real.exp (L + Real.log n * (-(c * L))) := Real.exp_le_exp.mpr (by
          nlinarith only [mul_nonneg
            (show 0 ≤ ((R A n).card : ℝ) + 1 - c * Real.log n by linarith only [hn, hd])
            hL.le])
        _ = _ := by
          rw [Real.exp_add, show Real.exp L = 4 / 3 from Real.exp_log (by norm_num)]
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hbound
    apply (summable_nat_add_iff K).mp
    refine Summable.of_nonneg_of_le (fun _ => pow_nonneg hq.le _) ?_
      ((summable_nat_add_iff K).mpr (hp.mul_left (4 / 3 : ℝ)))
    intro n
    exact hK _ (by omega)
  have cost {S V : Set ℕ} (D : Finset ℕ) (k : ℕ) (hk : D.card ≤ k)
      (hv : ∀ a ∈ S, a ∉ D → a ∈ V) (n : ℕ) :
      w V n ≤ (4 / 3 : ℝ) ^ (2 * k) * w S n := by
    let E := D.image (fun a => n - a)
    have hsub : R S n ⊆ R V n ∪ (D ∪ E) := by
      intro a ha
      obtain ⟨hle, hlt, hx, hy⟩ := memR.mp ha
      by_cases h : a ∈ D
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
      by_cases h' : n - a ∈ D
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨n - a, h', by omega⟩))
      exact Finset.mem_union_left _ (memR.mpr ⟨hle, hlt, hv _ hx h, hv _ hy h'⟩)
    have h₁ := Finset.card_le_card hsub
    have h₂ := Finset.card_union_le (R V n) (D ∪ E)
    have h₃ := Finset.card_union_le D E
    have h₄ : E.card ≤ D.card := Finset.card_image_le
    have hlen : (R S n).card ≤ (R V n).card + 2 * k := by omega
    calc
      w V n = (4 / 3 : ℝ) ^ (2 * k) * q ^ ((R V n).card + 2 * k) := by
        rw [pow_add, mul_left_comm, ← mul_pow]
        norm_num [w, q]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le hq' hlen) (by positivity)
  have stable {S V : Set ℕ} (hs : Summable (w S)) (D : Finset ℕ)
      (h : ∀ a ∈ S, a ∉ D → a ∈ V) : Summable (w V) :=
    Summable.of_nonneg_of_le (fun _ => pow_nonneg hq.le _) (cost D D.card le_rfl h)
      (hs.mul_left _)
  have tail {f : ℕ → ℝ} (hs : Summable f) (hf : ∀ i, 0 ≤ f i) (δ : ℝ) (hδ : 0 < δ) :
      ∃ K : ℕ, ∀ s : Finset ℕ, (∀ i ∈ s, K ≤ i) → ∑ i ∈ s, f i < δ := by
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hs.hasSum.tendsto_sum_nat δ hδ
    refine ⟨K, fun s h => ?_⟩
    have hd : Disjoint (Finset.range K) s := Finset.disjoint_left.mpr
      (fun i hi hj => (not_lt_of_ge (h i hj)) (Finset.mem_range.mp hi))
    have hle := hs.sum_le_tsum (Finset.range K ∪ s) (fun i _ => hf i)
    rw [Finset.sum_union hd] at hle
    have hlt := hK K le_rfl
    rw [Real.dist_eq, abs_lt] at hlt
    linarith only [hle, hlt.1]
  have average (s : Finset ℕ) (f g : ℕ → ℝ) (hn : ∀ i ∈ s, 0 ≤ f i ∧ 0 ≤ g i)
      (hcorr : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (f i - g i) * (f j - g j) ≤ 0) :
      ((∏ i ∈ s, f i) + ∏ i ∈ s, g i) / 2 ≤ ∏ i ∈ s, ((f i + g i) / 2) := by
    induction s using Finset.induction_on with
    | empty => norm_num
    | @insert a s ha ih =>
      have hin (i : ℕ) (hi : i ∈ s) : i ∈ insert a s := Finset.mem_insert.mpr (Or.inr hi)
      have ha' : a ∈ insert a s := by simp
      have h := ih (fun i hi => hn i (hin i hi))
        (fun i hi j hj => hcorr i (hin i hi) j (hin j hj))
      have hc' (j : ℕ) (hj : j ∈ s) :=
        hcorr a ha' j (hin j hj) (by rintro rfl; exact ha hj)
      have hsign : (f a - g a) * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j) ≤ 0 := by
        rcases lt_trichotomy (f a) (g a) with hlt | he | hgt
        · apply mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlt.le)
          apply sub_nonneg.mpr
          exact Finset.prod_le_prod₀ (fun j hj => (hn j (hin j hj)).2)
            (fun j hj => le_of_not_gt (fun h' => (not_lt_of_ge (hc' j hj))
              (mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr h'))))
        · simp [he]
        · apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hgt.le)
          apply sub_nonpos.mpr
          exact Finset.prod_le_prod₀ (fun j hj => (hn j (hin j hj)).1)
            (fun j hj => le_of_not_gt (fun h' => (not_lt_of_ge (hc' j hj))
              (mul_pos (sub_pos.mpr hgt) (sub_pos.mpr h'))))
      have hnn := div_nonneg (add_nonneg (hn a ha').1 (hn a ha').2) (by norm_num : (0 : ℝ) ≤ 2)
      simp only [Finset.prod_insert ha]
      nlinarith only [hsign, mul_le_mul_of_nonneg_left h hnn]
  let put (p : ℕ → ℝ) (x y : ℕ) (u : ℝ) (a : ℕ) :=
    if a = x then u else if a = y then 1 - u else p a
  let score (S : Set ℕ) (m : ℕ) (p : ℕ → ℝ) := ∏ a ∈ R S m, (1 - p a * p (m - a))
  have step (S : Set ℕ) (m x y : ℕ) (hxy : x < y) (hm : m ≠ x + y)
      (p : ℕ → ℝ) (hp : ∀ a, 0 ≤ p a ∧ p a ≤ 1) (hx : p x = 1 / 2) (hy : p y = 1 / 2) :
      (score S m (put p x y 0) + score S m (put p x y 1)) / 2 ≤ score S m p := by
    let f (u : ℝ) (a : ℕ) := 1 - put p x y u a * put p x y u (m - a)
    have edge (a : ℕ) (ha : a ∈ R S m) :
        (0 ≤ f 0 a ∧ 0 ≤ f 1 a) ∧
        (f 0 a + f 1 a) / 2 = 1 - p a * p (m - a) ∧
        (f 0 a < f 1 a → a = y ∨ m - a = y) ∧ (f 1 a < f 0 a → a = x ∨ m - a = x) := by
      obtain ⟨hle, hlt, _, _⟩ := memR.mp ha
      have h₁ : ¬(a = x ∧ m - a = y) := by omega
      have h₂ : ¬(a = y ∧ m - a = x) := by omega
      have hpa := hp a
      have hpb := hp (m - a)
      have hmul : p a * p (m - a) ≤ 1 := by
        simpa using mul_le_mul hpa.2 hpb.2 hpb.1 (zero_le_one : (0 : ℝ) ≤ 1)
      dsimp only [f, put]
      split_ifs <;> norm_num <;> grind
    have unique {a b z : ℕ} (ha : a ∈ R S m) (hb : b ∈ R S m)
        (he : a = z ∨ m - a = z) (he' : b = z ∨ m - b = z) : a = b := by
      obtain ⟨_, ha', _, _⟩ := memR.mp ha
      obtain ⟨_, hb', _, _⟩ := memR.mp hb
      rcases he with h | h <;> rcases he' with h' | h' <;> omega
    calc
      _ ≤ ∏ a ∈ R S m, ((f 0 a + f 1 a) / 2) := by
        apply average (R S m) (f 0) (f 1) (fun a ha => (edge a ha).1)
        intro a ha b hb hab
        rcases lt_trichotomy (f 0 a) (f 1 a) with h | h | h
        · apply mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le)
          exact sub_nonneg.mpr (le_of_not_gt (fun h' =>
            hab (unique ha hb ((edge a ha).2.2.1 h) ((edge b hb).2.2.1 h'))))
        · simp [h]
        · apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.le)
          exact sub_nonpos.mpr (le_of_not_gt (fun h' =>
            hab (unique ha hb ((edge a ha).2.2.2 h) ((edge b hb).2.2.2 h'))))
      _ = _ := Finset.prod_congr rfl (fun a ha => (edge a ha).2.1)
  have round (S : Set ℕ) (t : ℕ) (F s : Finset ℕ) (ht : t ∉ F) (hs : ∀ x ∈ s, x < t - x) :
      ∃ p : ℕ → ℝ, (∀ a, 0 ≤ p a ∧ p a ≤ 1) ∧
        (∀ a, (∀ x ∈ s, a ≠ x ∧ a ≠ t - x) → p a = 1 / 2) ∧
        (∀ x ∈ s, p x = 0 ∨ p (t - x) = 0) ∧ ∑ m ∈ F, score S m p ≤ ∑ m ∈ F, w S m := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 1 / 2, fun _ => by norm_num, fun _ _ => rfl, by simp, ?_⟩
      apply le_of_eq
      apply Finset.sum_congr rfl
      intro m _
      norm_num [score, w, q, Finset.prod_const]
    | @insert x s hx ih =>
      have hin (a : ℕ) (ha : a ∈ s) : a ∈ insert x s := Finset.mem_insert.mpr (Or.inr ha)
      obtain ⟨p, hp, hout, hkill, hpot⟩ := ih (fun a ha => hs a (hin a ha))
      have hx' := hs x (Finset.mem_insert_self _ _)
      have hd (a : ℕ) (ha : a ∈ s) : x ≠ a ∧ x ≠ t - a ∧ t - x ≠ a ∧ t - x ≠ t - a := by
        have := hs a (hin a ha)
        have hne : x ≠ a := by rintro rfl; exact hx ha
        omega
      have hpx := hout x (fun a ha => ⟨(hd a ha).1, (hd a ha).2.1⟩)
      have hpy := hout (t - x) (fun a ha => (hd a ha).2.2)
      let total (u : ℝ) := ∑ m ∈ F, score S m (put p x (t - x) u)
      let old := ∑ m ∈ F, score S m p
      have hle : total 0 + total 1 ≤ 2 * old := by
        dsimp only [total, old]
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro m hm
        have hmt : m ≠ t := fun e => ht (e ▸ hm)
        linarith only [step S m x (t - x) hx' (by omega) p hp hpx hpy]
      obtain ⟨u, hu, hnew⟩ : ∃ u : ℝ, (u = 0 ∨ u = 1) ∧ total u ≤ old := by
        by_cases h : total 0 ≤ old
        · exact ⟨0, Or.inl rfl, h⟩
        · exact ⟨1, Or.inr rfl, by linarith⟩
      refine ⟨put p x (t - x) u, ?_, ?_, ?_, hnew.trans hpot⟩
      · intro a
        rcases hu with rfl | rfl <;> dsimp only [put] <;> split_ifs <;> norm_num <;> exact hp a
      · intro a ha
        have h := ha x (Finset.mem_insert_self _ _)
        simpa only [put, if_neg h.1, if_neg h.2] using hout a (fun z hz => ha z (hin z hz))
      · intro a ha
        rcases Finset.mem_insert.mp ha with he | ha
        · subst a
          have hne : t - x ≠ x := by omega
          rcases hu with rfl | rfl <;> simp [put, hne]
        · obtain ⟨h₁, h₂, h₃, h₄⟩ := hd a ha
          simpa only [put, if_neg h₁.symm, if_neg h₂.symm, if_neg h₃.symm, if_neg h₄.symm]
            using hkill a ha
  let rep (S : Set ℕ) (n : ℕ) : Prop := ∃ a ∈ S, ∃ b ∈ S, a + b = n
  let covers (S : Set ℕ) (N : ℕ) : Prop := ∀ n ≥ N, rep S n
  have basis (S : Set ℕ) : S.IsAsymptoticAddBasisOfOrder 2 ↔ ∃ N, covers S N := by
    have ht : (2 : ℕ) • S = S + S := by
      change (1 + 1 : ℕ) • S = S + S
      simp only [add_nsmul, one_nsmul]
    simp only [Set.IsAsymptoticAddBasisOfOrder, Nat.cofinite_eq_atTop,
      Filter.eventually_atTop, ht, Set.mem_add, covers, rep]
  have extend {N : ℕ} {S : Set ℕ} (hcov : covers S N) (hs : Summable (w S))
      (P b : ℕ) (hb : b ∈ S) :
      ∃ (V : Set ℕ) (t : ℕ), V ⊆ S ∧ (∀ a ≤ P, a ∈ S → a ∈ V) ∧
        covers V N ∧ Summable (w V) ∧ P < t ∧ ¬rep (V \ {b}) t := by
    obtain ⟨K, hK⟩ := tail hs (fun _ => pow_nonneg hq.le _) (1 / 2) (by norm_num)
    let T := max P (max b K)
    have hP : P ≤ T := le_max_left _ _
    have hbT : b ≤ T := (le_max_left b K).trans (le_max_right _ _)
    have hKT : K ≤ T := (le_max_right b K).trans (le_max_right _ _)
    let C := (4 / 3 : ℝ) ^ (2 * (T + 2))
    have hC : 0 ≤ C := by dsimp [C]; positivity
    obtain ⟨J, hJ⟩ := tail (hs.mul_left C) (fun _ => mul_nonneg hC (pow_nonneg hq.le _))
      (1 / 2) (by norm_num)
    let L := 2 * (T + J + 2)
    obtain ⟨x, hx, y, hy, hxy⟩ := hcov (N + 2 * L) (by omega)
    obtain ⟨d, hd, hdL⟩ : ∃ d ∈ S, L ≤ d := by
      by_cases h : L ≤ x
      · exact ⟨x, hx, h⟩
      · exact ⟨y, hy, by omega⟩
    let t := b + d
    have hTt : T < t / 2 := by dsimp [t]; dsimp [L] at hdL; omega
    have hJt : J ≤ t / 2 := by dsimp [t]; dsimp [L] at hdL; omega
    let e := (Finset.range (T + 1)).image (fun a => t - a)
    let D := insert (t / 2) e
    let U : Set ℕ := S \ (D : Set ℕ)
    have hD : D.card ≤ T + 2 := by
      have h₁ : e.card ≤ (Finset.range (T + 1)).card := Finset.card_image_le
      rw [Finset.card_range] at h₁
      have h₂ : D.card ≤ e.card + 1 := by by_cases h : t / 2 ∈ e <;> simp [D, h]
      omega
    have hDb (a : ℕ) (ha : a ∈ D) : t / 2 ≤ a ∧ a ≤ t := by
      rcases Finset.mem_insert.mp ha with rfl | ha
      · omega
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
        have := Finset.mem_range.mp hz
        omega
    have hU (m : ℕ) (hm : m < t / 2) : R U m = R S m := by
      ext a
      simp only [memR]
      constructor
      · rintro ⟨h, h', ha, hb'⟩
        exact ⟨h, h', ha.1, hb'.1⟩
      · rintro ⟨h, h', ha, hb'⟩
        refine ⟨h, h', ⟨ha, ?_⟩, ⟨hb', ?_⟩⟩ <;> intro hh <;> have := (hDb _ hh).1 <;> omega
    let E := Finset.range (t + 1)
    let W : Set ℕ := S \ (E : Set ℕ)
    have hW : Summable (w W) := stable hs E (fun a ha hn => ⟨ha, hn⟩)
    obtain ⟨M, hM⟩ := tail hW (fun _ => pow_nonneg hq.le _) 1 zero_lt_one
    let F := (Finset.range M).filter (fun m => T < m ∧ m ≠ t)
    have memF {m : ℕ} : m ∈ F ↔ m < M ∧ T < m ∧ m ≠ t := by simp [F]
    have hsum : ∑ m ∈ F, w U m < 1 := by
      let F₀ := F.filter (fun m => m < t / 2)
      let F₁ := F.filter (fun m => ¬m < t / 2)
      have hlo : ∑ m ∈ F₀, w U m < 1 / 2 := calc
        _ = ∑ m ∈ F₀, w S m := Finset.sum_congr rfl (fun m hm =>
          congrArg (fun s : Finset ℕ => q ^ s.card) (hU m (Finset.mem_filter.mp hm).2))
        _ < _ := hK F₀ (fun m hm => hKT.trans (memF.mp (Finset.mem_filter.mp hm).1).2.1.le)
      have hhi : ∑ m ∈ F₁, w U m < 1 / 2 := calc
        _ ≤ ∑ m ∈ F₁, C * w S m := Finset.sum_le_sum (fun m _ =>
          cost (S := S) (V := U) D (T + 2) hD (fun a ha hn => ⟨ha, hn⟩) m)
        _ < _ := hJ F₁ (fun m hm => hJt.trans (le_of_not_gt (Finset.mem_filter.mp hm).2))
      have hu : F₀ ∪ F₁ = F := by
        apply Finset.ext
        intro m
        constructor
        · intro hm
          rcases Finset.mem_union.mp hm with h | h
          · exact (Finset.mem_filter.mp h).1
          · exact (Finset.mem_filter.mp h).1
        · intro hm
          by_cases h : m < t / 2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, h⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, h⟩)
      have hdis : Disjoint F₀ F₁ := Finset.disjoint_left.mpr
        (fun m hm hn => (Finset.mem_filter.mp hn).2 (Finset.mem_filter.mp hm).2)
      rw [← hu, Finset.sum_union hdis]
      linarith only [hlo, hhi]
    let I := (Finset.range (t + 1)).filter (fun a => T < a ∧ a < t - a)
    have memI {a : ℕ} : a ∈ I ↔ T < a ∧ a < t - a := by
      simp only [I, Finset.mem_filter, Finset.mem_range]
      omega
    obtain ⟨p, hp, hout, hkill, hpot⟩ :=
      round U t F I (fun h => (memF.mp h).2.2 rfl) (fun a ha => (memI.mp ha).2)
    let V : Set ℕ := {a | a ∈ U ∧ p a ≠ 0} ∪ {d}
    have keep {a : ℕ} (ha : a ∈ S) (h : a ≤ T ∨ t < a) : a ∈ V := by
      refine Or.inl ⟨⟨ha, fun hh => ?_⟩, ?_⟩
      · have := hDb a hh
        omega
      · have hfree := hout a (fun z hz => by obtain ⟨_, _⟩ := memI.mp hz; omega)
        rw [hfree]
        norm_num
    have hwsub : W ⊆ V := by
      intro a ha
      have hn : a ∉ Finset.range (t + 1) := ha.2
      simp only [Finset.mem_range] at hn
      exact keep ha.1 (Or.inr (by omega))
    have hcov' : covers V N := by
      intro n hn
      by_cases h : n ≤ T
      · obtain ⟨a, ha, z, hz, he⟩ := hcov n hn
        exact ⟨a, keep ha (Or.inl (by omega)), z, keep hz (Or.inl (by omega)), he⟩
      by_cases ht : n = t
      · subst n
        exact ⟨b, keep hb (Or.inl hbT), d, Or.inr rfl, rfl⟩
      by_cases hm : n < M
      · have hnF := memF.mpr ⟨hm, by omega, ht⟩
        have hnn (m : ℕ) : 0 ≤ score U m p := by
          apply Finset.prod_nonneg
          intro a _
          apply sub_nonneg.mpr
          simpa using mul_le_mul (hp a).2 (hp (m - a)).2 (hp (m - a)).1
            (zero_le_one : (0 : ℝ) ≤ 1)
        have hle := Finset.single_le_sum (fun m (_ : m ∈ F) => hnn m) hnF
        have hlt := (hle.trans hpot).trans_lt hsum
        by_contra hbad
        have hone : score U n p = 1 := by
          apply Finset.prod_eq_one
          intro a ha
          obtain ⟨hle', _, ha', hz'⟩ := memR.mp ha
          by_cases hzero : p a = 0
          · simp [hzero]
          · have hz : p (n - a) = 0 := by
              by_contra he
              exact hbad ⟨a, Or.inl ⟨ha', hzero⟩, n - a, Or.inl ⟨hz', he⟩, by omega⟩
            simp [hz]
        exact (ne_of_lt hlt) hone
      · have hsmall := hM {n} (by simpa using (show M ≤ n by omega))
        have hne : (R W n).Nonempty := by
          apply Finset.nonempty_iff_ne_empty.mpr
          intro he
          simpa [w, he] using hsmall
        obtain ⟨a, ha⟩ := hne
        obtain ⟨hle, _, ha', hz'⟩ := memR.mp ha
        exact ⟨a, hwsub ha', n - a, hwsub hz', by omega⟩
    have noedge {a z : ℕ} (ha : a ∈ U) (hz : z ∈ U) (hpa : p a ≠ 0)
        (hpz : p z ≠ 0) (haz : a ≤ z) (he : a + z = t) : False := by
      have hcomp : t - a = z := by omega
      have hlt : a < z := by
        by_contra h
        have hmid : a = t / 2 := by omega
        exact ha.2 (Finset.mem_insert.mpr (Or.inl hmid))
      have hlarge : T < a := by
        by_contra h
        have hze : z ∈ e := Finset.mem_image.mpr
          ⟨a, Finset.mem_range.mpr (by omega), hcomp⟩
        exact hz.2 (Finset.mem_insert.mpr (Or.inr hze))
      have haI : a ∈ I := memI.mpr ⟨hlarge, by omega⟩
      have hk := hkill a haI
      rw [hcomp] at hk
      exact hk.elim hpa hpz
    refine ⟨V, t, ?_, ?_, hcov', ?_, by omega, ?_⟩
    · intro a ha
      change (a ∈ U ∧ p a ≠ 0) ∨ a = d at ha
      rcases ha with ha | rfl
      · exact ha.1.1
      · exact hd
    · intro a hap ha
      exact keep ha (Or.inl (hap.trans hP))
    · exact stable (S := S) (V := V) hs E (fun a ha hn => hwsub ⟨ha, hn⟩)
    · rintro ⟨a, ha, z, hz, he⟩
      have hab : a ≠ b := ha.2
      have hzb : z ≠ b := hz.2
      have he' : a + z = b + d := he
      have had : a ≠ d := by omega
      have hzd : z ≠ d := by omega
      have haV : (a ∈ U ∧ p a ≠ 0) ∨ a = d := ha.1
      have hzV : (z ∈ U ∧ p z ≠ 0) ∨ z = d := hz.1
      rcases haV with ⟨hau, hpa⟩ | h
      · rcases hzV with ⟨hzu, hpz⟩ | h
        · rcases le_total a z with haz | hza
          · exact noedge hau hzu hpa hpz haz he
          · exact noedge hzu hau hpz hpa hza ((Nat.add_comm z a).trans he)
        · exact hzd h
      · exact had h
  obtain ⟨N, hNA⟩ := (basis A).mp hA
  let St := {S : Set ℕ // covers S N ∧ Summable (w S)}
  have advance (i : ℕ) (X : St) (k : ℕ) :
      ∃ Y : St, Y.1 ⊆ X.1 ∧ (∀ a ≤ i, a ∈ X.1 → a ∈ Y.1) ∧
        ∀ b < k, b ∈ Y.1 → ∃ t > i, ¬rep (Y.1 \ {b}) t := by
    induction k with
    | zero =>
      refine ⟨X, ?_, ?_, ?_⟩
      · intro a ha
        exact ha
      · intro a _ ha
        exact ha
      · intro b hb _
        exact False.elim (by omega)
    | succ k ih =>
      obtain ⟨Y, hYX, hsave, hprev⟩ := ih
      by_cases hk : k ∈ Y.1
      · obtain ⟨V, t, hVY, hfix, hcovV, hsumV, ht, htbad⟩ :=
          extend (N := N) (S := Y.1) Y.2.1 Y.2.2 i k hk
        refine ⟨⟨V, hcovV, hsumV⟩, ?_, ?_, ?_⟩
        · intro a ha
          exact hYX (hVY ha)
        · intro a hai ha
          exact hfix a hai (hsave a hai ha)
        · intro b hbk hb
          by_cases he : b = k
          · subst b
            exact ⟨t, ht, htbad⟩
          · obtain ⟨n, hn, hnot⟩ := hprev b (by omega) (hVY hb)
            refine ⟨n, hn, ?_⟩
            rintro ⟨x, hx, y, hy, hxy⟩
            exact hnot ⟨x, ⟨hVY hx.1, hx.2⟩, y, ⟨hVY hy.1, hy.2⟩, hxy⟩
      · refine ⟨Y, hYX, hsave, ?_⟩
        intro b hbk hb
        by_cases he : b = k
        · subst b
          exact (hk hb).elim
        · exact hprev b (by omega) hb
  let seq (n : ℕ) : St :=
    Nat.rec (motive := fun _ => St) (⟨A, hNA, hsumA⟩ : St)
      (fun i X => Classical.choose (advance i X (i + 1))) n
  have spec (i : ℕ) : (seq (i + 1)).1 ⊆ (seq i).1 ∧
      (∀ a ≤ i, a ∈ (seq i).1 → a ∈ (seq (i + 1)).1) ∧
      ∀ b < i + 1, b ∈ (seq (i + 1)).1 →
        ∃ t > i, ¬rep ((seq (i + 1)).1 \ {b}) t :=
    Classical.choose_spec (advance i (seq i) (i + 1))
  have nested (i k : ℕ) : (seq (i + k)).1 ⊆ (seq i).1 := by
    induction k with
    | zero =>
      intro a ha
      exact ha
    | succ k ih =>
      intro a ha
      exact ih ((spec (i + k)).1 ha)
  let B : Set ℕ := {a | ∀ i : ℕ, a ∈ (seq i).1}
  have permanent {i a : ℕ} (hai : a ≤ i) (ha : a ∈ (seq i).1) : a ∈ B := by
    intro j
    by_cases h : j ≤ i
    · have heq : j + (i - j) = i := by omega
      have hm : a ∈ (seq (j + (i - j))).1 := by simpa only [heq] using ha
      exact nested j (i - j) hm
    · have hforward (k : ℕ) : a ∈ (seq (i + k)).1 := by
        induction k with
        | zero => exact ha
        | succ k ih => exact (spec (i + k)).2.1 a (by omega) ih
      have heq : i + (j - i) = j := by omega
      simpa only [heq] using hforward (j - i)
  refine ⟨B, ?_, (basis B).mpr ?_, ?_⟩
  · intro a ha
    exact ha 0
  · refine ⟨N, ?_⟩
    intro n hn
    obtain ⟨a, ha, z, hz, he⟩ := (seq n).2.1 n hn
    exact ⟨a, permanent (i := n) (a := a) (by omega) ha,
      z, permanent (i := n) (a := z) (by omega) hz, he⟩
  · intro b hb hbad
    obtain ⟨k, hcovB⟩ := (basis (B \ {b})).mp hbad
    let i := max b k
    have hbi : b ≤ i := le_max_left _ _
    have hki : k ≤ i := le_max_right _ _
    obtain ⟨t, ht, hnot⟩ := (spec i).2.2 b (by omega) (hb (i + 1))
    obtain ⟨a, ha, z, hz, he⟩ := hcovB t (hki.trans ht.le)
    exact hnot ⟨a, ⟨ha.1 (i + 1), ha.2⟩, z, ⟨hz.1 (i + 1), hz.2⟩, he⟩

end Erdos868
