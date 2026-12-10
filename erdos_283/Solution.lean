/-
Copyright 2025 The Formal Conjectures Authors.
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
# Erdős Problem 283 — Burr's Multiset Variant (Solution)

*Reference:*
- [erdosproblems.com/283](https://www.erdosproblems.com/283)
-/

@[expose] public section

open Filter Polynomial Finset

namespace Erdos283

/--
Burr has proved this if $p(x)=x^k$ with $k\geq 1$ and if we allow $n_i=n_j$.
-/
theorem erdos_283.variants.burr :
  ∀ (k : ℕ), k ≥ 1 →
    ∀ᶠ (m : ℕ) in atTop,
      ∃ M : Multiset ℕ, (∀ n ∈ M, 1 ≤ n) ∧
        (M.map (fun n ↦ 1 / (n : ℚ))).sum = 1 ∧
        (M.map (fun n ↦ (n : ℤ)^k)).sum = (m : ℤ) := by
  intro k _
  let P (x : ℚ) (y : ℕ) := ∃ M : Multiset ℕ, (∀ n ∈ M, 1 ≤ n) ∧
    (M.map (fun n ↦ 1 / (n : ℚ))).sum = x ∧
    (M.map (fun n ↦ (n : ℤ)^k)).sum = (y : ℤ)
  change ∀ᶠ (m : ℕ) in atTop, P 1 m
  have join {x y : ℚ} {i j : ℕ} (h : P x i) (h' : P y j) : P (x+y) (i+j) := by
    obtain ⟨S, hS, hx, hi⟩ := h
    obtain ⟨T, hT, hy, hj⟩ := h'
    have sum_join {R : Type} [AddCommMonoid R] (f : ℕ → R) (g : R → R) :
        (Multiset.map g ((S + T) >>= fun n ↦ pure (f n))).sum =
          (Multiset.map g (S >>= fun n ↦ pure (f n))).sum +
          (Multiset.map g (T >>= fun n ↦ pure (f n))).sum := by
      have hcast : ((S + T) >>= fun n ↦ pure (f n)) =
          ((S >>= fun n ↦ pure (f n)) + (T >>= fun n ↦ pure (f n)) : Multiset R) := by
        first
        | simp only [bind_pure_comp] <;> apply Multiset.map_add
        | apply Multiset.add_bind
        | apply Multiset.add_flatMap
        | apply Multiset.flatMap_add
        | simp [Bind.bind]
      rw [hcast, Multiset.map_add, Multiset.sum_add]
    refine ⟨S + T, fun n hn ↦ (Multiset.mem_add.mp hn).elim (hS n) (hT n), ?_, ?_⟩
    · rw [← hx, ← hy]
      exact sum_join (fun n : ℕ ↦ (n : ℚ)) (fun z : ℚ ↦ 1 / z)
    · rw [Nat.cast_add, ← hi, ← hj]
      exact sum_join (fun n : ℕ ↦ (n : ℤ)) (fun z : ℤ ↦ z^k)
  have copies (c n : ℕ) (hn : 0 < n) : P ((c : ℚ)/n) (c*n^k) := by
    refine ⟨Multiset.replicate c n, fun i hi ↦ ?_, ?_, ?_⟩
    · have heq := Multiset.eq_of_mem_replicate hi
      omega
    all_goals simp [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul, div_eq_mul_inv]
  let d : ℕ := 2^k
  have hd : 0 < d := by dsimp only [d]; positivity
  let a := 2*d - 1
  have ha : a+1 = 2*d := by dsimp only [a]; omega
  have grow (t : ℕ) : ∀ c n : ℕ, 2*d ≤ c → 0 < n →
      P ((c : ℚ)/n) ((c+a*t)*n^k) := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro c n hc hn
      let q := (t-d)/d
      let r := t-d*q
      have hq : q ≤ t-d := Nat.div_le_self _ _
      have hdiv : (t-d)%d + d*q = t-d := Nat.mod_add_div _ _
      have hmod := Nat.mod_lt (t-d) hd
      have ht : r+d*q = t := by dsimp only [r]; omega
      have child : P (((2*r : ℕ) : ℚ) / ((2*n : ℕ) : ℚ)) ((2*r+a*q)*(2*n)^k) := by
        by_cases htd : t < d
        · have hz : q = 0 := by
            simp [q, Nat.sub_eq_zero_of_le (Nat.le_of_lt htd)]
          simpa [hz] using copies (2*r) (2*n) (by omega)
        · have hdt : d ≤ t := by omega
          have hdq : d*q ≤ t-d := calc
            d*q ≤ (t-d)%d + d*q := Nat.le_add_left _ _
            _ = t-d := hdiv
          have hr : d ≤ r := by omega
          exact ih q (by omega) (2*r) (2*n) (Nat.mul_le_mul_left 2 hr) (by omega)
      obtain ⟨z, rfl⟩ : ∃ z, z+r = c :=
        ⟨c-r, Nat.sub_add_cancel (by dsimp only [r]; omega)⟩
      convert join (copies z n hn) child using 1
      · push_cast
        field_simp [show (n : ℚ) ≠ 0 by positivity] <;> ring
      · have h : z+r+a*(r+d*q) = z+(2*d)*r+a*(d*q) := by rw [← ha]; ring
        rw [← ht, h, mul_pow]
        dsimp only [d]
        ring
  let c := 2*d
  let n := 2*c
  let b := a*n^k
  let u := 2*b+1
  let v := 2*b*u
  have hc : 0 < c := by dsimp only [c]; omega
  have hn : 0 < n := by dsimp only [n]; omega
  have hb : 0 < b := Nat.mul_pos (by omega) (pow_pos hn k)
  have hu : 0 < u := by dsimp only [u]; omega
  have hv : 0 < v := by dsimp only [v]; positivity
  have powers (j : ℕ) : ∃ e : ℕ, u^j = 1+2*b*e := by
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨e, he⟩ := ih
      exact ⟨1+e*u, by rw [pow_succ, he]; dsimp only [u]; ring⟩
  obtain ⟨e, he⟩ := powers k
  let start := c*n^k + b*u*(e+v^k)
  filter_upwards [eventually_ge_atTop start] with m hm
  obtain ⟨w, rfl⟩ : ∃ w, m = start+w := ⟨m-start, by omega⟩
  let r := w%b
  let s := u-2*r
  have hs : 2*r+s = u := by
    have := Nat.mod_lt w hb
    dsimp only [s, r, u]; omega
  have hw : r+b*(w/b) = w := Nat.mod_add_div _ _
  convert join (grow (w/b+s*e+2*r*v^k) c n le_rfl hn)
    (join (copies r u hu) (copies (b*s) v hv)) using 1
  · have hs' : (u : ℚ) = 2*(r : ℚ)+s := by exact_mod_cast hs.symm
    dsimp only [n, v]
    push_cast
    field_simp [show (c : ℚ) ≠ 0 by positivity, show (b : ℚ) ≠ 0 by positivity,
      show (u : ℚ) ≠ 0 by positivity] <;> simp only [hs'] <;> ring
  · have h : start+w = c*n^k + b*(2*r+s)*(e+v^k) + (r+b*(w/b)) := by rw [hs, hw]
    rw [h, he]
    dsimp only [b]
    ring

def Condition (p : ℚ[X]) : Prop :=
  (∀ n : ℤ, ∃ z : ℤ, p.eval (n : ℚ) = z) → p.leadingCoeff > 0 →
  ¬ (∃ d : ℤ, d ≥ 2 ∧ ∀ n : ℤ, n ≥ 1 → ∃ z : ℤ, p.eval (n : ℚ) = d * z) →
  ∀ᶠ (m : ℤ) in atTop, ∃ k ≥ 1, ∃ n : Fin (k + 1) → ℤ, 0 = n 0 ∧ StrictMono n ∧
  1 = ∑ i ∈ Finset.Icc 1 (Fin.last k), (1 : ℚ) / (n i) ∧
  (m : ℚ) = ∑ i ∈ Finset.Icc 1 (Fin.last k), p.eval (n i : ℚ)

/--
van Doorn [vD25] has investigated the question of what 'sufficiently large' means for $p(x)=x$.
van Doorn has also proved the original conjecture for many linear and quadratic polynomials.
For example, if $p(x) = x + b$ with $1 \leq b \leq 5000$, then the conjecture is true.
-/
theorem erdos_283.variants.van_doorn_linear :
  ∀ b : ℤ, 1 ≤ b → b ≤ 5000 → Condition (X + C (b : ℚ)) := by
  intro b hb hb' _ _ _
  let G (n : ℕ) := 5 < n ∧ n ≠ 7 ∧ n ≠ 10 ∧ n ≠ 11 ∧ n ≠ 14 ∧
    n ≠ 15 ∧ n ≠ 45 ∧ n ≠ 171
  have digits (u v : ℕ) (hu : u < 2) (hv : v < 2) :
      ∃ D : Finset ℕ, (∀ n ∈ D, G n) ∧ (∀ n, G n → 2 * n ∉ D) ∧
        D.card = 4 ∧ (∑ n ∈ D, n) = 170 + u + 240 * v ∧
        (∑ n ∈ D, 1 / (n : ℚ)) = 5 / 36 := by
    refine ⟨{if u = 0 then 21 else 20, if u = 0 then 28 else 30,
      if v = 0 then 22 else 19, if v = 0 then 99 else 342}, ?_⟩
    interval_cases u <;> interval_cases v <;>
      refine ⟨?_, ?_, by decide, by decide,
        by norm_num [Finset.sum_insert, Finset.sum_singleton]⟩ <;>
      intro n hn <;> simp [G] at hn ⊢ <;> omega
  let d : ℕ ↪ ℕ := ⟨fun n => 2 * n, by
    intro x y h
    change 2 * x = 2 * y at h
    omega⟩
  have ds (s : Finset ℕ) : (∑ n ∈ s.map d, n) = 2 * ∑ n ∈ s, n := by
    rw [Finset.sum_map]
    change (∑ n ∈ s, 2 * n) = 2 * ∑ n ∈ s, n
    rw [Finset.mul_sum]
  have dr (s : Finset ℕ) : (∑ n ∈ s.map d, 1 / (n : ℚ)) =
      (∑ n ∈ s, 1 / (n : ℚ)) / 2 := by
    rw [Finset.sum_map, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro n _
    change 1 / ((2 * n : ℕ) : ℚ) = 1 / (n : ℚ) / 2
    rw [div_div, Nat.cast_mul] <;> norm_num [mul_comm]
  have build (k x y : ℕ) (hx : x < 2 ^ k) (hy : y < 2 ^ k) :
      ∃ s : Finset ℕ, (∀ n ∈ s, G n) ∧ s.card = 2 + 4 * k ∧
        (∑ n ∈ s, n) + 170 = 185 * 2 ^ k + x + 240 * y ∧
        (∑ n ∈ s, 1 / (n : ℚ)) = 5 / 18 := by
    induction k generalizing x y with
    | zero =>
      simp only [pow_zero] at hx hy
      obtain rfl : x = 0 := by omega
      obtain rfl : y = 0 := by omega
      refine ⟨{6, 9}, ?_, by decide, by decide,
        by norm_num [Finset.sum_insert, Finset.sum_singleton]⟩
      intro n hn
      simp at hn
      dsimp [G]
      omega
    | succ k ih =>
      rw [pow_succ] at hx hy ⊢
      obtain ⟨s, gs, cs, ns, rs⟩ := ih (x / 2) (y / 2) (by omega) (by omega)
      obtain ⟨D, gD, hD, cD, nD, rD⟩ := digits (x % 2) (y % 2) (by omega) (by omega)
      have hd : Disjoint D (s.map d) := by
        refine Finset.disjoint_left.mpr fun i hi hm => ?_
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hm
        exact hD j (gs j hj) hi
      refine ⟨D ∪ s.map d, ?_, ?_, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_union.mp hi with hi | hi
        · exact gD i hi
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
          have hj' := gs j hj
          change G (2 * j)
          dsimp [G] at hj' ⊢
          omega
      · rw [Finset.card_union_of_disjoint hd, Finset.card_map, cs, cD] <;> omega
      · rw [Finset.sum_union hd, ds, nD] <;> omega
      · rw [Finset.sum_union hd, dr, rs, rD] <;> norm_num
  let B := b.toNat
  have hbz : (B : ℤ) = b := Int.toNat_of_nonneg (by omega)
  have hB : B ≤ 5000 := by omega
  let L (k : ℕ) := 185 * 2 ^ k + (5 + 4 * k) * B
  have step (k : ℕ) : L (k + 1) = L k + 185 * 2 ^ k + 4 * B := by
    simp only [L, pow_succ]
    ring
  have inc (k : ℕ) : L k < L (k + 1) := by
    have := pow_pos (by decide : 0 < (2 : ℕ)) k
    rw [step]
    omega
  have locate (m : ℕ) (hm : L 9 ≤ m) :
      ∃ k, 9 ≤ k ∧ L k ≤ m ∧ m < L (k + 1) := by
    induction m, hm using Nat.le_induction with
    | base => exact ⟨9, le_rfl, le_rfl, inc 9⟩
    | succ m hm ih =>
      obtain ⟨k, hk, hl, hu⟩ := ih
      by_cases h : m + 1 < L (k + 1)
      · exact ⟨k, hk, by omega, h⟩
      · have hnext := inc (k + 1)
        exact ⟨k + 1, by omega, by omega, by omega⟩
  filter_upwards [eventually_ge_atTop (L 9 : ℤ)] with m hm
  have hmz : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
  obtain ⟨k, hk, hlo, hhi⟩ := locate (m.toNat + 118) (by omega)
  have hp : (2 : ℕ) ^ 9 ≤ 2 ^ k := by gcongr <;> omega
  norm_num at hp
  let q := m.toNat + 118 - L k
  have hq : q < 240 * 2 ^ k := by
    rw [step] at hhi
    dsimp [q]
    omega
  obtain ⟨s, gs, cs, ns, rs⟩ := build k (q % 240) (q / 240) (by omega) (by omega)
  let F : Finset ℕ := {2, 5, 45}
  have hf : Disjoint F s := by
    refine Finset.disjoint_left.mpr fun n hn hs => ?_
    have h := gs n hs
    simp [F] at hn
    dsimp [G] at h
    omega
  let t := F ∪ s
  have ht (n : ℕ) (hn : n ∈ t) : 0 < n := by
    rcases Finset.mem_union.mp hn with hn | hn
    · simp [F] at hn
      omega
    · exact lt_trans (by decide : 0 < 5) (gs n hn).1
  have ct : t.card = 5 + 4 * k := by
    have cF : F.card = 3 := by
      change ({2, 5, 45} : Finset ℕ).card = 3
      decide
    change (F ∪ s).card = _
    rw [Finset.card_union_of_disjoint hf, cs, cF] <;> omega
  have rt : (∑ n ∈ t, 1 / (n : ℚ)) = 1 := by
    change (∑ n ∈ F ∪ s, 1 / (n : ℚ)) = 1
    rw [Finset.sum_union hf, rs] <;>
      norm_num [F, Finset.sum_insert, Finset.sum_singleton]
  have nt : (∑ n ∈ t, n) + t.card * B = m.toNat := by
    have he : q + L k = m.toNat + 118 := Nat.sub_add_cancel hlo
    dsimp only [L] at he
    have nF : (∑ n ∈ F, n) = 52 := by
      norm_num [F, Finset.sum_insert, Finset.sum_singleton]
    change (∑ n ∈ F ∪ s, n) + t.card * B = _
    rw [Finset.sum_union hf, ct, nF]
    omega
  have hz : 0 ∉ t := fun h => (lt_irrefl 0) (ht 0 h)
  let e : Fin (t.card + 1) ≃o ↥(insert 0 t) :=
    (insert 0 t).orderIsoOfFin (by simp [hz])
  let a (i : Fin (t.card + 1)) := (e i).val
  have ha : StrictMono a := by
    intro i j h
    exact e.strictMono h
  have ha0 : a 0 = 0 := by
    let z : ↥(insert 0 t) := ⟨0, by simp⟩
    have h := e.monotone (Fin.zero_le (e.symm z))
    rw [e.apply_symm_apply] at h
    change a 0 ≤ 0 at h
    omega
  have h1 : (1 : Fin (t.card + 1)).val = 1 :=
    Nat.mod_eq_of_lt (show 1 < t.card + 1 by omega)
  have hI (i : Fin (t.card + 1)) : i ∈ Icc 1 (Fin.last t.card) ↔ 0 < i := by
    rw [Finset.mem_Icc, and_iff_left (Fin.le_last i)]
    change (1 : Fin (t.card + 1)).val ≤ i.val ↔ (0 : Fin (t.card + 1)).val < i.val
    simp only [h1, Fin.val_zero] <;> omega
  have hsum (f : ℕ → ℚ) :
      (∑ i ∈ Icc 1 (Fin.last t.card), f (a i)) = ∑ n ∈ t, f n := by
    apply Finset.sum_bij (fun i _ => a i)
    · intro i hi
      have h := ha ((hI i).mp hi)
      rw [ha0] at h
      exact (Finset.mem_insert.mp (e i).property).resolve_left (ne_of_gt h)
    · intro i _ j _ h
      exact ha.injective h
    · intro n hn
      let z : ↥(insert 0 t) := ⟨n, by simp [hn]⟩
      have he : a (e.symm z) = n := by simp [a, z]
      refine ⟨e.symm z, (hI _).2 ?_, he⟩
      apply lt_of_le_of_ne (Fin.zero_le _)
      intro h
      have h' := congrArg a h
      rw [ha0, he] at h'
      exact (ne_of_gt (ht n hn)) h'.symm
    · intro i _
      rfl
  have haZ : StrictMono (fun i : Fin (t.card + 1) => (a i : ℤ)) := by
    intro i j hij
    change (a i : ℤ) < (a j : ℤ)
    have h := ha hij
    omega
  have haZ0 : (a 0 : ℤ) = 0 := by simp only [ha0, Nat.cast_zero]
  have haZpos (i : Fin (t.card + 1)) : 0 < (a i : ℤ) ↔ 0 < i := by
    have h : (a 0 : ℤ) < (a i : ℤ) ↔ (0 : Fin (t.card + 1)) < i := haZ.lt_iff_lt
    simpa only [haZ0] using h
  have haZone (i : Fin (t.card + 1)) : 1 ≤ (a i : ℤ) ↔ 0 < i :=
    (show 1 ≤ (a i : ℤ) ↔ 0 < (a i : ℤ) by omega).trans (haZpos i)
  have h01 : (0 : Fin (t.card + 1)) < 1 := by
    change (0 : ℕ) < (1 : Fin (t.card + 1)).val
    rw [h1] <;> decide
  refine ⟨t.card, by omega, fun i => (a i : ℤ), ?_, ?_, ?_, ?_⟩
  · simp only [haZ0, haZpos, haZone, hI, h01] <;> intros <;> omega
  · simp only [StrictMono, StrictMonoOn, haZ.lt_iff_lt, haZ.le_iff_le,
      haZ.injective.eq_iff, hI] <;> intros <;> omega
  · simpa only [Int.cast_natCast] using ((hsum (fun n => 1 / (n : ℚ))).trans rt).symm
  · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Int.cast_natCast]
    rw [hsum (fun n => (n : ℚ) + (b : ℚ)), Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, ← hbz, ← hmz]
    simpa only [Int.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_sum] using
      congrArg (fun z : ℕ => (z : ℚ)) nt.symm

end Erdos283
