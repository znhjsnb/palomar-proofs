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

open Filter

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

end Erdos283
