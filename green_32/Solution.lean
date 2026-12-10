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
# Green's Open Problem 32

*Reference:*
- [Gr24] [Green, Ben. "100 open problems." (2024).](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.32)
- [Sh20] Shakan, George. "A Large Gap in a Dilate of a Set." SIAM Journal on Discrete Mathematics
  34.4 (2020): 2553-2555.
-/

@[expose] public section

open Asymptotics Filter
open scoped Pointwise

/-- `𝔽 p n` is the vector space `(Z/pZ)^n`. When `p` is prime, this is $\mathbb{F}_p^n$. -/
abbrev 𝔽 (p n : ℕ) := Fin n → ZMod p

/-- `𝔽₂ n` is the vector space $\mathbb{F}_2^n$. -/
abbrev 𝔽₂ (n : ℕ) := 𝔽 2 n

namespace Green32

/--
A set $A$ has a gap of length $L$ if there exists $x$ such that $x, x+1, \dots, x+L-1$ are all not
in $A$.
-/

def HasGap {p : ℕ} (A : Finset (ZMod p)) (L : ℕ) : Prop :=
  ∃ x : ZMod p, ∀ (i : ℕ), i < L → x + (i : ZMod p) ∉ A

/-- Any set has a gap of length 0 (vacuously true). -/
theorem hasGap_zero {p : ℕ} (A : Finset (ZMod p)) :
    HasGap A 0 := by
  exact ⟨0, fun _ h => absurd h (by omega)⟩

/-- The empty set has a gap of any length. -/
theorem hasGap_empty {p : ℕ} (L : ℕ) :
    HasGap (∅ : Finset (ZMod p)) L := by
  exact ⟨0, fun _ _ => by simp⟩

/-- The full set in $\mathbb{Z}/p\mathbb{Z}$ has no gap of positive length. -/
theorem not_hasGap_univ {p : ℕ} [NeZero p] :
    ¬ HasGap (Finset.univ : Finset (ZMod p)) 1 := by
  rintro ⟨x, hx⟩
  have := hx 0 (by omega)
  simp at this

/-- Concrete: $\{0\}$ in $\mathbb{Z}/5\mathbb{Z}$ has a gap of length 4 starting at 1. -/
theorem hasGap_concrete :
    HasGap ({(0 : ZMod 5)} : Finset (ZMod 5)) 4 := by
  refine ⟨1, fun i hi => ?_⟩
  interval_cases i <;> decide

/--
The generalized problem: for a prime $p$ and a set $A \subset \mathbb{Z}/p\mathbb{Z}$ of size
$\lfloor \omega(p) \rfloor$, is there a dilate of $A$ containing a gap of length
$\lfloor 100p/\omega(p) \rfloor$?
-/
def HasLargeGapDilate (ω : ℕ → ℝ) : Prop :=
  ∀ᶠ p in atTop, p.Prime →
    100 < ω p ∧ ω p < p ∧
    ∀ A : Finset (ZMod p), A.card = ⌊ω p⌋₊ →
    ∃ c : (ZMod p)ˣ, HasGap (c • A) ⌊100 * (p : ℝ) / ω p⌋₊

/-- [Sh20, Theorem 1] implies a gap of at least $\lfloor 2p/|A| - 2 \rfloor$. -/
theorem green_32.variants.sh20_general :
    ∀ (p : ℕ), p.Prime → -- Theorem 1 is for any prime p, not just asymptotically
      ∀ A : Finset (ZMod p), 1 < A.card →
      ∃ c : (ZMod p)ˣ, HasGap (c • A) ⌊2 * (p : ℝ) / A.card - 2⌋₊ := by
  classical
  intro p hp A hA
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  let K := ZMod p
  have moment (n : ℕ) (hn : n < p - 1) : (∑ x : K, x ^ n) = 0 := by
    by_cases hn₀ : n = 0
    · subst n
      simp [K, ZMod.card, nsmul_eq_mul]
    obtain ⟨a, ha, hpow⟩ : ∃ a : K, a ≠ 0 ∧ a ^ n ≠ 1 := by
      by_contra! hall
      let f : Polynomial K := Polynomial.X ^ n - 1
      have hf : f ≠ 0 := by
        intro e
        have h0 : (0 : K) - 1 = 0 := by
          have := congrArg (Polynomial.eval (0 : K)) e
          simpa only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_one, Polynomial.eval_zero, zero_pow hn₀] using this
        exact one_ne_zero (sub_eq_zero.mp h0).symm
      have hs : Finset.univ.erase (0 : K) ⊆ f.roots.toFinset := by
        intro x hx
        apply Multiset.mem_toFinset.mpr
        apply (Polynomial.mem_roots hf).mpr
        simp [Polynomial.IsRoot, f, hall x (Finset.mem_erase.mp hx).1]
      have hd : f.natDegree ≤ n :=
        (Polynomial.natDegree_sub_le (Polynomial.X ^ n : Polynomial K) 1).trans (by simp)
      have hc := (Finset.card_le_card hs).trans
        ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' f).trans hd))
      exact hn.not_ge (by simpa [Finset.card_erase_of_mem, K, ZMod.card] using hc)
    let e : K ≃ K :=
      { toFun := (a * ·)
        invFun := (a⁻¹ * ·)
        left_inv := fun x => by
          change a⁻¹ * (a * x) = x
          rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
        right_inv := fun x => by
          change a * (a⁻¹ * x) = x
          rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul] }
    have h := e.sum_comp (fun x : K => x ^ n)
    change (∑ x : K, (a * x) ^ n) = ∑ x : K, x ^ n at h
    simp only [mul_pow, ← Finset.mul_sum] at h
    exact (mul_eq_zero.mp (show (a ^ n - 1) * (∑ x : K, x ^ n) = 0 by
      rw [sub_mul, one_mul, h, sub_self])).resolve_left (sub_ne_zero.mpr hpow)
  let P (s : Finset (K × ℕ)) (u v : K) := ∏ z ∈ s, (u * z.1 + v - (z.2 : K))
  have vanish (s : Finset (K × ℕ)) : ∀ i j : ℕ, s.card + i + j < 2 * (p - 1) →
      (∑ u : K, ∑ v : K, u ^ i * v ^ j * P s u v) = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      intro i j h
      simp only [Finset.card_empty, Nat.zero_add] at h
      have hij : i < p - 1 ∨ j < p - 1 := by omega
      simp only [P, Finset.prod_empty, mul_one, ← Finset.mul_sum, ← Finset.sum_mul]
      exact mul_eq_zero.mpr (hij.imp (moment i) (moment j))
    | @insert z s hz ih =>
      intro i j h
      rw [Finset.card_insert_of_notMem hz] at h
      have expand (u v : K) :
          u ^ i * v ^ j * P (insert z s) u v + (z.2 : K) * (u ^ i * v ^ j * P s u v) =
          z.1 * (u ^ (i + 1) * v ^ j * P s u v) + u ^ i * v ^ (j + 1) * P s u v := by
        simp only [P, Finset.prod_insert hz, pow_succ]
        ring
      have hsum :
          (∑ u : K, ∑ v : K, (u ^ i * v ^ j * P (insert z s) u v +
            (z.2 : K) * (u ^ i * v ^ j * P s u v))) =
          ∑ u : K, ∑ v : K, (z.1 * (u ^ (i + 1) * v ^ j * P s u v) +
            u ^ i * v ^ (j + 1) * P s u v) :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => expand u v
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
      simpa only [ih (i + 1) j (by omega), ih i (j + 1) (by omega), ih i j (by omega),
        mul_zero, add_zero] using hsum
  let gap (n : ℕ) := ∃ u v : K, u ≠ 0 ∧
    ∀ a ∈ A, ∀ i : ℕ, i < n → u * a + v ≠ (i : K)
  have grow (n : ℕ) : (n + 2) * A.card ≤ 2 * p → gap n := by
    induction n with
    | zero =>
      exact fun _ => ⟨1, 0, one_ne_zero, fun _ _ i hi => (Nat.not_lt_zero i hi).elim⟩
    | succ l ih =>
      intro bound
      change (l + 2 + 1) * A.card ≤ 2 * p at bound
      rw [Nat.add_mul, Nat.one_mul] at bound
      obtain ⟨u₀, v₀, hu₀, h₀⟩ := ih (by omega)
      by_contra hn
      have hit (u v : K) (hu : u ≠ 0) :
          ∃ a ∈ A, ∃ i : ℕ, i < l + 1 ∧ u * a + v = (i : K) := by
        by_contra hm
        exact hn ⟨u, v, hu, fun a ha i hi e => hm ⟨a, ha, i, hi, e⟩⟩
      have hlt : l + 1 < p := by
        have := Nat.mul_le_mul_left (l + 2) (show 2 ≤ A.card by omega)
        omega
      have hL : ((l + 1 : ℕ) : K) ≠ 0 := by
        intro e
        change ((l + 1 : ℕ) : ZMod p) = 0 at e
        have he : l + 1 = 0 := calc
          l + 1 = (l + 1) % p := (Nat.mod_eq_of_lt hlt).symm
          _ = ((l + 1 : ℕ) : ZMod p).val := by
            symm
            apply ZMod.val_natCast
          _ = (0 : ZMod p).val := congrArg (ZMod.val : ZMod p → ℕ) e
          _ = 0 := by apply ZMod.val_zero
        exact Nat.succ_ne_zero l he
      let w := v₀ + 1
      let D := A.product (Finset.range (l + 2))
      let S := D.filter (fun z => u₀ * z.1 + w ≠ (z.2 : K))
      have inside (a : K) (ha : a ∈ A) (i : ℕ) (hi : i < l) :
          u₀ * a + w ≠ ((i + 1 : ℕ) : K) := by
        simpa [w, Nat.cast_add, ← add_assoc] using h₀ a ha i hi
      have base : u₀ * P S u₀ w ≠ 0 :=
        mul_ne_zero hu₀ (Finset.prod_ne_zero_iff.mpr fun z hz =>
          sub_ne_zero.mpr (Finset.mem_filter.mp hz).2)
      have ends (u v : K) (h : u * P S u v ≠ 0) :
          (∃ a ∈ A, u * a + v = 0 ∧ u₀ * a + w = 0) ∧
          (∃ b ∈ A, u * b + v = ((l + 1 : ℕ) : K) ∧ u₀ * b + w = ((l + 1 : ℕ) : K)) := by
        obtain ⟨hu, hP⟩ := mul_ne_zero_iff.mp h
        have agree (a : K) (ha : a ∈ A) (i : ℕ) (hi : i < l + 2)
            (e : u * a + v = (i : K)) : u₀ * a + w = (i : K) := by
          by_contra he
          have hz : (a, i) ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_range.mpr hi⟩, he⟩
          exact Finset.prod_ne_zero_iff.mp hP (a, i) hz (sub_eq_zero.mpr e)
        obtain ⟨a, ha, i, hi, ei⟩ := hit u v hu
        have ea := agree a ha i (by omega) ei
        obtain ⟨b, hb, j, hj, ej⟩ := hit u (v - 1) hu
        have ej' : u * b + v = ((j + 1 : ℕ) : K) := by
          push_cast
          linear_combination ej
        have eb := agree b hb (j + 1) (by omega) ej'
        have hi₀ : i = 0 := by
          cases i with
          | zero => rfl
          | succ i => exact (inside a ha i (by omega) ea).elim
        have hjl : j = l := by
          by_contra hne
          exact inside b hb j (by omega) eb
        subst i
        subst j
        exact ⟨⟨a, ha, by simpa using ei, by simpa using ea⟩, ⟨b, hb, ej', eb⟩⟩
      have unique (u v : K) (h : u * P S u v ≠ 0) : u = u₀ ∧ v = w := by
        obtain ⟨⟨a, _, ea, fa⟩, ⟨b, _, eb, fb⟩⟩ := ends u v h
        have hab : a ≠ b := by
          rintro rfl
          exact hL (eb.symm.trans ea)
        have e : (u - u₀) * (a - b) = 0 := by linear_combination ea - fa - eb + fb
        have hu := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr hab))
        rw [hu] at ea
        exact ⟨hu, add_left_cancel (ea.trans fa.symm)⟩
      obtain ⟨⟨a, ha, ea, _⟩, ⟨b, hb, eb, _⟩⟩ := ends u₀ w base
      have incl : insert (a, 0) (insert (b, l + 1) S) ⊆ D := by
        intro z hz
        simp only [Finset.mem_insert] at hz
        rcases hz with rfl | rfl | hz
        · exact Finset.mem_product.mpr ⟨ha, Finset.mem_range.mpr (by omega)⟩
        · exact Finset.mem_product.mpr ⟨hb, Finset.mem_range.mpr (by omega)⟩
        · exact (Finset.mem_filter.mp hz).1
      have hc : S.card + 2 ≤ (l + 2) * A.card := by
        have haS : (a, 0) ∉ S := by simp [S, ea]
        have hbS : (b, l + 1) ∉ S := by simp [S, eb]
        have habS : (a, 0) ∉ insert (b, l + 1) S := by simp [haS]
        calc
          S.card + 2 = (insert (a, 0) (insert (b, l + 1) S)).card := by
            rw [Finset.card_insert_of_notMem habS, Finset.card_insert_of_notMem hbS]
          _ ≤ D.card := Finset.card_le_card incl
          _ = A.card * (Finset.range (l + 2)).card := by
            change (A.product (Finset.range (l + 2))).card = _
            apply Finset.card_product
          _ = A.card * (l + 2) := by rw [Finset.card_range]
          _ = (l + 2) * A.card := Nat.mul_comm _ _
      have H : (∑ u : K, ∑ v : K, u * P S u v) = 0 := by
        simpa only [pow_one, pow_zero, mul_one] using vanish S 1 0 (by omega)
      rw [Finset.sum_eq_single u₀] at H
      · rw [Finset.sum_eq_single w] at H
        · exact base H
        · intro v _ hv
          by_contra he
          exact hv (unique _ _ he).2
        · simp
      · intro u _ hu
        apply Finset.sum_eq_zero
        intro v _
        by_contra he
        exact hu (unique _ _ he).1
      · simp
  let L := ⌊2 * (p : ℝ) / A.card - 2⌋₊
  have hk : (0 : ℝ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
  have hcard : A.card ≤ p := by simpa only [ZMod.card] using A.card_le_univ
  have hkp : (A.card : ℝ) ≤ p := by exact_mod_cast hcard
  have hpos : 0 ≤ 2 * (p : ℝ) / A.card - 2 := by
    rw [sub_nonneg, le_div_iff₀ hk]
    linarith
  have hf : (L : ℝ) ≤ 2 * (p : ℝ) / A.card - 2 := Nat.floor_le hpos
  have hb := (le_div_iff₀ hk).mp (show (L : ℝ) + 2 ≤ 2 * (p : ℝ) / A.card by linarith)
  obtain ⟨u, v, hu, hg⟩ := grow L (by exact_mod_cast hb)
  refine ⟨Units.mk0 u hu, 0 - v, ?_⟩
  intro i hi hm
  change (0 - v) + (i : K) ∈ A.image (fun a => u * a) at hm
  obtain ⟨a, ha, e⟩ := Finset.mem_image.mp hm
  have h1 : u * a + v = ((0 - v) + (i : K)) + v := congrArg (· + v) e
  rw [add_right_comm, sub_add_cancel, zero_add] at h1
  exact hg a ha i hi h1

/--
A set $A$ has a coset hole of size $L$ if there exists a subspace $W$ and a vector $v$ such that
the affine space $v + W$ has size at least $L$ and is disjoint from $A$.
-/
def HasCosetHole {n : ℕ} (A : Finset (𝔽₂ n)) (L : ℕ) : Prop :=
  ∃ W : Submodule (ZMod 2) (𝔽₂ n), ∃ v : 𝔽₂ n,
    L ≤ Nat.card W ∧ ∀ w : W, v + (w : 𝔽₂ n) ∉ A

/-- The empty set in $\mathbb{F}_2^n$ has a coset hole (using the trivial subspace). -/
theorem hasCosetHole_empty (n : ℕ) :
    HasCosetHole (∅ : Finset (𝔽₂ n)) 0 := by
  exact ⟨⊥, 0, Nat.zero_le _, fun _ => by simp⟩

/--
Tom Sanders' finite field variant [Gr24].
If $N = 2^n$ and $A$ is a subset of size $\lfloor \sqrt{N} \rfloor$, then $A^c$ contains a coset of
size at least $100\sqrt{N}$ for sufficiently large $n$.
-/
theorem green_32.variants.finite_field :
    ∀ᶠ n in atTop,
      ∀ A : Finset (𝔽₂ n), A.card = ⌊Real.sqrt (2^n : ℝ)⌋₊ →
      HasCosetHole A ⌊100 * Real.sqrt (2^n : ℝ)⌋₊ := by
  classical
  filter_upwards [eventually_ge_atTop (2 * 2 ^ 1024 + 20 : ℕ)] with n hn
  intro A hA
  obtain ⟨k, m, rfl, hlo, hhi⟩ :
      ∃ k m : ℕ, n = k + m ∧ k + 18 ≤ m ∧ m ≤ k + 20 :=
    ⟨n / 2 - 9, n - (n / 2 - 9), by omega, by omega, by omega⟩
  have hf {x : ℝ} {b : ℕ} (h : x ≤ b) : ⌊x⌋₊ ≤ b := by
    simpa using Nat.floor_le_floor h
  have hs : Real.sqrt (2 ^ (k + m) : ℝ) ≤ ((2 ^ (k + 10) : ℕ) : ℝ) := by
    push_cast
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 ^ (k + 10) by positivity)]
    apply Real.sqrt_le_sqrt
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  let S (y : Fin k → ZMod 2) := A.filter fun x => (fun t : Fin k => x (Fin.castAdd m t)) = y
  obtain ⟨y, hy⟩ : ∃ y, (S y).card ≤ 1024 := by
    by_contra! h
    have hsum : (Finset.univ.sum fun b : Fin k → ZMod 2 => (S b).card) = A.card := by
      simp only [S, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      simp
    have hlt : (Finset.univ.sum fun _ : Fin k → ZMod 2 => (1024 : ℕ)) <
        Finset.univ.sum (fun b : Fin k → ZMod 2 => (S b).card) :=
      Finset.sum_lt_sum (fun b _ => (h b).le) ⟨0, Finset.mem_univ _, h 0⟩
    have ha := hf hs
    rw [← hA, pow_add] at ha
    apply not_lt_of_ge ha
    simpa [hsum, Fintype.card_fun, ZMod.card, nsmul_eq_mul] using hlt
  let col (t : Fin m) (a : S y) : ZMod 2 := a.val (Fin.natAdd k t)
  obtain ⟨i, j, he, hij⟩ : ∃ i j : Fin m, col i = col j ∧ i ≠ j := by
    by_contra h
    have inj : Function.Injective col := fun {a b} hab =>
      Classical.byContradiction fun hne => h ⟨a, b, hab, hne⟩
    have hc : m ≤ 2 ^ (S y).card := by
      simpa [Fintype.card_fun, ZMod.card] using Fintype.card_le_of_injective col inj
    have hp := pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hy
    omega
  let W : Submodule (ZMod 2) (𝔽₂ (k + m)) :=
    { carrier := {w | (∀ t : Fin k, w (Fin.castAdd m t) = 0) ∧
        w (Fin.natAdd k i) = w (Fin.natAdd k j)}
      add_mem' := by
        rintro a b ⟨ha₁, ha₂⟩ ⟨hb₁, hb₂⟩
        refine ⟨fun t => ?_, ?_⟩
        · show a (Fin.castAdd m t) + b (Fin.castAdd m t) = 0
          rw [ha₁ t, hb₁ t, add_zero]
        · show a (Fin.natAdd k i) + b (Fin.natAdd k i) = a (Fin.natAdd k j) + b (Fin.natAdd k j)
          rw [ha₂, hb₂]
      zero_mem' := ⟨fun _ => rfl, rfl⟩
      smul_mem' := by
        rintro c a ⟨ha₁, ha₂⟩
        refine ⟨fun t => ?_, ?_⟩
        · show c • a (Fin.castAdd m t) = 0
          rw [ha₁ t, smul_zero]
        · show c • a (Fin.natAdd k i) = c • a (Fin.natAdd k j)
          rw [ha₂] }
  let hi_mem : i ∈ (Finset.univ.erase j : Finset (Fin m)) :=
    Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  let e : W ≃ (↥(Finset.univ.erase j : Finset (Fin m)) → ZMod 2) :=
    { toFun := fun w t => w.val (Fin.natAdd k t.val)
      invFun := fun f =>
        ⟨fun s => Fin.addCases (fun _ => (0 : ZMod 2))
            (fun t => if h : t = j then f ⟨i, hi_mem⟩
              else f ⟨t, Finset.mem_erase.mpr ⟨h, Finset.mem_univ t⟩⟩) s,
          ⟨fun t => by simp only [Fin.addCases_left],
           by simp only [Fin.addCases_right, dite_eq_right hij, dite_eq_left True.intro]⟩⟩
      left_inv := by
        rintro ⟨w, hw₁, hw₂⟩
        apply Subtype.ext
        funext s
        refine Fin.addCases (fun t => ?_) (fun t => ?_) s
        · simp only [Fin.addCases_left, hw₁ t]
        · by_cases h : t = j
          · subst h
            simp only [Fin.addCases_right, dite_eq_left True.intro, hw₂]
          · simp only [Fin.addCases_right, dite_eq_right h]
      right_inv := by
        intro f
        funext ⟨t, ht⟩
        have hne : t ≠ j := (Finset.mem_erase.mp ht).1
        simp only [Fin.addCases_right, dite_eq_right hne] }
  let v : 𝔽₂ (k + m) := fun s => Fin.addCases y (fun t : Fin m => if t = i then 1 else 0) s
  refine ⟨W, v, ?_, ?_⟩
  · have hd : k + 17 ≤ m - 1 := by omega
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
      Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin]
    refine le_trans ?_ (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hd)
    apply hf
    push_cast at hs ⊢
    norm_num [pow_add] at hs ⊢
    linarith only [hs, show (0 : ℝ) ≤ 2 ^ k by positivity]
  · intro w hw
    have ht : w.val (Fin.natAdd k i) = w.val (Fin.natAdd k j) := w.property.2
    have hm : v + w.val ∈ S y := by
      refine Finset.mem_filter.mpr ⟨hw, ?_⟩
      funext t
      have hw' : w.val (Fin.castAdd m t) = 0 := w.property.1 t
      change v (Fin.castAdd m t) + w.val (Fin.castAdd m t) = y t
      simp [v, hw']
    simpa [col, v, Pi.add_apply, Ne.symm hij, ht] using congrFun he ⟨v + w.val, hm⟩

end Green32
