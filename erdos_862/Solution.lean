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
# Erdős Problem 862 (Lower Bound) (Solution)

*Reference:*
- `FormalConjectures/ErdosProblems/862.lean`
-/

@[expose] public section

/-- A Sidon set is a set, such that all pairwise sums of elements are distinct apart from
coincidences forced by the commutativity of addition. -/
def IsSidon {α : Type*} [AddCommMonoid α] (A : Set α) : Prop :=
  ∀ᵉ (i₁ ∈ A) (j₁ ∈ A) (i₂ ∈ A) (j₂ ∈ A),
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

namespace Set

/-- `IsMaximalSidonSetIn A N` means `A ⊆ {1, …, N}` is Sidon and cannot be extended within
`{1, …, N}` while remaining Sidon. -/
def IsMaximalSidonSetIn (A : Set ℕ) (N : ℕ) : Prop :=
  A ⊆ Set.Icc 1 N ∧ IsSidon A ∧
    ∀ ⦃x : ℕ⦄, x ∈ Set.Icc 1 N → x ∉ A → ¬ IsSidon (A ∪ {x})

end Set

open Finset Filter

namespace Erdos862

/-- $A_1(N)$, the number of maximal Sidon subsets of $\{1, \dots, N\}$. -/
noncomputable def numMaximalSidonSets (N : ℕ) : ℕ :=
  {A : Finset ℕ | A ⊆ Icc 1 N ∧ Set.IsMaximalSidonSetIn (A : Set ℕ) N}.ncard

theorem erdos_862.variants.lower_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (2 : ℝ) ^ (((0.16 : ℝ) - ε) * (N : ℝ) ^ (1 / 2 : ℝ)) ≤ (numMaximalSidonSets N : ℝ) := by
  classical
  have sidon (S : Set ℕ) : IsSidon S ↔
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
        a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    unfold IsSidon
    constructor <;> intro h <;> intros <;> apply h <;> tauto
  have extendSeed (N : ℕ) (S : Set ℕ) (hS : S ⊆ Set.Icc 1 N) (hs : IsSidon S) :
      ∃ A : Finset ℕ, (A ⊆ Icc 1 N ∧ Set.IsMaximalSidonSetIn (A : Set ℕ) N) ∧
        S ⊆ (A : Set ℕ) := by
    let C := (Icc 1 N).powerset.filter fun A : Finset ℕ =>
      S ⊆ (A : Set ℕ) ∧ IsSidon (A : Set ℕ)
    have hf := (Set.finite_Icc 1 N).subset hS
    have h₀ : hf.toFinset ∈ C := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩
      · intro x hx
        exact Finset.mem_Icc.mpr (hS (by simpa using hx))
      · intro x hx; simpa using hx
      · simpa using hs
    obtain ⟨A, hA, hm⟩ := C.exists_max_image Finset.card ⟨_, h₀⟩
    obtain ⟨hp, hSA, hsA⟩ := Finset.mem_filter.mp hA
    have hAN := Finset.mem_powerset.mp hp
    refine ⟨A, ⟨hAN, ?_, hsA, ?_⟩, hSA⟩
    · intro x hx; exact Finset.mem_Icc.mp (hAN hx)
    · intro x hx hn hadd
      have hxt : x ∉ A := hn
      have hi : insert x A ∈ C := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact Finset.mem_Icc.mpr hx
          · exact hAN hy
        · intro y hy; exact Finset.mem_insert.mpr (Or.inr (hSA hy))
        · have he : (↑(insert x A) : Set ℕ) = (A : Set ℕ) ∪ {x} := by
            ext y; simp [or_comm]
          rwa [he]
      simpa [Finset.card_insert_of_notMem hxt] using (@hm _ hi)
  -- Lift the parabola over the prime field to an integer Sidon set.
  have blocks (p : ℕ) (hp : p.Prime) (hp₂ : 2 < p) :
      ∃ t : ℕ → ℕ, t 0 = 0 ∧ (∀ i, 0 < i → 0 < t i) ∧
        (∀ i, i < p → t i < 2 * p ^ 2) ∧
        ∀ a b c d, a < p → b < p → c < p → d < p →
          t a + t b = t c + t d → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    letI : Fact p.Prime := ⟨hp⟩
    letI : NeZero p := ⟨hp.ne_zero⟩
    let t (i : ℕ) := i ^ 2 % p + 2 * p * i
    have hr (i : ℕ) := Nat.mod_lt (i ^ 2) hp.pos
    have hbase : 0 < 2 * p := by omega
    refine ⟨t, by simp [t], ?_, ?_, ?_⟩
    · intro i hi
      have := Nat.mul_pos hbase hi
      dsimp [t]; omega
    · intro i hi
      have h := Nat.mul_le_mul_left (2 * p) (show i + 1 ≤ p from hi)
      dsimp [t]; nlinarith only [h, hr i, hp.pos]
    · intro a b c d ha hb hc hd he
      have horder (i j k l : ℕ) (h : i + j < k + l) : t i + t j < t k + t l := by
        have hm := Nat.mul_le_mul_left (2 * p) (show i + j + 1 ≤ k + l from h)
        dsimp [t]
        nlinarith only [hm, hr i, hr j, Nat.zero_le (k ^ 2 % p), Nat.zero_le (l ^ 2 % p)]
      have hs : a + b = c + d := by
        rcases lt_trichotomy (a + b) (c + d) with h | h | h
        · exact ((horder _ _ _ _ h).ne he).elim
        · exact h
        · exact ((horder _ _ _ _ h).ne he.symm).elim
      have hq : a ^ 2 % p + b ^ 2 % p = c ^ 2 % p + d ^ 2 % p := by
        have hm := congrArg (fun i : ℕ => 2 * p * i) hs
        dsimp [t] at he
        nlinarith only [he, hm]
      have Hs : (a : ZMod p) + b = (c : ZMod p) + d := by
        simpa only [Nat.cast_add] using congrArg (fun i : ℕ => (i : ZMod p)) hs
      have Hq : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 =
          (c : ZMod p) ^ 2 + (d : ZMod p) ^ 2 := by
        simpa only [Nat.cast_add, ZMod.natCast_mod, Nat.cast_pow] using
          congrArg (fun i : ℕ => (i : ZMod p)) hq
      have H : (2 : ZMod p) * (((a : ZMod p) - c) * ((a : ZMod p) - d)) = 0 := by
        linear_combination Hq + ((a : ZMod p) - b - c - d) * Hs
      have inj {i j : ℕ} (hi : i < p) (hj : j < p) (h : (i : ZMod p) = j) : i = j := by
        simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using
          congrArg ZMod.val h
      have htwo : (2 : ZMod p) ≠ 0 := fun h =>
        (by decide : (2 : ℕ) ≠ 0) (inj (i := 2) (j := 0) hp₂ hp.pos (by simpa using h))
      rcases mul_eq_zero.mp ((mul_eq_zero.mp H).resolve_left htwo) with h | h
      · have := inj ha hc (sub_eq_zero.mp h)
        omega
      · have := inj ha hd (sub_eq_zero.mp h)
        omega
  filter_upwards [eventually_ge_atTop (625 : ℕ)] with N hN
  let m := N.sqrt / 5
  have hlo : 5 * m ≤ N.sqrt := by dsimp [m]; omega
  have hhi : N.sqrt < 5 * m + 5 := by dsimp [m]; omega
  have hLo : 25 * m ^ 2 ≤ N := by nlinarith only [Nat.mul_le_mul hlo hlo, Nat.sqrt_le N]
  have hHi : N ≤ (5 * m + 5) ^ 2 := by
    have h : N.sqrt + 1 ≤ 5 * m + 5 := hhi
    nlinarith only [Nat.mul_le_mul h h, Nat.lt_succ_sqrt N]
  have hm : 4 ≤ m := by
    by_contra! h
    have h' : 5 * m + 5 ≤ 20 := by omega
    nlinarith only [Nat.mul_le_mul h' h', hHi, hN]
  obtain ⟨p, hP⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have ⟨hp, hmp, hpm⟩ : p.Prime ∧ m < p ∧ p ≤ 2 * m := by
    simpa [and_comm, and_left_comm, and_assoc, Nat.mul_comm] using hP
  have hpN : 6 * p ^ 2 ≤ N := by
    nlinarith only [Nat.mul_le_mul hpm hpm, hLo, Nat.zero_le (m ^ 2)]
  obtain ⟨t, ht₀, htpos, htbound, hpair⟩ := blocks p hp (by omega)
  have hindex {i : ℕ} (hi : i ≤ m) : i < p := lt_of_le_of_lt hi hmp
  let z (i b : ℕ) := 3 * t i + b + 1
  let bit (s : Finset ℕ) (i : ℕ) : ℕ := if i ∈ s then 1 else 0
  let S (s : Finset ℕ) : Set ℕ := {x | ∃ i ≤ m, ∃ b ≤ 1,
    (i = 0 ∨ b = bit s i) ∧ x = z i b}
  have hseed (s : Finset ℕ) : S s ⊆ Set.Icc 1 N ∧ IsSidon (S s) := by
    constructor
    · rintro x ⟨i, hi, b, hb, _, rfl⟩
      have := htbound i (hindex hi)
      constructor <;> dsimp [z] <;> omega
    · apply (sidon (S s)).2
      rintro _ ⟨i, hi, a, ha, ha', rfl⟩ _ ⟨j, hj, b, hb, hb', rfl⟩
        _ ⟨k, hk, c, hc, hc', rfl⟩ _ ⟨l, hl, d, hd, hd', rfl⟩ he
      dsimp only [z] at he ⊢
      have he' : t i + t j = t k + t l := by omega
      rcases hpair i j k l (hindex hi) (hindex hj) (hindex hk) (hindex hl) he' with
        ⟨e, f⟩ | ⟨e, f⟩ <;> subst k <;> subst l
      all_goals
        by_cases ei : i = 0 <;> by_cases ej : j = 0 <;>
          simp only [ei, ej, false_or, true_or] at ha' hb' hc' hd' he ⊢ <;> omega
  choose F hF hFS using (fun s : Finset ℕ => extendSeed N (S s) (hseed s).1 (hseed s).2)
  -- The consecutive pair at index zero prevents both offsets at any positive index.
  have inc {s u : Finset ℕ} (hs : s ⊆ Icc 1 m) (he : F s = F u) : s ⊆ u := by
    intro i hi
    by_contra hu
    obtain ⟨hi₁, him⟩ := Finset.mem_Icc.mp (hs hi)
    have hz (b : ℕ) (hb : b ≤ 1) : z 0 b ∈ F s :=
      hFS s ⟨0, Nat.zero_le _, b, hb, Or.inl rfl, rfl⟩
    have h₁ : z i 1 ∈ F s :=
      hFS s ⟨i, him, 1, le_rfl, Or.inr (by simp [bit, hi]), rfl⟩
    have h₀ : z i 0 ∈ F s := by
      rw [he]
      exact hFS u ⟨i, him, 0, Nat.zero_le _, Or.inr (by simp [bit, hu]), rfl⟩
    have H := (sidon (F s : Set ℕ)).1 (hF s).2.isSidon
      _ (hz 0 (by decide)) _ h₁ _ (hz 1 le_rfl) _ h₀ (by dsimp [z]; omega)
    have := htpos i hi₁
    simp only [z, ht₀] at H
    omega
  let P := (Icc 1 m).powerset
  let M := (Icc 1 N).powerset.filter fun A : Finset ℕ => Set.IsMaximalSidonSetIn (A : Set ℕ) N
  have hinj : Set.InjOn F (P : Set (Finset ℕ)) := by
    intro s hs u hu he
    exact le_antisymm (inc (Finset.mem_powerset.mp hs) he)
      (inc (Finset.mem_powerset.mp hu) he.symm)
  have hsub : P.image F ⊆ M := by
    intro A hA
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hA
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hF s).1, (hF s).2⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hc
  have hval : numMaximalSidonSets N = M.card := by
    have he : {A : Finset ℕ | A ⊆ Icc 1 N ∧ Set.IsMaximalSidonSetIn (A : Set ℕ) N} =
        (M : Set (Finset ℕ)) := by ext A; simp [M]
    unfold numMaximalSidonSets
    rw [he] <;> simp
  have hcount : 2 ^ m ≤ numMaximalSidonSets N := by
    simpa [P, Finset.card_powerset, Nat.card_Icc, hval] using hc
  have hroot : Real.sqrt N ≤ 5 * (m : ℝ) + 5 := calc
    _ ≤ Real.sqrt ((5 * (m : ℝ) + 5) ^ 2) := Real.sqrt_le_sqrt (by exact_mod_cast hHi)
    _ = _ := Real.sqrt_sq (by positivity)
  rw [← Real.sqrt_eq_rpow]
  calc
    _ ≤ (2 : ℝ) ^ (m : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith only [hroot, hmR, mul_nonneg hε.le (Real.sqrt_nonneg (N : ℝ))]
    _ ≤ _ := by rw [Real.rpow_natCast]; exact_mod_cast hcount

end Erdos862
