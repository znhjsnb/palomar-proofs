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
# Erdős Problem 781 (Brown–Erdős–Freedman Bounds) (Solution)

*Reference:*
- `FormalConjectures/ErdosProblems/781.lean`
-/

@[expose] public section

open Filter Asymptotics

namespace Erdos781

/-- A $k$-term *descending wave* is a sequence $x_1<\cdots <x_k$ such that, for $1<j<k$,
$x_j \geq \frac{x_{j+1}+x_{j-1}}{2}$. -/
def IsDescendingWave {k : ℕ} (x : Fin k → ℕ) : Prop :=
  StrictMono x ∧
    ∀ i j l : Fin k, (i : ℕ) + 1 = j → (j : ℕ) + 1 = l → x i + x l ≤ 2 * x j

/-- `f k` is the minimal `n` such that any $2$-colouring of $\{1,\ldots,n\}$ (identified with
`Fin n`) contains a monochromatic $k$-term descending wave. -/
noncomputable def f (k : ℕ) : ℕ :=
  sInf {n | ∀ c : Fin n → Fin 2, ∃ x : Fin k → Fin n,
    IsDescendingWave (fun i ↦ (x i : ℕ)) ∧ ∃ γ, ∀ i, c (x i) = γ}

theorem erdos_781.variants.brown_erdos_freedman (k : ℕ) (hk : 1 ≤ k) :
    k ^ 2 - k + 1 ≤ f k ∧ (f k : ℚ) ≤ (k ^ 3 - 4 * k + 9) / 3 := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  let P (n : ℕ) := ∀ c : Fin n → Fin 2, ∃ x : Fin (m + 1) → Fin n,
    IsDescendingWave (fun i ↦ (x i : ℕ)) ∧ ∃ g, ∀ i, c (x i) = g
  change _ ≤ sInf {n | P n} ∧ ((sInf {n | P n} : ℕ) : ℚ) ≤ _
  have upper (r : ℕ) : ∃ n d : ℕ, 6 * n = (r + 1) ^ 3 + 5 * (r + 1) ∧
      2 * d = r * (r + 1) + 2 ∧ ∀ c : ℕ → Fin 2, ∃ (x : ℕ → ℕ) (g : Fin 2),
      StrictMono x ∧ (∀ i, x i + x (i + 2) ≤ 2 * x (i + 1)) ∧
      x 1 ≤ x 0 + d ∧ x r < n ∧ ∀ i ≤ r, c (x i) = g := by
    induction r with
    | zero =>
      refine ⟨1, 1, rfl, rfl, fun c ↦ ⟨id, c 0, strictMono_id, ?_, by decide,
        by decide, ?_⟩⟩
      · intro i
        change i + (i + 2) ≤ 2 * (i + 1)
        omega
      · intro i hi
        have hz : i = 0 := by omega
        exact congrArg c hz
    | succ r ih =>
      obtain ⟨n, d, hn, hd, H⟩ := ih
      let s := d + (r + 1)
      refine ⟨n + s, s, ?_, ?_, ?_⟩
      · change 6 * (n + (d + (r + 1))) = (r + 2) ^ 3 + 5 * (r + 2)
        nlinarith only [hn, hd]
      · change 2 * (d + (r + 1)) = (r + 1) * (r + 2) + 2
        nlinarith only [hd]
      · intro c
        obtain ⟨x, g, hx, hw, hgap, hend, hcol⟩ := H (fun i ↦ c (i + s))
        by_cases he : ∃ j ≤ r + 1, c (x 0 + j) = g
        · obtain ⟨j, hj, hjcol⟩ := he
          let y : ℕ → ℕ := fun
            | 0 => x 0 + j
            | i + 1 => x i + s
          refine ⟨y, g, strictMono_nat_of_lt_succ ?_, ?_, ?_, ?_, ?_⟩
          · rintro (_ | i)
            · change x 0 + j < x 0 + (d + (r + 1))
              have := Nat.zero_le (r * (r + 1))
              omega
            · exact Nat.add_lt_add_right (hx (Nat.lt_succ_self i)) s
          · rintro (_ | i)
            · change x 0 + j + (x 1 + (d + (r + 1))) ≤ 2 * (x 0 + (d + (r + 1)))
              omega
            · change x i + s + (x (i + 2) + s) ≤ 2 * (x (i + 1) + s)
              have := hw i
              omega
          · change x 0 + s ≤ x 0 + j + s
            omega
          · exact Nat.add_lt_add_right hend s
          · rintro (_ | i) hi
            · exact hjcol
            · exact hcol i (by omega)
        · have hne (i : ℕ) (hi : i ≤ r + 1) : c (x 0 + i) ≠ g :=
            fun e ↦ he ⟨i, hi, e⟩
          have two : ∀ a b z : Fin 2, a ≠ z → b ≠ z → a = b := by decide
          refine ⟨fun i ↦ x 0 + i, c (x 0), ?_, ?_, ?_, ?_, ?_⟩
          · intro i j hij
            exact Nat.add_lt_add_left hij _
          · intro i
            dsimp
            omega
          · change x 0 + 1 ≤ x 0 + (d + (r + 1))
            omega
          · have := hx.monotone (Nat.zero_le r)
            change x 0 + (r + 1) < n + (d + (r + 1))
            omega
          · intro i hi
            exact two _ _ g (hne i hi) (by simpa using hne 0 (Nat.zero_le _))
  obtain ⟨n, d, hn, _, H⟩ := upper m
  have hnP : P n := by
    intro c
    let col (i : ℕ) : Fin 2 := if h : i < n then c ⟨i, h⟩ else 0
    obtain ⟨x, g, hx, hw, _, he, hc⟩ := H col
    have hb (i : Fin (m + 1)) : x i < n :=
      lt_of_le_of_lt (hx.monotone (Nat.le_of_lt_succ i.isLt)) he
    refine ⟨fun i ↦ ⟨x i, hb i⟩, ⟨?_, ?_⟩, g, ?_⟩
    · intro i j hij
      exact hx (show (i : ℕ) < (j : ℕ) from hij)
    · intro i j l hij hjl
      change x i + x l ≤ 2 * x j
      have hl : (l : ℕ) = (i : ℕ) + 2 := by omega
      rw [hl, ← hij]
      exact hw i
    · intro i
      simpa only [col, dif_pos (hb i)] using hc i (Nat.le_of_lt_succ i.isLt)
  constructor
  · have lower (r : ℕ) : ∀ a : ℕ, ∃ c : ℕ → Fin 2, (∀ i < a + r, c i = 0) ∧
        ∀ (x : ℕ → ℕ) (g : Fin 2), a ≤ x 0 →
        (∀ i j, i + j ≤ r → x i + j ≤ x (i + j)) →
        (∀ i, i + 2 ≤ r → x i + x (i + 2) ≤ 2 * x (i + 1)) →
        (∀ i ≤ r, c (x i) = g) → a + r * (r + 1) ≤ x r := by
      induction r with
      | zero =>
        intro a
        exact ⟨fun _ ↦ 0, fun _ _ ↦ rfl, fun x _ ha _ _ _ ↦ by simpa using ha⟩
      | succ r ih =>
        intro a
        let b := a + (r + 1)
        let t := b + (r + 1)
        obtain ⟨c, hr, Hc⟩ := ih t
        let p (i : ℕ) : Fin 2 := if i < b then 0 else if i < t then 1 else c i
        refine ⟨p, fun i hi ↦ if_pos hi, ?_⟩
        intro x g ha hs hw hm
        have step (u : ℕ) (hu : u ≤ x 0)
            (skip : ∀ z, u + r + 1 ≤ z → z < u + 2 * r + 1 → p z ≠ g) :
            u + r + 1 ≤ x 1 := by
          by_contra! h1
          have h01 : x 0 + 1 ≤ x 1 := hs 0 1 (by omega)
          have bound (i : ℕ) : i ≤ r → x i < u + r + 1 ∧ x (i + 1) < u + r + 1 := by
            induction i with
            | zero => exact fun _ ↦ ⟨by omega, h1⟩
            | succ i ih =>
              intro hi
              have hp := (ih (by omega)).2
              have hl := hs 0 i (by omega)
              rw [Nat.zero_add] at hl
              have hc := hw i (by omega)
              refine ⟨hp, ?_⟩
              change x (i + 2) < u + r + 1
              by_contra! h
              exact skip _ h (by omega) (hm (i + 2) (by omega))
          have := (bound r le_rfl).2
          have hl := hs 0 (r + 1) (by omega)
          rw [Nat.zero_add] at hl
          omega
        have ht : t ≤ x 1 := by
          by_cases hg : g = 0
          · have hb : b ≤ x 1 := by
              apply step a ha
              intro z hz hzt
              have hbz : ¬ z < b := by dsimp [b]; omega
              have htz : z < t := by dsimp [t, b]; omega
              simp [p, hbz, htz, hg]
            by_contra! h
            have he := hm 1 (by omega)
            simp [p, not_lt.mpr hb, h, hg] at he
          · have hb : b ≤ x 0 := by
              by_contra! h
              exact hg (by simpa [p, h] using (hm 0 (by omega)).symm)
            apply step b hb
            intro z hz hzt
            have ht' : t ≤ z := by dsimp [t]; omega
            have hb' : b ≤ z := by omega
            have hc := hr z (by dsimp [t]; omega)
            simpa only [p, if_neg (not_lt.mpr hb'), if_neg (not_lt.mpr ht'), hc]
              using Ne.symm hg
        have he := Hc (fun i ↦ x (i + 1)) g ht
          (by
            intro i j hj
            simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
              hs (i + 1) j (by omega))
          (fun i hi ↦ hw (i + 1) (by omega))
          (by
            intro i hi
            have hxi := hs 1 i (by omega)
            rw [Nat.add_comm 1 i] at hxi
            have ht' : ¬ x (i + 1) < t := by omega
            have hb' : ¬ x (i + 1) < b := by dsimp [t] at ht; omega
            simpa only [p, if_neg hb', if_neg ht'] using hm (i + 1) (by omega))
        change a + (r + 1) + (r + 1) + r * (r + 1) ≤ x (r + 1) at he
        change a + (r + 1) * (r + 2) ≤ x (r + 1)
        nlinarith only [he]
    have hnonempty : ({b : ℕ | P b} : Set ℕ).Nonempty := ⟨n, hnP⟩
    apply le_csInf hnonempty
    intro b hb
    change P b at hb
    obtain ⟨c, _, Hc⟩ := lower m 0
    obtain ⟨z, ⟨hzmono, hzwave⟩, g, hc⟩ := hb (fun i ↦ c i)
    let idx (i : ℕ) : Fin (m + 1) := ⟨min i m, Nat.lt_succ_of_le (min_le_right _ _)⟩
    let y (i : ℕ) : ℕ := z (idx i)
    have hv (i : ℕ) (hi : i ≤ m) : (idx i : ℕ) = i := min_eq_left hi
    have hinc (i : ℕ) (hi : i < m) : y i < y (i + 1) := by
      have hidx : idx i < idx (i + 1) := by
        change (idx i : ℕ) < (idx (i + 1) : ℕ)
        simpa only [hv i (by omega), hv (i + 1) (by omega)] using Nat.lt_succ_self i
      exact @hzmono (idx i) (idx (i + 1)) hidx
    have hs (i j : ℕ) : i + j ≤ m → y i + j ≤ y (i + j) := by
      induction j with
      | zero => simp
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hnext := hinc (i + j) (by omega)
        change y i + (j + 1) ≤ y ((i + j) + 1)
        omega
    have hy (i : ℕ) (hi : i + 2 ≤ m) : y i + y (i + 2) ≤ 2 * y (i + 1) :=
      @hzwave (idx i) (idx (i + 1)) (idx (i + 2))
        (by rw [hv i (by omega), hv (i + 1) (by omega)] <;> omega)
        (by rw [hv (i + 1) (by omega), hv (i + 2) hi] <;> omega)
    have hend : 0 + m * (m + 1) ≤ y m :=
      Hc y g (Nat.zero_le _) hs hy (fun i _ ↦ hc (idx i))
    have hlt : y m < b := (z (idx m)).isLt
    have he : (m + 1) ^ 2 = m * (m + 1) + (m + 1) := by ring
    omega
  · have hf : sInf {s | P s} ≤ n := csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ hnP
    have hp : (m + 1) ^ 3 + 13 * (m + 1) ≤ 2 * (m + 1) ^ 3 + 18 := by
      cases m with
      | zero => decide
      | succ m =>
        cases m with
        | zero => decide
        | succ m =>
          change (m + 3) ^ 3 + 13 * (m + 3) ≤ 2 * (m + 3) ^ 3 + 18
          ring_nf <;> omega
    have hb : 3 * n + 4 * (m + 1) ≤ (m + 1) ^ 3 + 9 := by omega
    have hq : 3 * (n : ℚ) + 4 * ((m + 1 : ℕ) : ℚ) ≤ ((m + 1 : ℕ) : ℚ) ^ 3 + 9 := by
      exact_mod_cast hb
    calc
      _ ≤ (n : ℚ) := by exact_mod_cast hf
      _ ≤ _ := by
        push_cast at hq ⊢
        linarith only [hq]

end Erdos781
