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
# Perfect Euler Brick from the Three Cuboid Conjectures (Solution)

*Reference:*
- `FormalConjectures/Wikipedia/EulerBrick.lean`
-/

@[expose] public section

namespace EulerBrick

/-- An **Euler brick** is a rectangular cuboid where all edges and face diagonals have integer lengths. -/
def IsEulerBrick (a b c : ℕ+) : Prop :=
  IsSquare (a^2 + b^2) ∧ IsSquare (a^2 + c^2) ∧ IsSquare (b^2 + c^2)

/-- A **perfect cuboid** is an Euler brick with an integer space diagonal. -/
def IsPerfectCuboid (a b c : ℕ+) : Prop :=
  IsEulerBrick a b c ∧ IsSquare (a^2 + b^2 + c^2)

section Cuboid

open Polynomial

/-- Pairs of integers for which the first Cuboid polynomial is irreducible. -/
def CuboidOneFor (a b : ℤ) : Prop :=
  Irreducible (X ^ 8 + C (6 * (a ^ 2 - b ^ 2)) * X ^ 6
    + C (b ^ 4 - 4 * a ^ 2 * b ^ 2 + a ^ 4) * X ^ 4
    - C (6 * a ^ 2 * b ^ 2 * (a ^ 2 - b ^ 2)) * X ^ 2 + C (a ^ 4 * b ^ 4))

/-- *First Cuboid conjecture*: For all positive coprime integers $a$, $b$ with $a ≠ b$,
the polynomial of the first Cuboid polynomial is irreducible. -/
def CuboidOne : Prop := ∀ ⦃a b : ℤ⦄, gcd a b = 1 → 0 < a → 0 < b → a ≠ b → CuboidOneFor a b

/-- Pairs of integers for which the second Cuboid polynomial is irreducible. -/
def CuboidTwoFor (a b : ℤ) : Prop :=
  Irreducible (X ^ 10 + C ((2 * b ^ 2 + a ^ 2) * (3 * b ^ 2 - 2 * a ^ 2)) * X ^ 8
    + C ((b ^ 8 + 10 * a ^ 2 * b ^ 6 + 4 * a ^ 4 * b ^ 4 - 14 * a ^ 6 * b ^ 2 + a ^ 8)) * X ^ 6
    - C (a ^ 2 * b ^ 2 * (b ^ 8 - 14 * a ^ 2 * b ^ 6
    + 4 * a ^ 4 * b ^ 4 + 10 * a ^ 6 * b ^ 2 + a ^ 8))
    * X ^ 4 - C (a ^ 6 * b ^ 6 * (b ^ 2 + 2 * a ^ 2) * (-2 * b ^ 2 + 3 * a ^ 2))
    * X ^ 2 - C (b ^ 10 * a ^ 10))

/-- *Second Cuboid conjecture*: For all positive coprime integers $a$, $b$ with $a ≠ b$,
the polynomial of the second Cuboid polynomial is irreducible. -/
def CuboidTwo : Prop := ∀ ⦃a b : ℕ⦄, a.Coprime b → 0 < a → 0 < b → a ≠ b → CuboidTwoFor a b

/-- Triplets of integers for which the third Cuboid polynomial is irreducible. -/
def CuboidThreeFor (a b c : ℤ) : Prop :=
  Irreducible (X ^ 12 + C (6 * c ^ 2 - 2 * a ^ 2 - 2 * b ^ 2) * X ^ 10
    + C (c ^ 4 + b ^ 4 + a ^ 4 + 4 * a ^ 2 * c ^ 2 + 4 * b ^ 2 * c ^ 2 - 12 * b ^ 2 * a ^ 2)
    * X ^ 8 + C (6 * a ^ 4 * c ^ 2 + 6 * c ^ 2 * b ^ 4 - 8 * a ^ 2 * b ^ 2 * c ^ 2
    - 2 * c ^ 4 * a ^ 2 - 2 * c ^ 4 * b ^ 2 - 2 * a ^ 4 * b ^ 2 - 2 * b ^ 4 * a ^ 2)
    * X ^ 6 + C (4 * c ^ 2 * b ^ 4 * a ^ 2 + 4 * a ^ 4 * c ^ 2 * b ^ 2
    - 12 * c ^ 4 * a ^ 2 * b ^ 2 + c ^ 4 * a ^ 4 + c ^ 4 * b ^ 4 + a ^ 4 * b ^ 4) * X ^ 4
    + C (6 * a ^ 4 * c ^ 2 * b ^ 4 - 2 * c ^ 4 * a ^ 4 * b ^ 2 - 2 * c ^ 4 * a ^ 2 * b ^ 4)
    * X ^ 2 + C (c ^ 4 * a ^ 4 * b ^ 4))

/-- *Third Cuboid conjecture*:
For all positive, pairwise different coprime integers $a, b, c$ with $b * c ≠ a ^ 2$
and $a * c ≠ b ^ 2$, the polynomial of the third Cuboid polynomial is irreducible. -/
def CuboidThree : Prop := ∀ ⦃a b c : ℤ⦄, gcd a (gcd b c) = 1 → 0 < a → 0 < b →
  0 < c → a ≠ b → b ≠ c → c ≠ a → b * c ≠ a ^ 2 → a * c ≠ b ^ 2 → CuboidThreeFor a b c

theorem cuboid_perfect_euler_brick (h₁ : CuboidOne) (h₂ : CuboidTwo) (h₃ : CuboidThree) :
    ¬ ∃ a b c : ℕ+, IsPerfectCuboid a b c := by
  classical
  let F {R : Type} [CommRing R] (a b c t : R) :=
    ((t^2 - a^2) * (t^2 + b^2) * (t^2 + c^2))^2 +
    ((t^2 - b^2) * (t^2 + a^2) * (t^2 + c^2))^2 +
    (2*t*c * (t^2 + a^2) * (t^2 + b^2))^2 -
    ((t^2 + a^2) * (t^2 + b^2) * (t^2 + c^2))^2
  have exclude (t : ℕ) : ∀ a b c : ℕ, 0 < (t : ℤ) → 0 < (a : ℤ) →
      0 < (b : ℤ) → 0 < (c : ℤ) → (a : ℤ) ≠ b → (b : ℤ) ≠ c → (c : ℤ) ≠ a →
      (b : ℤ)*c ≠ (a : ℤ)^2 → (a : ℤ)*c ≠ (b : ℤ)^2 →
      F (a : ℤ) b c t = 0 → False := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro a b c ht ha hb hc hab hbc hca hba hab' root
      by_cases hg : a.gcd (b.gcd c) = 1
      · have hg' : gcd (a : ℤ) (gcd (b : ℤ) (c : ℤ)) = 1 := by
          first
          | exact_mod_cast hg
          | change ((a.gcd (b.gcd c) : ℕ) : ℤ) = 1
            exact_mod_cast hg
        have irr := h₃ hg' ha hb hc hab hbc hca hba hab'
        let P : ℤ[X] := F (C (a : ℤ)) (C (b : ℤ)) (C (c : ℤ)) X
        have hi : Irreducible P := by
          unfold CuboidThreeFor at irr
          convert irr using 1 <;> simp [P, F, map_add, map_sub, map_mul, map_pow] <;> ring
        have hp : P.IsRoot (t : ℤ) := by simpa [P, F, Polynomial.IsRoot] using root
        have hn : P.IsRoot (-(t : ℤ)) := by
          simp [P, F, Polynomial.IsRoot] <;> dsimp [F] at root <;> linear_combination root
        obtain ⟨q, he⟩ := dvd_iff_isRoot.mpr hp
        rcases hi.isUnit_or_isUnit he with hu | hu
        · exact (hu.map (evalRingHom (t : ℤ))).ne_zero (by simp)
        · change P.eval (-(t : ℤ)) = 0 at hn
          rw [he, eval_mul, eval_sub, eval_X, eval_C] at hn
          exact (hu.map (evalRingHom (-(t : ℤ)))).ne_zero
            ((mul_eq_zero.mp hn).resolve_left (by omega))
      · obtain ⟨p, pp, pd⟩ := Nat.exists_prime_and_dvd hg
        have pbc := dvd_trans pd (Nat.gcd_dvd_right a (b.gcd c))
        have pb := dvd_trans pbc (Nat.gcd_dvd_left b c)
        have pc := dvd_trans pbc (Nat.gcd_dvd_right b c)
        obtain ⟨i, rfl⟩ := dvd_trans pd (Nat.gcd_dvd_left a (b.gcd c))
        obtain ⟨j, rfl⟩ := pb
        obtain ⟨k, rfl⟩ := pc
        let primeFact : Fact p.Prime := ⟨pp⟩
        have hm : (t : ZMod p)^12 = 0 := by
          convert congrArg (fun x : ℤ => (x : ZMod p)) root using 1 <;>
            simp [F] <;> ring
        have hz : (t : ZMod p) = 0 := by
          by_contra hn
          exact (pow_ne_zero 12 hn) hm
        obtain ⟨s, rfl⟩ : p ∣ t := by
          first
          | exact (ZMod.natCast_eq_zero_iff _ _).mp hz
          | exact (ZMod.natCast_eq_zero_iff_dvd _ _).mp hz
          | simpa [ZMod.natCast_eq_zero_iff] using hz
        simp only [Nat.cast_mul] at ht ha hb hc hab hbc hca hba hab' root
        have pp' : 0 < (p : ℤ) := by exact_mod_cast pp.pos
        have pos {n : ℤ} (h : 0 < (p : ℤ)*n) : 0 < n := by
          by_contra! hn
          exact h.not_ge (mul_nonpos_of_nonneg_of_nonpos pp'.le hn)
        have hs := pos ht
        have hs' : 0 < s := by exact_mod_cast hs
        have hlt : s < p*s := by nlinarith only [Nat.mul_le_mul_right s pp.two_le, hs']
        apply ih s hlt i j k hs (pos ha) (pos hb) (pos hc)
          (fun h => hab (congrArg ((p : ℤ) * ·) h))
          (fun h => hbc (congrArg ((p : ℤ) * ·) h))
          (fun h => hca (congrArg ((p : ℤ) * ·) h))
        · exact fun h => hba (by linear_combination (p : ℤ)^2 * h)
        · exact fun h => hab' (by linear_combination (p : ℤ)^2 * h)
        · have H : (p : ℤ)^12 * F (i : ℤ) j k s = 0 := by
            dsimp [F] at root ⊢
            linear_combination root
          exact (mul_eq_zero.mp H).resolve_left (pow_ne_zero _ pp'.ne')
  have excludeInt (t a b c : ℤ) (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
      a ≠ b → b ≠ c → c ≠ a → b*c ≠ a^2 → a*c ≠ b^2 → F a b c t = 0 → False := by
    have rep (v : ℤ) (hv : 0 < v) : ∃ n : ℕ, (n : ℤ) = v :=
      ⟨v.toNat, Int.toNat_of_nonneg hv.le⟩
    obtain ⟨nt, rfl⟩ := rep t ht
    obtain ⟨na, rfl⟩ := rep a ha
    obtain ⟨nb, rfl⟩ := rep b hb
    obtain ⟨nc, rfl⟩ := rep c hc
    exact exclude nt na nb nc ht ha hb hc
  suffices G : ∀ x y z f e d l : ℤ, 0 < x → 0 < y → 0 < z → 0 < f →
      0 < e → 0 < d → 0 < l → x^2 + y^2 = f^2 → x^2 + z^2 = e^2 →
      y^2 + z^2 = d^2 → x^2 + y^2 + z^2 = l^2 → False by
    rintro ⟨x, y, z, ⟨⟨hf, he, hd⟩, hl⟩⟩
    have diag {m : ℕ+} (h : IsSquare m) :
        ∃ n : ℤ, 0 < n ∧ ((m : ℕ) : ℤ) = n^2 := by
      obtain ⟨r, rfl⟩ := h
      exact ⟨(r : ℕ), by exact_mod_cast r.2, by simp [pow_two]⟩
    obtain ⟨f, pf, ef⟩ := diag hf
    obtain ⟨e, pe, ee⟩ := diag he
    obtain ⟨d, pd, ed⟩ := diag hd
    obtain ⟨l, pl, el⟩ := diag hl
    exact G (x : ℕ) (y : ℕ) (z : ℕ) f e d l (by exact_mod_cast x.2)
      (by exact_mod_cast y.2) (by exact_mod_cast z.2) pf pe pd pl
      (by simpa [pow_two] using ef) (by simpa [pow_two] using ee)
      (by simpa [pow_two] using ed) (by simpa [pow_two] using el)
  intro x y z f e d l hx hy hz hf he hd hl ef ee ed el
  have hxy : x ≠ y := by
    intro h
    subst y
    have H : ((f : ℚ) / x)^2 = 2 := by
      have h' : (x : ℚ)^2 + (x : ℚ)^2 = (f : ℚ)^2 := by exact_mod_cast ef
      field_simp [show (x : ℚ) ≠ 0 by exact_mod_cast hx.ne'] <;> nlinarith only [h']
    have H' : (((f : ℚ) / x : ℚ) : ℝ)^2 = 2 := by exact_mod_cast H
    refine irrational_sqrt_two ⟨(f : ℚ) / x, ?_⟩
    rw [← H', Real.sqrt_sq (show 0 ≤ (((f : ℚ) / x : ℚ) : ℝ) by positivity)]
  have dx : x^2 + d^2 = l^2 := by linarith only [ed, el]
  have dy : y^2 + e^2 = l^2 := by linarith only [ee, el]
  have dz : z^2 + f^2 = l^2 := by linarith only [ef, el]
  have leg {u v w : ℤ} (hw : 0 < w) (hv : 0 < v) (h : u^2 + v^2 = w^2) : u < w := by
    by_contra! hn
    nlinarith only [h, show 0 < v^2 by positivity,
      mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ u+w by omega)]
  have hdl : d < l := leg hl hx (by linarith only [dx])
  have hel : e < l := leg hl hy (by linarith only [dy])
  have hxf : x < f := leg hf hy ef
  have hyf : y < f := leg hf hx (by linarith only [ef])
  have hzd : z < d := leg hd hy (by linarith only [ed])
  have hze : z < e := leg he hx (by linarith only [ee])
  let T := (l+x)*(l+y)*z
  let A := d*(l+y)*z
  let B := e*(l+x)*z
  let U := (l+x)*(l+y)*(l+f)
  have pT : 0 < T := by dsimp [T]; positivity
  have pA : 0 < A := by dsimp [A]; positivity
  have pB : 0 < B := by dsimp [B]; positivity
  have pU : 0 < U := by dsimp [U]; positivity
  have aT : A < T := by dsimp [A, T]; gcongr <;> first | positivity | omega
  have bT : B < T := by
    dsimp [B, T]
    rw [mul_comm (l+x) (l+y)]
    gcongr <;> first | positivity | omega
  have tU : T < U := by dsimp [T, U]; gcongr <;> first | positivity | omega
  have au : T^2 < A*U := by
    have h : z*(l+x) < d*(l+f) := by gcongr <;> first | positivity | omega
    calc
      T^2 = (z*(l+x))*((l+x)*(l+y)^2*z) := by
        change ((l+x)*(l+y)*z)^2 = _
        ring
      _ < (d*(l+f))*((l+x)*(l+y)^2*z) := mul_lt_mul_of_pos_right h (by positivity)
      _ = A*U := by
        change _ = (d*(l+y)*z)*((l+x)*(l+y)*(l+f))
        ring
  have bu : T^2 < B*U := by
    have h : z*(l+y) < e*(l+f) := by gcongr <;> first | positivity | omega
    calc
      T^2 = (z*(l+y))*((l+y)*(l+x)^2*z) := by
        change ((l+x)*(l+y)*z)^2 = _
        ring
      _ < (e*(l+f))*((l+y)*(l+x)^2*z) := mul_lt_mul_of_pos_right h (by positivity)
      _ = B*U := by
        change _ = (e*(l+x)*z)*((l+x)*(l+y)*(l+f))
        ring
  have cx : l*(T^2-A^2) = x*(T^2+A^2) := by
    dsimp [T, A]
    linear_combination -(l+x) * ((l+y)*z)^2 * dx
  have cy : l*(T^2-B^2) = y*(T^2+B^2) := by
    dsimp [T, B]
    linear_combination -(l+y) * ((l+x)*z)^2 * dy
  have cz : l*(2*T*U) = z*(T^2+U^2) := by
    dsimp [T, U]
    linear_combination -z * ((l+x)*(l+y))^2 * dz
  have hAB : A ≠ B := by
    intro h
    rw [← h] at cy
    exact hxy (mul_right_cancel₀ (show T^2+A^2 ≠ 0 by positivity) (cx.symm.trans cy))
  have combine {r s q u v w : ℤ} (er : l*r = x*u) (es : l*s = y*v) (eq : l*q = z*w) :
      (r*v*w)^2 + (s*u*w)^2 + (q*u*v)^2 - (u*v*w)^2 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hl.ne')
    linear_combination (v*w)^2 * (l*r+x*u) * er + (u*w)^2 * (l*s+y*v) * es +
      (u*v)^2 * (l*q+z*w) * eq + (u*v*w)^2 * el
  have a2 : A^2 < T^2 := by gcongr <;> first | positivity | omega
  have b2 : B^2 < T^2 := by gcongr <;> first | positivity | omega
  have root : F A B U T = 0 := combine cx cy cz
  exact excludeInt T A B U pT pA pB pU hAB (bT.trans tU).ne (aT.trans tU).ne'
    (a2.trans bu).ne' (b2.trans au).ne' root

end Cuboid

end EulerBrick
