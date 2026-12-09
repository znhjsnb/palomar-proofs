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
# Erdos Problem 1111: El-Zahar-Erdos d(3,3) <= 8 (Solution)

*Reference:*
- `FormalConjectures/ErdosProblems/1111.lean`
-/

@[expose] public section

namespace Erdos1111

/-- Two sets `A` and `B` of vertices of `G` are *anticomplete* if they are disjoint and `G` has
no edge between `A` and `B`. -/
def Anticomplete {V : Type*} (G : SimpleGraph V) (A B : Set V) : Prop :=
  Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

/--
El-Zahar and Erdős [ElEr85] proved $d(3,3)\leq 8$.
-/
theorem erdos_1111.variants.three_three :
    ∀ (V : Type*) [Finite V] (G : SimpleGraph V),
      8 ≤ G.chromaticNumber → G.CliqueFree 3 →
        ∃ A B : Set V, Anticomplete G A B ∧
          3 ≤ (G.induce A).chromaticNumber ∧ 3 ≤ (G.induce B).chromaticNumber := by
  classical
  intro V _ G hχ ht
  have bound {W : Type _} [Finite W] (H : SimpleGraph W) (k : ℕ) :
      H.chromaticNumber ≤ (k : ℕ∞) ↔ H.Colorable k := by
    first | exact H.chromaticNumber_le_iff_colorable
  have noColor (k : ℕ) (hk : k < 8) (hc : G.Colorable k) : False :=
    (not_le_of_gt hk) (by exact_mod_cast hχ.trans ((bound G k).2 hc))
  have large (S : Set V) (h : ¬ (G.induce S).Colorable 2) :
      3 ≤ (G.induce S).chromaticNumber := by
    by_contra! hs
    refine h ((bound _ 2).1 ?_)
    generalize (G.induce S).chromaticNumber = k at hs ⊢
    cases k using ENat.recTopCoe
    · simp at hs
    · rename_i k
      exact_mod_cast (Nat.le_of_lt_succ (show k < 3 by exact_mod_cast hs))
  let oddWalk (k : ℕ) := k % 2 = 1 ∧ ∃ v, ∃ p : G.Walk v v, p.length = k
  have ex : ∃ k, oddWalk k := by
    by_contra hn
    let s : Setoid V := ⟨fun a b => Nonempty (G.Walk a b),
      ⟨fun _ => ⟨.nil⟩, fun {a b} ⟨p⟩ => ⟨p.reverse⟩,
        fun {a b c} ⟨p⟩ ⟨q⟩ => ⟨p.append q⟩⟩⟩
    let r (x : V) := (Quotient.mk s x).out
    let t (x : V) : G.Walk (r x) x := Classical.choice
      (@Quotient.exact _ s _ _ (Quotient.out_eq (Quotient.mk s x)))
    apply noColor 2 (by decide)
    refine ⟨⟨fun x => ⟨(t x).length % 2, Nat.mod_lt _ (by decide)⟩, ?_⟩⟩
    intro x y hxy e
    have hr : r x = r y := congrArg (fun z : Quotient s => z.out)
      (Quotient.sound (show s.r x y from ⟨.cons hxy .nil⟩))
    have diff {a b : V} (p : G.Walk a x) (q : G.Walk b y) (h : a = b) :
        p.length % 2 ≠ q.length % 2 := by
      subst b
      intro he
      let u := p.append (.cons hxy q.reverse)
      have hu : u.length = p.length + (q.length + 1) := by simp [u] <;> omega
      exact hn ⟨u.length, by omega, a, u, rfl⟩
    exact diff (t x) (t y) hr (congrArg Fin.val e)
  let n := Nat.find ex
  obtain ⟨hodd, a, p, hp⟩ := (Nat.find_spec ex : oddWalk n)
  let w := p.getVert
  have step (i : ℕ) (hi : i < n) : G.Adj (w i) (w (i + 1)) := by
    have : i < p.length := by omega
    change G.Adj (p.getVert i) (p.getVert (i + 1))
    first | apply p.adj_getVert_succ <;> assumption
  have close : w n = w 0 := by
    change p.getVert (Nat.find ex) = p.getVert 0
    rw [← hp] <;> simp
  let A : Set V := {x | ∃ i < n, w i = x}
  let B : Set V := {x | ¬ ∃ i < n, G.Adj (w i) x}
  have wa (i : ℕ) (hi : i ≤ n) : w i ∈ A := by
    rcases lt_or_eq_of_le hi with h | rfl
    · exact ⟨i, h, rfl⟩
    · exact ⟨0, by omega, close.symm⟩
  refine ⟨A, B, ⟨Set.disjoint_left.2 ?_, ?_⟩, large A ?_, large B ?_⟩
  · rintro _ ⟨i, hi, rfl⟩ hb
    obtain ⟨j, hj, e⟩ := wa (i + 1) (by omega)
    exact hb ⟨j, hj, by simpa only [e] using (step i hi).symm⟩
  · rintro _ ⟨i, hi, rfl⟩ b hb he
    exact hb ⟨i, hi, he⟩
  · rintro ⟨⟨c, hc⟩⟩
    let f (i : ℕ) (h : i ≤ n) := c ⟨w i, wa i h⟩
    have par (i : ℕ) (hi : i ≤ n) :
        (f i hi).val = ((f 0 (Nat.zero_le n)).val + i) % 2 := by
      induction i with
      | zero => exact (Nat.mod_eq_of_lt (f 0 hi).isLt).symm
      | succ i ih =>
        have hi' : i ≤ n := by omega
        have prev := ih hi'
        have diff : (f i hi').val ≠ (f (i + 1) hi).val := fun e =>
          @hc ⟨w i, wa _ hi'⟩ ⟨w (i + 1), wa _ hi⟩ (step i (by omega)) (Fin.ext e)
        have hb := (f (i + 1) hi).isLt
        omega
    have h := par n le_rfl
    have e : f n le_rfl = f 0 (Nat.zero_le n) := congrArg c (Subtype.ext close)
    rw [e] at h
    omega
  · rintro ⟨⟨c, hc⟩⟩
    have segment (i j : ℕ) (hij : i ≤ j) (hj : j < n) :
        ∃ q : G.Walk (w i) (w j), q.length = j - i := by
      induction j, hij using Nat.le_induction with
      | base => exact ⟨.nil, by simp⟩
      | succ j hij ih =>
        obtain ⟨q, hq⟩ := ih (by omega)
        exact ⟨q.append (.cons (step j (by omega)) .nil), by simp [hq] <;> omega⟩
    let tag (i : ℕ) : Fin 5 := ⟨if i < 3 then i else 3 + i % 2, by split <;> omega⟩
    have sep {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≤ j)
        {x y : V} (hx : G.Adj (w i) x) (hy : G.Adj (w j) y)
        (hxy : G.Adj x y) (e : tag i = tag j) : False := by
      by_cases h : i = j
      · subst j
        have triangle : G.IsNClique 3 {w i, x, y} := by
          refine ⟨?_, by simp [hx.ne, hy.ne, hxy.ne]⟩
          intro u hu v hv huv
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
            first | exact (huv rfl).elim | assumption | exact hx.symm | exact hy.symm | exact hxy.symm
        first | exact ht _ triangle | exact ht triangle | exact ht ⟨_, triangle⟩
      obtain ⟨h₃, hpar⟩ : 3 ≤ i ∧ (j - i) % 2 = 0 := by
        have he := congrArg Fin.val e
        dsimp [tag] at he
        split at he <;> split at he <;> constructor <;> omega
      obtain ⟨q, hq⟩ := segment i j hij hj
      let u : G.Walk (w j) (w j) := .cons hy (.cons hxy.symm (.cons hx.symm q))
      have hu : u.length = j - i + 3 := by simp [u, hq] <;> omega
      have hm : n ≤ u.length := Nat.find_min' ex
        (show oddWalk u.length from ⟨by omega, w j, u, rfl⟩)
      omega
    let idx (x : V) (hx : x ∉ B) : {i : ℕ // i < n ∧ G.Adj (w i) x} :=
      Classical.indefiniteDescription _ (not_not.mp hx)
    let f (x : V) : Fin 2 ⊕ Fin 5 :=
      if hx : x ∈ B then .inl (c ⟨x, hx⟩) else .inr (tag (idx x hx).1)
    apply noColor 7 (by decide)
    refine ⟨⟨fun x => finSumFinEquiv (f x), ?_⟩⟩
    intro x y hxy h
    have e : f x = f y := finSumFinEquiv.injective h
    by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;> simp [f, hx, hy] at e
    · exact @hc ⟨x, hx⟩ ⟨y, hy⟩ hxy e
    · obtain ⟨hi, ai⟩ := (idx x hx).2
      obtain ⟨hj, aj⟩ := (idx y hy).2
      rcases le_total (idx x hx).1 (idx y hy).1 with hl | hl
      · exact sep hi hj hl ai aj hxy e
      · exact sep hj hi hl aj ai hxy.symm e.symm

end Erdos1111
