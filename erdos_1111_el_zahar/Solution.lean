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
# Erdős Problem 1111

*References:*
- [erdosproblems.com/1111](https://www.erdosproblems.com/1111)
- [ElEr85] El-Zahar, M. and Erdős, P., *On the existence of two non-neighboring subgraphs in a
  graph*. Combinatorica 5 (1985), 295-300.
- [NSS24] Nguyen, T., Scott, A. and Seymour, P., *On a problem of El-Zahar and Erdős*.
  J. Combin. Theory Ser. B 165 (2024), 211-222. [arXiv:2303.13449](https://arxiv.org/abs/2303.13449)
- [Wa80b] Wagon, S., *A bound on the chromatic number of graphs without certain induced
  subgraphs*. J. Combin. Theory Ser. B 29 (1980), 345-346.
-/

@[expose] public section

namespace Erdos1111

/-- Two sets `A` and `B` of vertices of `G` are *anticomplete* if they are disjoint and `G` has
no edge between `A` and `B`. -/

def Anticomplete {V : Type*} (G : SimpleGraph V) (A B : Set V) : Prop :=
  Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

/-- Anticomplete sets stay anticomplete when the two sets are swapped. -/
theorem Anticomplete.symm {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (h : Anticomplete G A B) : Anticomplete G B A := by
  obtain ⟨hd, h⟩ := h
  exact ⟨hd.symm, fun b hb a ha hba ↦ h a ha b hb hba.symm⟩

/--
El-Zahar and Erdős [ElEr85] proved the case $c = 3$: $d(t,3)$ exists for every $t$.
-/
theorem erdos_1111.variants.el_zahar_erdos :
    ∀ t : ℕ, 1 ≤ t → ∃ d : ℕ, 1 ≤ d ∧
      ∀ (V : Type*) [Finite V] (G : SimpleGraph V),
        (d : ℕ∞) ≤ G.chromaticNumber → G.CliqueFree t →
          ∃ A B : Set V, Anticomplete G A B ∧
            3 ≤ (G.induce A).chromaticNumber ∧ 3 ≤ (G.induce B).chromaticNumber := by
  classical
  have unpackColor {i j a b : ℕ} (hij : i ≤ j + 1) (hji : j ≤ i + 1)
      (he : 2 * a + i % 2 = 2 * b + j % 2) : i = j ∧ a = b := by
    have hi : i % 2 < 2 := Nat.mod_lt _ (by decide)
    have hj : j % 2 < 2 := Nat.mod_lt _ (by decide)
    have hab : a = b := by omega
    rw [hab] at he
    have hm : i % 2 = j % 2 := Nat.add_left_cancel he
    have di := Nat.mod_add_div i 2
    have dj := Nat.mod_add_div j 2
    have hdiv : i / 2 = j / 2 := by omega
    exact ⟨by omega, hab⟩
  let F : ℕ → ℕ := Nat.rec 0 (fun _ k => 2 * (k + k + k + k + 2))
  intro t _
  refine ⟨F t + 1, by omega, ?_⟩
  intro V _ G hd ht
  by_contra noPair
  let C (s : Set V) (k : ℕ) : Prop := ∃ f : V → ℕ, (∀ x, f x < k) ∧
    ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → f x ≠ f y
  have high {s : Set V} (h : ¬ C s 2) : 3 ≤ (G.induce s).chromaticNumber := by
    suffices H : ∀ n : ℕ, (G.induce s).Colorable n → (3 : ℕ∞) ≤ n by
      simpa [SimpleGraph.chromaticNumber, le_iInf_iff, le_sInf_iff] using H
    intro n hc
    by_cases hn : 3 ≤ n
    · exact_mod_cast hn
    obtain ⟨c⟩ := hc
    exfalso
    apply h
    refine ⟨fun x => if hx : x ∈ s then (c ⟨x, hx⟩).val else 0, ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ s
      · simpa only [dif_pos hx] using
          (lt_of_lt_of_le (c ⟨x, hx⟩).isLt (show n ≤ 2 by omega))
      · simpa only [dif_neg hx] using (show (0 : ℕ) < 2 by decide)
    · intro x hx y hy e he
      simp only [dif_pos hx, dif_pos hy] at he
      exact c.valid (show (G.induce s).Adj ⟨x, hx⟩ ⟨y, hy⟩ from e) (Fin.ext he)
  have other {a b : Set V} (hab : Anticomplete G a b) (ha : ¬ C a 2) : C b 2 := by
    by_contra hb
    exact noPair ⟨a, b, hab, high ha, high hb⟩
  have restrictC {a b : Set V} {k : ℕ} (hab : a ⊆ b) (hc : C b k) : C a k := by
    obtain ⟨f, hf, h⟩ := hc
    exact ⟨f, hf, fun x hx y hy => h x (hab hx) y (hab hy)⟩
  have unionC {a b : Set V} {m n : ℕ} (ha : C a m) (hb : C b n) :
      C (a ∪ b) (m + n) := by
    obtain ⟨f, hf, af⟩ := ha
    obtain ⟨g, hg, bg⟩ := hb
    refine ⟨fun x => if x ∈ a then f x else m + g x, ?_, ?_⟩
    · intro x
      have hfx := hf x
      have hgx := hg x
      by_cases hx : x ∈ a <;> simp [hx] <;> omega
    · intro x hx y hy e
      by_cases u : x ∈ a <;> by_cases v : y ∈ a <;> simp [u, v]
      · exact af x u y v e
      · have := hf x
        omega
      · have := hf y
        omega
      · have := bg x (Or.resolve_left hx u) y (Or.resolve_left hy v) e
        omega
  let N (s : Set V) (x : V) : Set V := {y | y ∈ s ∧ G.Adj x y}
  have bound (s : Set V) (k : ℕ) (hn : ∀ x ∈ s, C (N s x) k) :
      C s (2 * (k + k + k + k + 2)) := by
    let E (x y : V) := x ∈ s ∧ y ∈ s ∧ G.Adj x y
    have rev {x y : V} (e : E x y) : E y x := ⟨e.2.1, e.1, e.2.2.symm⟩
    let W : ℕ → V → V → Prop := Nat.rec (motive := fun _ => V → V → Prop)
      (fun x y => x = y) (fun _ w x y => ∃ z, E x z ∧ w z y)
    let component (x : V) : {a : Set V // a.Nonempty} :=
      ⟨{y | ∃ n, W n x y}, ⟨x, 0, rfl⟩⟩
    let pick (a : {s : Set V // s.Nonempty}) := a.2.choose
    let r (x : V) := pick (component x)
    have same {x y : V} (e : E x y) : r x = r y := by
      apply congrArg pick
      apply Subtype.ext
      exact Set.ext fun z => ⟨fun ⟨n, w⟩ => ⟨n + 1, x, rev e, w⟩,
        fun ⟨n, w⟩ => ⟨n + 1, y, e, w⟩⟩
    have reach (x : V) : ∃ n, W n x (r x) := (component x).2.choose_spec
    let L (x : V) := Nat.find (reach x)
    have path (x : V) : W (L x) x (r x) := Nat.find_spec (reach x)
    have root0 {x : V} (h : L x = 0) : x = r x := by
      have w := path x
      rwa [h] at w
    have step {x y : V} (e : E x y) : L x ≤ L y + 1 := by
      apply Nat.find_min' (reach x)
      change ∃ z, E x z ∧ W (L y) z (r x)
      rw [same e]
      exact ⟨y, e, path y⟩
    have parent (x : V) : ∃ y, L x ≠ 0 → E x y ∧ L y + 1 = L x := by
      cases h : L x with
      | zero => exact ⟨x, by simp⟩
      | succ n =>
        have w := path x
        rw [h] at w
        obtain ⟨y, e, w⟩ := w
        rw [same e] at w
        have lo : L y ≤ n := Nat.find_min' (reach y) w
        have hi := step e
        exact ⟨y, fun _ => ⟨e, by omega⟩⟩
    choose p hp using parent
    let layer (n : ℕ) : Set V := {x | x ∈ s ∧ L x = n}
    have layers (n : ℕ) : C (layer n) (k + k + k + k + 2) := by
      by_cases edge : ∃ x ∈ layer n, ∃ y ∈ layer n, G.Adj x y
      · obtain ⟨x, ⟨xs, xl⟩, y, ⟨ys, yl⟩, xy⟩ := edge
        have e : E x y := ⟨xs, ys, xy⟩
        have nz : n ≠ 0 := fun h =>
          xy.ne ((root0 (xl.trans h)).trans ((same e).trans (root0 (yl.trans h)).symm))
        obtain ⟨px, dx⟩ := hp x (by omega)
        obtain ⟨py, dy⟩ := hp y (by omega)
        let A : Set V := {v | v ∈ s ∧
          (L v + 1 < n ∨ v = p x ∨ v = p y ∨ v = x ∨ v = y)}
        have down {v : V} (hv : v ∈ A) (h : L v ≠ 0) : p v ∈ A := by
          obtain ⟨ev, dv⟩ := hp v h
          refine ⟨ev.2.1, ?_⟩
          rcases hv.2 with l | l | l | l | l
          · exact Or.inl (by omega)
          · exact Or.inl (by rw [dv, l]; omega)
          · exact Or.inl (by rw [dv, l]; omega)
          · simp [l]
          · simp [l]
        have bad : ¬ C A 2 := by
          rintro ⟨f, hf, af⟩
          have eqLevel (i : ℕ) : ∀ u ∈ A, ∀ v ∈ A,
              L u = i → L v = i → r u = r v → f u = f v := by
            induction i with
            | zero =>
              intro u _ v _ hu hv hr
              exact congrArg f ((root0 hu).trans (hr.trans (root0 hv).symm))
            | succ i ih =>
              intro u au v av hu hv hr
              have nu : L u ≠ 0 := by omega
              have nv : L v ≠ 0 := by omega
              obtain ⟨eu, lu⟩ := hp u nu
              obtain ⟨ev, lv⟩ := hp v nv
              have au' := down au nu
              have av' := down av nv
              have eqp := ih _ au' _ av' (by omega) (by omega)
                ((same eu).symm.trans (hr.trans (same ev)))
              have du := af _ au _ au' eu.2.2
              have dv := af _ av _ av' ev.2.2
              have bu := hf u
              have bv := hf v
              have bp := hf (p u)
              omega
          have ax : x ∈ A := ⟨xs, by simp⟩
          have ay : y ∈ A := ⟨ys, by simp⟩
          exact af x ax y ay xy (eqLevel n x ax y ay xl yl (same e))
        let T := ((N s x ∪ N s y) ∪ N s (p x)) ∪ N s (p y)
        have ct : C T (k + k + k + k) :=
          unionC (unionC (unionC (hn x xs) (hn y ys)) (hn _ px.2.1)) (hn _ py.2.1)
        have avoid {z : V} (hz : z ∈ layer n \ T) :
            ¬ G.Adj x z ∧ ¬ G.Adj y z ∧ ¬ G.Adj (p x) z ∧ ¬ G.Adj (p y) z := by
          have zs : z ∈ s := hz.1.1
          simpa [T, N, zs, not_or, and_assoc] using hz.2
        have anti : Anticomplete G A (layer n \ T) := by
          refine ⟨Set.disjoint_left.mpr ?_, ?_⟩
          · intro z za zb
            obtain ⟨bx, by', _, _⟩ := avoid zb
            have dz := zb.1.2
            rcases za.2 with h | rfl | rfl | rfl | rfl
            · omega
            · omega
            · omega
            · exact by' xy.symm
            · exact bx xy
          · intro a ha b hb ab
            obtain ⟨bx, by', bpx, bpy⟩ := avoid hb
            have db := hb.1.2
            have le := step (show E b a from ⟨hb.1.1, ha.1, ab.symm⟩)
            rcases ha.2 with h | rfl | rfl | rfl | rfl
            · omega
            all_goals contradiction
        refine restrictC ?_ (unionC ct (other anti bad))
        intro z hz
        by_cases h : z ∈ T
        · exact Or.inl h
        · exact Or.inr ⟨hz, h⟩
      · refine ⟨fun _ => 0, ?_, ?_⟩
        · intro x
          change 0 < k + k + k + k + 2
          omega
        · intro x hx y hy e
          exact (edge ⟨x, hx, y, hy, e⟩).elim
    choose g hg good using layers
    refine ⟨fun x => 2 * g (L x) x + L x % 2, ?_, ?_⟩
    · intro x
      change 2 * g (L x) x + L x % 2 < 2 * (k + k + k + k + 2)
      have hgx : g (L x) x < k + k + k + k + 2 := hg (L x) x
      have hmx : L x % 2 < 2 := Nat.mod_lt _ (by decide)
      omega
    · intro x hx y hy e he
      change 2 * g (L x) x + L x % 2 = 2 * g (L y) y + L y % 2 at he
      have ee : E x y := ⟨hx, hy, e⟩
      obtain ⟨hL, hcol⟩ := unpackColor (i := L x) (j := L y)
        (a := g (L x) x) (b := g (L y) y) (step ee) (step (rev ee)) he
      rw [← hL] at hcol
      exact good (L x) x ⟨hx, rfl⟩ y ⟨hy, hL.symm⟩ e hcol
  have clique (n : ℕ) : ∀ s, ¬ C s (F n) →
      ∃ q : Finset V, (↑q : Set V) ⊆ s ∧ G.IsNClique n q := by
    induction n with
    | zero =>
      intro s _
      exact ⟨∅, by simp, ⟨by intro v hv; simp at hv, rfl⟩⟩
    | succ n ih =>
      intro s bad
      have ex : ∃ x ∈ s, ¬ C (N s x) (F n) := by
        apply Classical.byContradiction
        intro hno
        apply bad
        change C s (2 * (F n + F n + F n + F n + 2))
        exact bound s (F n) (fun x hx =>
          Classical.byContradiction (fun hc => hno ⟨x, hx, hc⟩))
      obtain ⟨x, hx, h⟩ := ex
      obtain ⟨q, hq, cq, card⟩ := ih _ h
      have nx : x ∉ q := by
        intro hxq
        have hloop : G.Adj x x := (hq hxq).2
        exact hloop.ne rfl
      refine ⟨insert x q, ?_, ⟨?_, by simp [nx, card]⟩⟩
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hx
        · exact (hq ha).1
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with hax | haq
        · rcases Finset.mem_insert.mp hb with hbx | hbq
          · exact (hab (hax.trans hbx.symm)).elim
          · rw [hax]
            exact (hq hbq).2
        · rcases Finset.mem_insert.mp hb with hbx | hbq
          · rw [hbx]
            exact (show G.Adj x a from (hq haq).2).symm
          · exact cq haq hbq hab
  have large : ¬ C Set.univ (F t) := by
    rintro ⟨f, hf, af⟩
    have col : G.Colorable (F t) := by
      refine ⟨⟨fun x => (⟨f x, hf x⟩ : Fin (F t)), ?_⟩⟩
      intro x y e he
      exact af x (Set.mem_univ _) y (Set.mem_univ _) e (congrArg Fin.val he)
    have H : ∀ n : ℕ, G.Colorable n → ((F t + 1 : ℕ) : ℕ∞) ≤ n := by
      simpa [SimpleGraph.chromaticNumber, le_iInf_iff, le_sInf_iff] using hd
    have impossible : F t + 1 ≤ F t := by exact_mod_cast H (F t) col
    omega
  obtain ⟨q, _, hq⟩ := clique t Set.univ large
  exact ht q hq

end Erdos1111
