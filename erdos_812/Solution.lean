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
# Erdős Problem 812

*References:*
- [erdosproblems.com/812](https://www.erdosproblems.com/812)
- [BEFS89] Burr, S. A. and Erd\H{o}s, P. and Faudree, R. J. and Schelp, R. H., On the difference
  between consecutive {R}amsey numbers. Utilitas Math. (1989), 115--118.
-/

@[expose] public section


namespace Combinatorics

/-- The `r`-uniform hypergraph Ramsey number `R_r(n)`. -/
noncomputable def hypergraphRamsey (r n : ℕ) : ℕ :=
  sInf { m | ∀ (c : Finset (Fin m) → Bool),
    ∃ (S : Finset (Fin m)), S.card = n ∧
      ∃ (color : Bool), ∀ (e : Finset (Fin m)), e ⊆ S → e.card = r → c e = color }

end Combinatorics

open Combinatorics Filter
open scoped Topology

namespace Erdos812

/-- $R(n)$ denotes the diagonal Ramsey number $R(n,n)$, i.e., `hypergraphRamsey 2 n`. -/
local notation "R" => hypergraphRamsey 2

/--
Is it true that $\frac{R(n+1)}{R(n)}\geq 1+c$ for some constant $c>0$, for all large $n$?
-/

/--
Burr, Erdős, Faudree, and Schelp [BEFS89] proved that $R(n+1)-R(n) \geq 4n-8$ for all $n\geq 2$.
-/
theorem erdos_812.variants.lower_bound :
    ∀ n : ℕ, n ≥ 2 → (R (n + 1) : ℤ) - (R n : ℤ) ≥ 4 * (n : ℤ) - 8 := by
  classical
  intro n hn
  let mono {V : Type} (r : V → V → Prop) (s : Finset V) :=
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → r x y
  let cap {V : Type} (r : V → V → Prop) (u : Finset V) (k : ℕ) :=
    ∀ s ⊆ u, mono r s → s.card ≤ k
  let neg {V : Type} (r : V → V → Prop) (x y : V) := ¬r x y
  let sym {V : Type} (r : V → V → Prop) := ∀ x y, r x y → r y x
  have flip {V : Type} (r : V → V → Prop) : neg (neg r) = r := by
    funext x y
    simp [neg]
  have nsym {V : Type} {r : V → V → Prop} (h : sym r) : sym (neg r) :=
    fun x y hx hy => hx (h y x hy)
  have parts {A B C : Type} (u : Finset A) (v : Finset B) (w : Finset C)
      {t : Finset (A ⊕ (B ⊕ C))} (ht : t ⊆ u.disjSum (v.disjSum w)) :
      ∃ a ⊆ u, ∃ b ⊆ v, ∃ c ⊆ w, t = a.disjSum (b.disjSum c) := by
    refine ⟨u.filter (fun i => Sum.inl i ∈ t), Finset.filter_subset ..,
      v.filter (fun i => Sum.inr (Sum.inl i) ∈ t), Finset.filter_subset ..,
      w.filter (fun i => Sum.inr (Sum.inr i) ∈ t), Finset.filter_subset .., ?_⟩
    ext i
    constructor
    · intro hi
      have hu := ht hi
      rcases i with i | (i | i) <;> simpa [hi] using hu
    · rcases i with i | (i | i) <;> simp <;> tauto
  have extend {V : Type} (u : Finset V) (r : V → V → Prop) (p q m : ℕ)
      (hr : sym r) (br : cap r u p) (bb : cap (neg r) u q) (hp : m ≤ p + 1)
      (hq : m < q) :
      ∃ (W : Type) (v : Finset W) (e : W → W → Prop), sym e ∧
        v.card = u.card + 2 * m ∧ cap e v (p + 1) ∧ cap (neg e) v q := by
    dsimp [sym] at hr
    by_cases hs : ∃ s ⊆ u, s.card = m ∧ mono (neg r) s
    · obtain ⟨s, hsu, hsm, hsi⟩ := hs
      let e : (V ⊕ (V ⊕ V)) → (V ⊕ (V ⊕ V)) → Prop
        | .inl x, .inl y => r x y
        | .inl x, .inr (.inl y) => x = y ∨ r x y
        | .inr (.inl x), .inl y => x = y ∨ r x y
        | .inl x, .inr (.inr y) => x ∉ s ∨ x = y
        | .inr (.inr x), .inl y => y ∉ s ∨ x = y
        | .inr (.inl x), .inr (.inr y) => x ≠ y
        | .inr (.inr x), .inr (.inl y) => x ≠ y
        | _, _ => False
      refine ⟨_, u.disjSum (s.disjSum s), e, ?_, by simp [hsm, two_mul], ?_, ?_⟩
      · intro x y
        rcases x with x | (x | x) <;> rcases y with y | (y | y) <;>
          simp [e, eq_comm] <;> grind
      · intro t ht hm
        obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := parts u s s ht
        simp [mono, Sum.forall, e] at hm
        have ha₁ := br a ha (by dsimp [mono]; grind)
        have hb₁ : b.card ≤ 1 := Finset.card_le_one.mpr (by grind)
        have hc₁ : c.card ≤ 1 := Finset.card_le_one.mpr (by grind)
        simp only [Finset.card_disjSum]
        by_cases h : c.Nonempty
        · obtain ⟨j, hj⟩ := h
          have hd : Disjoint a b := Finset.disjoint_left.mpr (by
            intro x hxa hxb
            have := hb hxb
            grind)
          have hab := br (a ∪ b) (Finset.union_subset ha (hb.trans hsu)) (by
            simp only [mono, Finset.mem_union]
            grind)
          rw [Finset.card_union_of_disjoint hd] at hab
          omega
        · have : c.card = 0 := by simp [Finset.not_nonempty_iff_eq_empty.mp h]
          omega
      · intro t ht hm
        obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := parts u s s ht
        simp [mono, neg, Sum.forall, e] at hm
        simp only [Finset.card_disjSum]
        by_cases h : c.Nonempty
        · obtain ⟨j, hj⟩ := h
          have has : a ⊆ s := by intro x hx; grind
          have hd : Disjoint a c := Finset.disjoint_left.mpr (by grind)
          have hb₁ : b.card ≤ 1 := Finset.card_le_one.mpr (by grind)
          have hac := Finset.card_le_card (Finset.union_subset has hc)
          rw [Finset.card_union_of_disjoint hd] at hac
          omega
        · have hc₀ : c.card = 0 := by simp [Finset.not_nonempty_iff_eq_empty.mp h]
          have hd : Disjoint a b := Finset.disjoint_left.mpr (by grind)
          have hbs (x : V) (hx : x ∈ b) : x ∈ s := hb hx
          have hab := bb (a ∪ b) (Finset.union_subset ha (hb.trans hsu)) (by
            simp only [mono, neg, Finset.mem_union]
            dsimp [mono, neg] at hsi
            grind)
          rw [Finset.card_union_of_disjoint hd] at hab
          omega
    · let z := Finset.range m
      let e : (V ⊕ (ℕ ⊕ ℕ)) → (V ⊕ (ℕ ⊕ ℕ)) → Prop
        | .inl x, .inl y => r x y
        | .inr (.inl _), .inr (.inl _) => True
        | .inr (.inr _), .inr (.inr _) => True
        | _, _ => False
      refine ⟨_, u.disjSum (z.disjSum z), e, ?_, by simp [z, two_mul], ?_, ?_⟩
      · intro x y
        rcases x with x | (x | x) <;> rcases y with y | (y | y) <;>
          simp [e] <;> grind
      · intro t ht hm
        obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := parts u z z ht
        simp [mono, Sum.forall, e] at hm
        have excl {A B : Type} (i : Finset A) (j : Finset B)
            (h : ∀ x ∈ i, ∀ y ∈ j, False) : i.card = 0 ∨ j.card = 0 := by
          by_cases hi : i.Nonempty
          · obtain ⟨x, hx⟩ := hi
            have hj : ¬j.Nonempty := fun ⟨y, hy⟩ => h x hx y hy
            simp [Finset.not_nonempty_iff_eq_empty.mp hj]
          · simp [Finset.not_nonempty_iff_eq_empty.mp hi]
        have hab := excl a b (by grind)
        have hac := excl a c (by grind)
        have hbc := excl b c (by grind)
        have ha₁ := br a ha (by dsimp [mono]; grind)
        have hb₁ : b.card ≤ m := by simpa [z] using Finset.card_le_card hb
        have hc₁ : c.card ≤ m := by simpa [z] using Finset.card_le_card hc
        simp only [Finset.card_disjSum]
        omega
      · intro t ht hm
        obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := parts u z z ht
        simp [mono, neg, Sum.forall, e] at hm
        have hma : mono (neg r) a := by dsimp [mono, neg]; grind
        have ha₁ : a.card < m := by
          by_contra! hle
          obtain ⟨s, hsa, hsm⟩ := Finset.exists_subset_card_eq hle
          exact hs ⟨s, hsa.trans ha, hsm, fun x hx y hy => hma x (hsa hx) y (hsa hy)⟩
        have hb₁ : b.card ≤ 1 := Finset.card_le_one.mpr (by grind)
        have hc₁ : c.card ≤ 1 := Finset.card_le_one.mpr (by grind)
        simp only [Finset.card_disjSum]
        omega
  let bad (k N : ℕ) := ∃ r : Fin N → Fin N → Prop,
    sym r ∧ cap r Finset.univ k ∧ cap (neg r) Finset.univ k
  have colors {K : Type} (e : K ≃ Fin 2) (k N : ℕ) :
      (∀ f : Finset (Fin N) → K, ∃ s : Finset (Fin N), s.card = k + 1 ∧
        ∃ b, ∀ t ∈ s.powersetCard 2, f t = b) ↔ ¬bad k N := by
    let lo := e.symm 0
    let hi := e.symm 1
    have lh : lo ≠ hi := fun h => (by decide : (0 : Fin 2) ≠ 1) (e.symm.injective h)
    have two (x : K) : x = lo ∨ x = hi := by
      have h : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
      rcases h (e x) with h | h
      · exact Or.inl (by simpa [lo] using congrArg e.symm h)
      · exact Or.inr (by simpa [hi] using congrArg e.symm h)
    constructor
    · rintro H ⟨r, hr, br, bb⟩
      let f (t : Finset (Fin N)) :=
        if ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ r x y then hi else lo
      obtain ⟨s, hsc, b, hb⟩ := H f
      have pair {x y : Fin N} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
          (if r x y then hi else lo) = b := by
        have ht : ({x, y} : Finset (Fin N)) ∈ s.powersetCard 2 := by
          simp [Finset.mem_powersetCard, Finset.insert_subset_iff, hx, hy, hxy]
        have he : (∃ a ∈ ({x, y} : Finset (Fin N)), ∃ d ∈ ({x, y} : Finset (Fin N)),
            a ≠ d ∧ r a d) ↔ r x y := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨a, ha, d, hd, had, h⟩
            dsimp [sym] at hr
            grind
          · exact fun h => ⟨x, Or.inl rfl, y, Or.inr rfl, hxy, h⟩
        simpa only [f, he] using hb {x, y} ht
      by_cases h : hi = b
      · have hc := br s (Finset.subset_univ _) (by
          intro x hx y hy hxy
          by_contra hno
          have he := pair hx hy hxy
          rw [if_neg hno] at he
          exact lh (he.trans h.symm))
        omega
      · have hc := bb s (Finset.subset_univ _) (by
          intro x hx y hy hxy hyes
          exact h (by simpa [hyes] using pair hx hy hxy))
        omega
    · intro hn f
      by_contra h
      let r (x y : Fin N) := f {x, y} = hi
      have hr : sym r := by
        intro x y hxy
        change f {y, x} = hi
        rw [Finset.pair_comm y x]
        exact hxy
      have bound (b : K) : cap (fun x y => f {x, y} = b) Finset.univ k := by
        intro t _ hm
        by_contra! hle
        obtain ⟨s, hst, hsc⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ t.card by omega)
        apply h
        refine ⟨s, hsc, b, ?_⟩
        intro a ha
        obtain ⟨has, hac⟩ := Finset.mem_powersetCard.mp ha
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hac
        exact hm x (hst (has (by simp))) y (hst (has (by simp))) hxy
      refine hn ⟨r, hr, bound hi, ?_⟩
      intro t ht hm
      apply bound lo t ht
      intro x hx y hy hxy
      exact (two (f {x, y})).resolve_right (hm x hx y hy hxy)
  have desc (k : ℕ) : R (k + 1) = sInf {N | ¬bad k N} := by
    simp only [hypergraphRamsey]
    apply congrArg (fun s : Set ℕ => sInf s)
    apply Set.ext
    intro N
    simp only [Set.mem_ofPred_eq, Finset.mem_powersetCard, and_imp] at colors ⊢
    apply colors
    exact (Fintype.equivFin _).trans (finCongr (by decide))
  have cut {V : Type} {r : V → V → Prop} {u v : Finset V} {k : ℕ}
      (h : cap r u k) (hs : v ⊆ u) : cap r v k :=
    fun a ha => h a (ha.trans hs)
  have neighbor {V : Type} (r : V → V → Prop) (hr : sym r) {u : Finset V}
      {x : V} {k : ℕ} (hx : x ∈ u) (h : cap r u (k + 1)) :
      cap r ((u.erase x).filter (r x)) k := by
    intro t ht hm
    have ht' (i : V) (hi : i ∈ t) := Finset.mem_filter.mp (ht hi)
    have hxt : x ∉ t := fun hh => (Finset.mem_erase.mp (ht' x hh).1).1 rfl
    have hh := h (insert x t) (by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hx
      · exact (Finset.mem_erase.mp (ht' i hi).1).2) (by
      intro i hi j hj hij
      rcases Finset.mem_insert.mp hi with hix | hit
      · subst i
        rcases Finset.mem_insert.mp hj with hjx | hjt
        · exact (hij hjx.symm).elim
        · exact (ht' j hjt).2
      · rcases Finset.mem_insert.mp hj with hjx | hjt
        · subst j
          exact hr x i (ht' i hit).2
        · exact hm i hit j hjt hij)
    simpa [hxt] using hh
  have zeroCap {V : Type} {r : V → V → Prop} {u : Finset V}
      (h : cap r u 0) : u.card = 0 := by
    by_contra hz
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hz)
    have hh := h {x} (by simpa using hx) (by simp [mono])
    simp at hh
  have finiteBound (p q : ℕ) : ∃ K : ℕ, ∀ (V : Type) (u : Finset V)
      (r : V → V → Prop), sym r → cap r u p → cap (neg r) u q → u.card ≤ K := by
    induction p generalizing q with
    | zero => exact ⟨0, fun _ _ _ _ h _ => (zeroCap h).le⟩
    | succ p ih =>
      induction q with
      | zero => exact ⟨0, fun _ _ _ _ _ h => (zeroCap h).le⟩
      | succ q jh =>
        obtain ⟨A, hA⟩ := ih (q + 1)
        obtain ⟨B, hB⟩ := jh
        refine ⟨A + B + 1, ?_⟩
        intro V u r hr br bb
        by_cases hu : u.Nonempty
        · obtain ⟨x, hx⟩ := hu
          let v := u.erase x
          have sub (f : V → Prop) [DecidablePred f] : v.filter f ⊆ u :=
            (Finset.filter_subset ..).trans (Finset.erase_subset ..)
          have ha : (v.filter (r x)).card ≤ A :=
            hA V _ r hr (neighbor r hr hx br) (cut bb (sub (r x)))
          have hb : (v.filter (fun y => ¬ r x y)).card ≤ B := by
            refine hB V _ r hr (cut br (sub (fun y => ¬ r x y))) ?_
            refine cut (neighbor (neg r) (nsym hr) hx bb) ?_
            intro y hy
            simpa only [v, Finset.mem_filter, neg] using hy
          have hs : (v.filter (r x)).card + (v.filter (fun y => ¬ r x y)).card = v.card :=
            Finset.card_filter_add_card_filter_not (s := v) (p := r x)
          have he : v.card + 1 = u.card := Finset.card_erase_add_one hx
          rw [← he, ← hs]
          exact Nat.succ_le_succ (Nat.add_le_add ha hb)
        · simp [Finset.not_nonempty_iff_eq_empty.mp hu]
  have atRamsey (k : ℕ) : ¬bad k (R (k + 1)) := by
    rw [desc k]
    obtain ⟨K, hK⟩ := finiteBound k k
    have H : ({N | ¬bad k N} : Set ℕ).Nonempty := by
      refine ⟨K + 1, ?_⟩
      rintro ⟨r, hr, br, bb⟩
      have h := hK (Fin (K + 1)) Finset.univ r hr br bb
      simp at h
    exact Nat.sInf_mem H
  have restrict {V : Type} (u : Finset V) (r : V → V → Prop) {k N : ℕ}
      (hN : N ≤ u.card) (hr : sym r) (br : cap r u k) (bb : cap (neg r) u k) :
      bad k N := by
    let e := (Fintype.equivFin ↥u).symm
    have hc : N ≤ Fintype.card ↥u := by simpa using hN
    let f (i : Fin N) : ↥u := e ⟨i.val, lt_of_lt_of_le i.isLt hc⟩
    let g : Fin N ↪ V := ⟨fun i => (f i).val, by
      intro i j hij
      have h := e.injective (show f i = f j from Subtype.ext hij)
      have hv := congrArg (fun z : Fin (Fintype.card ↥u) => z.val) h
      exact Fin.ext hv⟩
    have pull (a : V → V → Prop) (h : cap a u k) :
        cap (fun i j => a (g i) (g j)) Finset.univ k := by
      intro s _ hm
      have hh := h (s.map g) (by
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
        exact (f i).property) (by
        intro x hx y hy hxy
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
        exact hm i hi j hj (fun h => hxy (congrArg g h)))
      simpa using hh
    exact ⟨fun i j => r (g i) (g j), fun i j => hr _ _, pull r br, pull (neg r) bb⟩
  let k := n - 1
  let m := n - 2
  have hk : k + 1 = n := by dsimp [k]; omega
  have base : bad k (R n - 1) := by
    by_contra h
    have he := desc k
    rw [hk] at he
    have hle : R n ≤ R n - 1 :=
      he.le.trans (Nat.sInf_le (show R n - 1 ∈ {N | ¬bad k N} from h))
    have hz : R n = 0 := by omega
    rw [hz] at h
    apply h
    refine ⟨fun _ _ => False, by intro x; exact Fin.elim0 x, ?_, ?_⟩ <;>
      intro t ht _ <;>
      have hh : t.card ≤ 0 := by simpa using Finset.card_le_card ht
    all_goals omega
  obtain ⟨r, hr, br, bb⟩ := base
  have hmk : m < k := by dsimp [m, k]; omega
  obtain ⟨W, v, e, he, hv, be, bne⟩ :=
    extend Finset.univ r k k m hr br bb (by omega) hmk
  obtain ⟨X, w, f, hf, hw, bf, bnf⟩ :=
    extend v (neg e) k (k + 1) m (nsym he) bne (by simpa only [flip] using be)
      (by omega) (by omega)
  have hwlt : w.card < R (n + 1) := by
    by_contra! hle
    exact atRamsey n (restrict w f hle hf (by simpa only [hk] using bf)
      (by simpa only [hk] using bnf))
  simp only [Finset.card_univ, Fintype.card_fin] at hv
  dsimp [m] at hv hw
  omega

--  TODO: Add Erdos Problem 165 implication when Erdos Problem 165 is formalized.

end Erdos812
