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
# Erdős Problem 750

*References:*
- [erdosproblems.com/750](https://www.erdosproblems.com/750)
- [EHS82] Erdős, P. and Hajnal, A. and Szemerédi, E., On almost bipartite large chromatic graphs.
  Theory and practice of combinatorics (1982), 117-123.
- [Er69b] Erdős, P., Problems and results in chromatic graph theory. Proof Techniques in Graph
  Theory (1969), 27-35.
- [Er94b] Erdős, Paul, _Some problems in number theory, combinatorics and combinatorial geometry_.
  Math. Pannon. (1994), 261-269.
- [Er95d] Erdős, Paul, On some problems in combinatorial set theory. Publ. Inst. Math. (Beograd)
  (N.S.) (1995), 61-65.
- [ErHa67b] Erdős, P. and Hajnal, András, On chromatic graphs. Mat. Lapok (1967), 1--4.
- [UlamErdos750](https://www.ulam.ai/research/erdos750.pdf)
- [St85] Stiebitz, M., _Beiträge zur Theorie der färbungskritischen Graphen_. Habilitation,
  TH Ilmenau (1985).
- [SaSt89] Sachs, H. and Stiebitz, M., _On constructive methods in the theory of colour-critical
  graphs_. Discrete Math. (1989), 287-296.
- [MuSt19] Müller, T. and Stehlík, M., _Generalised Mycielski graphs and the Borsuk-Ulam theorem_.
  Electron. J. Combin. (2019), P4.8.
-/

@[expose] public section

open Filter Finset NNReal SimpleGraph

universe u

namespace Erdos750

/--
Vertices of the generalised Mycielskian $M_s(G)$: $s$ copies of the vertices of $G$, one per
level, and a single apex.
-/

abbrev MycVerts (s : ℕ) (V : Type u) : Type u := (Fin s × V) ⊕ Unit

/--
Adjacency of the generalised Mycielskian, before `SimpleGraph.fromRel` packages it as a graph.

Two level-`0` vertices are adjacent when the underlying vertices are; a level-`i` vertex and a
level-`i + 1` vertex are adjacent when the underlying vertices are; and the apex is adjacent to
every vertex on the top level. The relation is already symmetric and irreflexive, so `fromRel`
changes nothing about it.
-/
def MycAdj (s : ℕ) {V : Type u} (G : SimpleGraph V) : MycVerts s V → MycVerts s V → Prop
  | Sum.inl (i, u), Sum.inl (j, v) =>
      (i.val = 0 ∧ j.val = 0 ∧ G.Adj u v) ∨ (j.val = i.val + 1 ∧ G.Adj u v) ∨
        (i.val = j.val + 1 ∧ G.Adj u v)
  | Sum.inl (i, _), Sum.inr () => i.val + 1 = s
  | Sum.inr (), Sum.inl (i, _) => i.val + 1 = s
  | Sum.inr (), Sum.inr () => False

/--
The **generalised Mycielskian** $M_s(G)$. $M_2(G)$ is the classical Mycielskian, and $M_1(G)$
adds a vertex joined to everything.
-/
def genMyc (s : ℕ) {V : Type u} (G : SimpleGraph V) : SimpleGraph (MycVerts s V) :=
  .fromRel (MycAdj s G)

/-- The apex of $M_s(G)$ is adjacent to every vertex on the top level. -/
theorem genMyc_apex_adj_top {V : Type u} (G : SimpleGraph V) (s : ℕ) (hs : 0 < s) (v : V) :
    (genMyc s G).Adj (Sum.inr ()) (Sum.inl (⟨s - 1, by omega⟩, v)) := by
  refine ⟨by simp, Or.inl ?_⟩
  show s - 1 + 1 = s
  omega

/-- Two level-`0` vertices of $M_s(G)$ are adjacent exactly when the underlying vertices are. -/
theorem genMyc_adj_level_zero {V : Type u} (G : SimpleGraph V) {s : ℕ} (hs : 0 < s) {u v : V}
    (huv : G.Adj u v) :
    (genMyc s G).Adj (Sum.inl (⟨0, hs⟩, u)) (Sum.inl (⟨0, hs⟩, v)) := by
  refine ⟨by simpa using huv.ne, Or.inl ?_⟩
  exact Or.inl ⟨rfl, rfl, huv⟩

/--
`G` belongs to the class $M_r$, meaning it is built from $K_2$ by $r - 2$ generalised
Mycielskians. Stiebitz's theorem is about this class and not about arbitrary graphs: it is false
that $\chi(M_s(H)) = \chi(H) + 1$ for every $H$ and every $s$.
-/
def IsRecursivelyBuiltMr : ∀ (_r : ℕ) {_V : Type u} (_G : SimpleGraph _V), Prop
  | 0, _, _ => False
  | 1, _, _ => False
  | 2, _, G => Nonempty (G ≃g completeGraph (Fin 2))
  | r + 3, _, G => ∃ (W : Type u) (H : SimpleGraph W) (s : ℕ),
      1 ≤ s ∧ IsRecursivelyBuiltMr (r + 2) H ∧ Nonempty (G ≃g genMyc s H)

/--
In [Er69b] Erdős conjectures this for $f(m)=\epsilon m$ for any fixed $\epsilon>0$. This follows
from a result of Erdős, Hajnal, and Szemerédi [EHS82], as described by Sellke in the comments.
-/
theorem erdos_750.variants.epsilon :
    ∀ (ε : ℝ≥0), ε > 0 →
      ∃ (V : Type*) (G : SimpleGraph V), G.chromaticNumber = ⊤ ∧
        ∀ (m : ℕ) (S : Set V), 0 < m → S.ncard = m →
          ∃ I ⊆ S, G.IsIndepSet I ∧ m / 2 - ε * m ≤ I.ncard := by
  classical
  intro ε hε
  have hε' : 0 < (ε : ℝ) := by exact_mod_cast hε
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / (ε : ℝ))
  have shift : ∀ (k : ℕ) (C : Type) [Fintype C] (f : (Fin (k + 1) → ℕ) → C),
      ∃ s : ℕ → ℕ, StrictMono s ∧ f (fun i => s i.val) = f (fun i => s (i.val + 1)) := by
    intro k
    induction k with
    | zero =>
      intro C inst f
      let c (a : ℕ) := f (fun _ => a)
      obtain ⟨a, b, hab, he⟩ : ∃ a b : ℕ, a < b ∧ c a = c b := by
        by_contra! h
        have hc : Function.Injective c := by
          intro a b e
          exact le_antisymm (le_of_not_gt fun t => h b a t e.symm)
            (le_of_not_gt fun t => h a b t e)
        have hcard := Fintype.card_le_of_injective
          (fun i : Fin (Fintype.card C + 1) => c i.val) (hc.comp Fin.val_injective)
        simpa using hcard
      let s : ℕ → ℕ
        | 0 => a
        | j + 1 => b + j
      refine ⟨s, strictMono_nat_of_lt_succ ?_, ?_⟩
      · rintro (_ | j)
        · exact hab
        · exact Nat.lt_succ_self _
      · have hz (i : Fin 1) : i.val = 0 := by omega
        simpa [c, s, hz] using he
    | succ k ih =>
      intro C inst f
      let D (u : Fin (k + 1) → ℕ) := univ.filter fun c : C =>
        ∃ t : ℕ → ℕ, StrictMono t ∧ (∀ i, t i.val = u i) ∧ f (fun i => t i.val) = c
      obtain ⟨s, hs, he⟩ := ih (Finset C) D
      have hm : f (fun i => s i.val) ∈ D (fun i => s i.val) :=
        mem_filter.mpr ⟨mem_univ _, s, hs, fun _ => rfl, rfl⟩
      rw [he] at hm
      obtain ⟨t, ht, hts, hc⟩ := (mem_filter.mp hm).2
      let z : ℕ → ℕ
        | 0 => s 0
        | j + 1 => t j
      refine ⟨z, strictMono_nat_of_lt_succ ?_, ?_⟩
      · rintro (_ | j)
        · exact lt_of_lt_of_eq (hs (Nat.zero_lt_succ 0)) (hts ⟨0, by omega⟩).symm
        · exact ht (Nat.lt_succ_self j)
      · have hz : (fun i : Fin (k + 2) => z i.val) = fun i => s i.val := by
          funext i
          refine Fin.cases (motive := fun j => z j.val = s j.val) ?_ (fun j => hts j) i
          simp [z]
        rw [hz]
        exact hc.symm
  let o : Fin r ↪ Fin (2 * r + 1) :=
    ⟨fun i => ⟨2 * i.val + 1, by have := i.isLt; omega⟩, by
      intro i j e
      have h := congrArg Fin.val e
      change 2 * i.val + 1 = 2 * j.val + 1 at h
      exact Fin.ext (by omega)⟩
  let W := Fin (2 * r + 1) ↪ ℕ
  refine (let V := ULift W; ⟨V, ?_⟩)
  let P (v : V) := univ.map (o.trans v.down)
  let Q (v : V) := univ.map v.down
  let R (v w : V) := ∀ x ∈ P v, x ∈ Q w ∧ x ∉ P w
  let G : SimpleGraph V := .fromRel fun v w => R v w ∧ R w v
  refine ⟨G, ?_, ?_⟩
  · have hno (n : ℕ) : ¬ G.Colorable n := by
      rintro ⟨c⟩
      let base : W := ⟨Fin.val, Fin.val_injective⟩
      let f (a : Fin (2 * r + 1) → ℕ) :=
        c (ULift.up (if h : Function.Injective a then (⟨a, h⟩ : W) else base))
      obtain ⟨s, hs, he⟩ := shift (2 * r) (Fin n) f
      have hi (j : ℕ) : Function.Injective (fun a : Fin (2 * r + 1) => s (a.val + j)) := by
        intro a b h
        have := hs.injective h
        exact Fin.ext (by omega)
      let v (j : ℕ) : V := ⟨⟨fun a => s (a.val + j), hi j⟩⟩
      have hf (j : ℕ) : f (fun a => s (a.val + j)) = c (v j) := by simp [f, hi j, v]
      have hR (i j : ℕ) (hij : i + 1 = j ∨ j + 1 = i) : R (v i) (v j) := by
        intro x hx
        obtain ⟨a, _, rfl⟩ := mem_map.mp hx
        have ha := a.isLt
        constructor
        · exact mem_map.mpr ⟨⟨2 * a.val + 1 + i - j, by omega⟩, mem_univ _,
            congrArg s (by change 2 * a.val + 1 + i - j + j = 2 * a.val + 1 + i; omega)⟩
        · intro h
          obtain ⟨b, _, hb⟩ := mem_map.mp h
          change s (2 * b.val + 1 + j) = s (2 * a.val + 1 + i) at hb
          have := hs.injective hb
          omega
      have e : G.Adj (v 0) (v 1) :=
        ⟨fun h => (hs (Nat.zero_lt_succ 0)).ne
          (congrArg (fun z : V => z.down ⟨0, by omega⟩) h),
          Or.inl ⟨hR 0 1 (Or.inl rfl), hR 1 0 (Or.inr rfl)⟩⟩
      exact c.valid e ((hf 0).symm.trans (he.trans (hf 1)))
    simp [SimpleGraph.chromaticNumber, hno]
  · intro m S hm hS
    have hs : S.Finite := Set.finite_of_ncard_ne_zero (by omega)
    let T := hs.toFinset
    let ok (J : Finset V) := ∀ v ∈ J, ∀ w ∈ J, ¬ G.Adj v w
    let F := T.powerset.filter ok
    obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image F Finset.card ⟨∅, by simp [F, ok]⟩
    have hIT := mem_powerset.mp (mem_filter.mp hI).1
    have hind := (mem_filter.mp hI).2
    refine ⟨(I : Set V), ?_, ?_, ?_⟩
    · intro v hv
      exact hs.mem_toFinset.mp (hIT hv)
    · intro v hv w hw
      simp [hind v hv w hw]
    have pq (v : V) : P v ⊆ Q v := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact mem_map.mpr ⟨o i, mem_univ _, rfl⟩
    have cross {v w : V} (e : G.Adj v w) : R v w := e.2.elim And.left And.right
    have bound (x : ℕ) :
        (T.filter fun v => x ∈ P v).card ≤ (I.filter fun v => x ∈ Q v).card := by
      let A := T.filter fun v => x ∈ P v
      let B := I.filter fun v => x ∈ Q v
      have rem {v : V} (h : v ∈ I \ B) : v ∈ I ∧ x ∉ Q v := by
        obtain ⟨hv, hn⟩ := mem_sdiff.mp h
        exact ⟨hv, fun hx => hn (mem_filter.mpr ⟨hv, hx⟩)⟩
      have good {v : V} (h : v ∈ A) : x ∈ P v := (mem_filter.mp h).2
      have dis : Disjoint (I \ B) A := Finset.disjoint_left.mpr (by
        intro v hv ha
        exact (rem hv).2 (pq v (good ha)))
      have hc : (I \ B) ∪ A ∈ F := by
        refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩
        · intro v hv
          exact (mem_union.mp hv).elim (fun h => hIT (rem h).1) (fun h => (mem_filter.mp h).1)
        · intro v hv w hw e
          rcases mem_union.mp hv with h | h <;> rcases mem_union.mp hw with h' | h'
          · exact hind v (rem h).1 w (rem h').1 e
          · exact (rem h).2 (cross e.symm x (good h')).1
          · exact (rem h').2 (cross e x (good h)).1
          · exact (cross e x (good h)).2 (good h')
      have hz := hmax _ hc
      have hb : B ⊆ I := filter_subset _ _
      rw [card_union_of_disjoint dis, card_sdiff_of_subset hb] at hz
      have := card_le_card hb
      change A.card ≤ B.card
      omega
    let D := T.biUnion Q
    have hQ (v : V) (hv : v ∈ T) : Q v ⊆ D := by
      intro x hx
      exact mem_biUnion.mpr ⟨v, hv, hx⟩
    have count (K : Finset V) (L : V → Finset ℕ) (hL : ∀ v ∈ K, L v ⊆ D) :
        (∑ x ∈ D, (K.filter fun v => x ∈ L v).card) = ∑ v ∈ K, (L v).card := by
      calc
        _ = ∑ x ∈ D, ∑ v ∈ K, if x ∈ L v then 1 else 0 := by simp [← Finset.sum_filter]
        _ = ∑ v ∈ K, ∑ x ∈ D, if x ∈ L v then 1 else 0 := Finset.sum_comm
        _ = _ := by
          refine sum_congr rfl fun v hv => ?_
          have he : D ∩ L v = L v := by
            ext x
            simp only [Finset.mem_inter]
            exact ⟨And.right, fun hx => ⟨hL v hv hx, hx⟩⟩
          simpa [← Finset.sum_filter] using congrArg Finset.card he
    have hc := sum_le_sum (fun x (_ : x ∈ D) => bound x)
    rw [count T P (fun v hv => (pq v).trans (hQ v hv)),
      count I Q (fun v hv => hQ v (hIT hv))] at hc
    have hT : T.card = m := by
      change hs.toFinset.card = m
      rw [← Set.ncard_coe_finset, hs.coe_toFinset, hS]
    have hn : m * r ≤ I.card * (2 * r + 1) := by
      simpa [P, Q, hT, nsmul_eq_mul] using hc
    rw [Set.ncard_coe_finset]
    apply tsub_le_iff_right.mpr
    have hn' : (m : ℝ) * r ≤ (I.card : ℝ) * (2 * (r : ℝ) + 1) := by exact_mod_cast hn
    have hd : 0 < 2 * (r : ℝ) + 1 := by positivity
    have hrε : 1 < (r : ℝ) * (ε : ℝ) := (div_lt_iff₀ hε').mp hr
    have coeff : (1 / 2 : ℝ) ≤ (r : ℝ) / (2 * (r : ℝ) + 1) + (ε : ℝ) := by
      apply sub_le_iff_le_add.mp
      apply (le_div_iff₀ hd).mpr
      nlinarith only [hrε, hε']
    have hfrac : (r : ℝ) / (2 * (r : ℝ) + 1) * m ≤ (I.card : ℝ) := by
      rw [div_mul_eq_mul_div, mul_comm (r : ℝ) (m : ℝ)]
      exact (div_le_iff₀ hd).mpr hn'
    have hreal : (m : ℝ) / 2 ≤ (I.card : ℝ) + (ε : ℝ) * m := by
      calc
        (m : ℝ) / 2 = (1 / 2 : ℝ) * m := by ring
        _ ≤ ((r : ℝ) / (2 * (r : ℝ) + 1) + (ε : ℝ)) * m :=
          mul_le_mul_of_nonneg_right coeff (by positivity)
        _ = (r : ℝ) / (2 * (r : ℝ) + 1) * m + (ε : ℝ) * m := add_mul _ _ _
        _ ≤ (I.card : ℝ) + (ε : ℝ) * m := add_le_add hfrac (le_refl _)
    have hnn : (m : ℝ≥0) / 2 ≤ (I.card : ℝ≥0) + ε * m :=
      NNReal.coe_le_coe.mp (by simpa using hreal)
    have hfloor : ((m / 2 : ℕ) : ℝ≥0) ≤ (m : ℝ≥0) / 2 := by
      apply (le_div_iff₀ (by norm_num : (0 : ℝ≥0) < 2)).mpr
      exact_mod_cast Nat.div_mul_le_self m 2
    calc
      _ ≤ (m : ℝ≥0) / 2 := by simp only [hfloor, le_refl]
      _ ≤ _ := by simpa only [add_comm] using hnn

/--
In [ErHa67b] Erdős and Hajnal prove this for $f(m)\geq cm$ for all $c>1/4$.
-/
theorem erdos_750.variants.c_gt_quarter :
    ∀ (c : ℝ≥0), c > 1 / 4 →
      ∃ (V : Type*) (G : SimpleGraph V), G.chromaticNumber = ⊤ ∧
        ∀ (m : ℕ) (S : Set V), 0 < m → S.ncard = m →
          ∃ I ⊆ S, G.IsIndepSet I ∧ m / 2 - c * m ≤ I.ncard := by
  classical
  intro c hc
  refine
    let V := ULift {p : ℕ × ℕ // p.1 ≠ p.2}
    let a (p : V) := p.down.1.1
    let b (p : V) := p.down.1.2
    let G : SimpleGraph V := .fromRel (fun p q => b p = a q)
    ⟨V, G, ?_, ?_⟩
  · have hn (n : ℕ) : ¬ G.Colorable n := by
      rintro ⟨f⟩
      let A (i : ℕ) : Set (Fin n) := {k | ∃ p, f p = k ∧ a p = i}
      obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite A
      let p : V := ⟨⟨(i, j), hij⟩⟩
      have hp : f p ∈ A i := ⟨p, rfl, rfl⟩
      rw [he] at hp
      obtain ⟨q, hq, ha⟩ := hp
      exact f.valid (show G.Adj p q from
        ⟨fun h => hij ((congrArg a h).trans ha), Or.inl ha.symm⟩) hq.symm
    simp [SimpleGraph.chromaticNumber, hn]
  · intro m S hm hS
    lift S to Finset V using (by
      by_contra h
      have hz := Set.Infinite.ncard h
      omega)
    obtain rfl : m = S.card := by simpa using hS.symm
    let w (D : Finset ℕ) (f : ℕ → Bool) (i : ℕ) (x : Bool) : ℕ :=
      if i ∈ D then (if f i = x then 2 else 0) else 1
    let score (D : Finset ℕ) (f : ℕ → Bool) :=
      ∑ p ∈ S, w D f (a p) true * w D f (b p) false
    have round (D : Finset ℕ) : ∃ f, S.card ≤ score D f := by
      induction D using Finset.induction_on with
      | empty => exact ⟨fun _ => false, by simp [score, w]⟩
      | @insert i D hi ih =>
        obtain ⟨f, hf⟩ := ih
        let g (x : Bool) (j : ℕ) := if j = i then x else f j
        have havg : score (insert i D) (g true) + score (insert i D) (g false) =
            score D f + score D f := by
          simp only [score, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro p _
          by_cases ha : a p = i <;> by_cases hb : b p = i
          · exact (p.down.property (ha.trans hb.symm)).elim
          all_goals simp [w, g, ha, hb, hi, two_mul, mul_two]
          all_goals by_cases hD : b p ∈ D <;> cases hval : f (b p) <;> simp [hD, hval]
        by_cases h : S.card ≤ score (insert i D) (g true)
        · exact ⟨g true, h⟩
        · exact ⟨g false, by omega⟩
    let D := S.image a ∪ S.image b
    obtain ⟨f, hf⟩ := round D
    let I := S.filter fun p => f (a p) = true ∧ f (b p) = false
    have h4 : S.card ≤ 4 * I.card := calc
      S.card ≤ score D f := hf
      _ = ∑ _p ∈ I, (4 : ℕ) := by
        dsimp only [score, I]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro p hp
        have ha : a p ∈ D := Finset.mem_union_left _ (Finset.mem_image_of_mem a hp)
        have hb : b p ∈ D := Finset.mem_union_right _ (Finset.mem_image_of_mem b hp)
        cases hx : f (a p) <;> cases hy : f (b p) <;> simp [w, ha, hb, hx, hy]
      _ = 4 * I.card := by simp [nsmul_eq_mul, Nat.mul_comm]
    refine ⟨(I : Set V), ?_, ?_, ?_⟩
    · intro p hp
      exact (Finset.mem_filter.mp (show p ∈ I from hp)).1
    · intro p hp q hq
      obtain ⟨px, py⟩ := (Finset.mem_filter.mp (show p ∈ I from hp)).2
      obtain ⟨qx, qy⟩ := (Finset.mem_filter.mp (show q ∈ I from hq)).2
      suffices h : ¬ G.Adj p q by simp [h, SimpleGraph.compl_adj]
      rintro ⟨_, h | h⟩
      · simpa [h, qx] using py
      · simpa [h, px] using qy
    · rw [Set.ncard_coe_finset, tsub_le_iff_right]
      have hR : (S.card : ℝ) ≤ 4 * (I.card : ℝ) := by exact_mod_cast h4
      have hd : ((S.card / 2 : ℕ) : ℝ) * 2 ≤ S.card := by
        exact_mod_cast Nat.div_mul_le_self S.card 2
      have hc' := NNReal.coe_le_coe.mpr hc.le
      apply NNReal.coe_le_coe.mp
      push_cast at hc' ⊢
      nlinarith only [hR, hd, mul_le_mul_of_nonneg_right hc'
        (show 0 ≤ (S.card : ℝ) by positivity)]

end Erdos750
