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
# Erdős Problem 816

*References:*
- [erdosproblems.com/816](https://www.erdosproblems.com/816)
- [Er91] Erdős, P., *Problems and results in combinatorial analysis and combinatorial number
  theory*. Graph theory, combinatorics, and applications, Vol. 1 (Kalamazoo, MI, 1988) (1991),
  397-406.
- [ChMa25] K. Chen and J. Ma, *A problem of Erdős and Hajnal on paths with equal-degree
  endpoints*. arXiv:2503.19569 (2025).
-/

@[expose] public section

open SimpleGraph

namespace Erdos816

open scoped Classical in
/--
`G` contains two vertices of the same degree which are joined by a path of length `3`.
-/
def HasEqualDegreePathThree {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ u v : V, u ≠ v ∧ G.degree u = G.degree v ∧ ∃ p : G.Walk u v, p.IsPath ∧ p.length = 3

open scoped Classical in
/--
Chen and Ma [ChMa25] proved that, provided $n\geq 600$, all graphs with $2n+1$ vertices and at
least $n^2+n$ edges contain two vertices of the same degree joined by a path of length $3$, except
$K_{n,n+1}$.
-/
theorem erdos_816.variants.chen_ma : ∀ n : ℕ, 600 ≤ n →
    ∀ G : SimpleGraph (Fin (2 * n + 1)), n ^ 2 + n ≤ G.edgeFinset.card →
      ¬ Nonempty (G ≃g completeBipartiteGraph (Fin n) (Fin (n + 1))) →
        HasEqualDegreePathThree G := by
  classical
  intro n hn G hm niso
  by_contra hno
  let V := Fin (2 * n + 1)
  let d (x : V) := G.degree x
  have bad {i j l t : V} (hij : G.Adj i j) (hjl : G.Adj j l) (hlt : G.Adj l t)
      (hil : i ≠ l) (hit : i ≠ t) (hjt : j ≠ t) (he : d i = d t) : False := by
    apply hno
    refine ⟨i, t, hit, he, .cons hij (.cons hjl (.cons hlt .nil)), ?_, rfl⟩
    simp [Walk.isPath_def, Walk.support, hij.ne, hjl.ne, hlt.ne, hil, hit, hjt,
      hij.ne.symm, hjl.ne.symm, hlt.ne.symm, hil.symm, hit.symm, hjt.symm]
  have memN (x z : V) : z ∈ G.neighborFinset x ↔ G.Adj x z := by simp
  have cardN (x : V) : (G.neighborFinset x).card = d x := by rw [card_neighborFinset_eq_degree]
  obtain ⟨v, _, hv⟩ := Finset.exists_max_image (Finset.univ : Finset V) d Finset.univ_nonempty
  let a := d v
  let A := G.neighborFinset v
  let B := Aᶜ
  let b := B.card
  have mx (x : V) : d x ≤ a := hv x (Finset.mem_univ _)
  have ca : A.card = a := cardN v
  have memA {x : V} : x ∈ A ↔ G.Adj v x := memN v x
  have memB {x : V} : x ∈ B ↔ x ∉ A := by simp [B]
  have vb : v ∈ B := memB.mpr (by simp [A])
  have part (g : V → ℕ) : (∑ x ∈ A, g x) + (∑ x ∈ B, g x) = ∑ x, g x := by
    have dis : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro x hxA hxB
      exact (memB.mp hxB) hxA
    have un : A ∪ B = Finset.univ := by
      apply Finset.ext
      intro x
      constructor
      · intro _
        exact Finset.mem_univ x
      · intro _
        by_cases hx : x ∈ A
        · exact Finset.mem_union.mpr (.inl hx)
        · exact Finset.mem_union.mpr (.inr (memB.mpr hx))
    rw [← Finset.sum_union dis, un]
  have sz : a + b = 2 * n + 1 := by simpa [b, ca, V, smul_eq_mul] using part (fun _ => 1)
  have total : (∑ x ∈ A, d x) + (∑ x ∈ B, d x) = 2 * G.edgeFinset.card :=
    (part d).trans (sum_degrees_eq_twice_card_edges G)
  have ha : n + 1 ≤ a := by
    by_contra! h
    have h' : 2 * G.edgeFinset.card ≤ (2 * n + 1) * n := calc
      _ = ∑ x : V, d x := (sum_degrees_eq_twice_card_edges G).symm
      _ ≤ ∑ _x : V, n := Finset.sum_le_sum fun x _ => (mx x).trans (by omega)
      _ = _ := by simp [V, smul_eq_mul]
    nlinarith only [hn, hm, h']
  let k := a - (n + 1)
  let s := 2 * k + 1
  have hk : a = n + 1 + k := by dsimp only [k]; omega
  have hb : b + k = n := by omega
  have hs : s = 2 * k + 1 := rfl
  have hab : a = b + s := by omega
  have prodEq : a * b + k * (k + 1) = n ^ 2 + n := by rw [← hb, hab, hs]; ring
  have findN {x : V} (T : Finset V) (hT : b + T.card < d x) :
      ∃ z ∈ A, G.Adj x z ∧ z ∉ T := by
    by_contra h
    have sub : G.neighborFinset x ⊆ B ∪ T := by
      intro z hz
      by_cases zT : z ∈ T
      · exact Finset.mem_union.mpr (.inr zT)
      · exact Finset.mem_union.mpr (.inl (memB.mpr fun zA => h ⟨z, zA, (memN _ _).mp hz, zT⟩))
    have hc := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    rw [cardN] at hc
    exact (not_le_of_gt hT) hc
  have collision {x y z : V} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
      (hne : x ≠ y) (he : d x = d y) (h : G.Adj x z) : z = y := by
    by_contra hzy
    exact bad h (memA.mp hz).symm (memA.mp hy) (memA.mp hx).ne.symm hne hzy he
  let H := A.filter fun x => b + 1 < d x
  let L := A.filter fun x => d x = b + 1
  let f (x : V) := d x - b
  let S := H.image f
  let R := Finset.range (s + 1)
  let M := R \ S
  have inj {x y : V} (hx : x ∈ H) (hy : y ∈ H) (he : f x = f y) : x = y := by
    obtain ⟨xA, xd⟩ := Finset.mem_filter.mp hx
    obtain ⟨yA, yd⟩ := Finset.mem_filter.mp hy
    obtain ⟨z, zA, xz, zy⟩ := findN (x := x) {y} (by simpa using xd)
    by_contra hxy
    have eqd : d x = d y := by dsimp only [f] at he; omega
    exact zy (Finset.mem_singleton.mpr (collision xA yA zA hxy eqd xz))
  have sumS : (∑ t ∈ S, t) = ∑ x ∈ H, f x := by
    change (∑ t ∈ H.image f, t) = _
    rw [Finset.sum_image (by intro x hx y hy he; exact inj hx hy he)]
  have two : L.card ≤ 2 := by
    by_cases he : L = ∅
    · simp [he]
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
    obtain ⟨xA, xd⟩ := Finset.mem_filter.mp hx
    obtain ⟨z, zA, xz, -⟩ := findN (x := x) ∅ (by simp [xd])
    have sub : L ⊆ {x, z} := by
      intro y hy
      obtain ⟨yA, yd⟩ := Finset.mem_filter.mp hy
      by_cases hxy : x = y
      · simp [hxy]
      · simp [collision xA yA zA hxy (xd.trans yd.symm) xz]
    simpa [xz.ne] using Finset.card_le_card sub
  have su : S ⊆ R := by
    intro t ht
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht
    apply Finset.mem_range.mpr
    change d x - b < s + 1
    have := mx x
    omega
  have one : 1 ∈ M := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    intro ht
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp ht
    have xd := (Finset.mem_filter.mp hx).2
    change d x - b = 1 at he
    omega
  have rest (g : ℕ → ℕ) : (∑ t ∈ M, g t) + (∑ t ∈ S, g t) = ∑ t ∈ R, g t := by
    have dis : Disjoint M S := Finset.disjoint_left.mpr (by
      intro t ht ht'; exact (Finset.mem_sdiff.mp ht).2 ht')
    have un : M ∪ S = R := by
      ext t
      by_cases ht : t ∈ S
      · simp [M, ht, su ht]
      · simp [M, ht]
    rw [← Finset.sum_union dis, un]
  have deficit (U : Finset V) (m : ℕ) (h : ∀ x ∈ U, d x ≤ m) :
      (∑ x ∈ U, d x) + (∑ x ∈ U, (m - d x)) = U.card * m := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _x ∈ U, m := Finset.sum_congr rfl fun x hx => by have := h x hx; omega
      _ = _ := by simp [smul_eq_mul]
  let D := ∑ x ∈ B, (a - d x)
  let P := ∑ t ∈ M, t
  have hd : (∑ x ∈ B, d x) + D = b * a := deficit B a fun x _ => mx x
  have hsa : (∑ x ∈ A, d x) ≤ a * b + (∑ t ∈ S, t) + 2 := by
    have point (x : V) : d x ≤ b + (if b + 1 < d x then f x else 0) +
        (if d x = b + 1 then 1 else 0) := by
      dsimp only [f]
      split <;> split <;> omega
    have h := Finset.sum_le_sum (s := A) fun x _ => point x
    have hH : (∑ x ∈ H, f x) = ∑ x ∈ A, if b + 1 < d x then f x else 0 := by
      calc
        _ = ∑ x ∈ H, if b + 1 < d x then f x else 0 := by
          apply Finset.sum_congr rfl
          intro x hx
          have hgt : b + 1 < d x := (Finset.mem_filter.mp hx).2
          rw [if_pos hgt]
        _ = _ := by
          refine Finset.sum_subset (show H ⊆ A from Finset.filter_subset _ _) ?_
          intro x hxA hxH
          apply if_neg
          intro hgt
          exact hxH (Finset.mem_filter.mpr ⟨hxA, hgt⟩)
    have hL : (∑ _x ∈ L, (1 : ℕ)) = ∑ x ∈ A, if d x = b + 1 then 1 else 0 := by
      calc
        _ = ∑ x ∈ L, if d x = b + 1 then (1 : ℕ) else 0 := by
          apply Finset.sum_congr rfl
          intro x hx
          have heq : d x = b + 1 := (Finset.mem_filter.mp hx).2
          rw [if_pos heq]
        _ = _ := by
          refine Finset.sum_subset (show L ⊆ A from Finset.filter_subset _ _) ?_
          intro x hxA hxL
          apply if_neg
          intro heq
          exact hxL (Finset.mem_filter.mpr ⟨hxA, heq⟩)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hH, ← hL, ← sumS] at h
    simp only [Finset.sum_const, ca, smul_eq_mul, Nat.mul_one] at h
    omega
  have tri (r : ℕ) : 2 * (∑ t ∈ Finset.range (r + 1), t) = r * (r + 1) := by
    induction r with
    | zero => simp
    | succ r ih =>
      change 2 * (∑ t ∈ Finset.range ((r + 1) + 1), t) = (r + 1) * ((r + 1) + 1)
      rw [Finset.sum_range_succ, Nat.mul_add, ih] <;> ring
  have remsum : P + (∑ t ∈ S, t) = ∑ t ∈ R, t := rest (fun t => t)
  have tri' : 2 * (∑ t ∈ R, t) = (2 * k + 1) * (2 * k + 2) := tri s
  have budget : D + P ≤ k + 3 := by nlinarith only [remsum, tri', hm, hd, hsa, total, prodEq]
  have costB {x : V} (hx : x ∈ B) : a - d x ≤ D :=
    Finset.single_le_sum (fun z _ => Nat.zero_le (a - d z)) hx
  have costM {t : ℕ} (ht : t ∈ M) : t ≤ P := Finset.single_le_sum (fun i _ => Nat.zero_le i) ht
  have bd : D ≤ k + 2 := by have := costM one; omega
  obtain ⟨y, yB, hyv, dy⟩ : ∃ y ∈ B, y ≠ v ∧ d y = a := by
    by_contra noY
    have cut : (B.erase v).card ≤ D := calc
      _ = ∑ _x ∈ B.erase v, (1 : ℕ) := by simp
      _ ≤ ∑ x ∈ B.erase v, (a - d x) := Finset.sum_le_sum fun x hx => by
        obtain ⟨xv, xB⟩ := Finset.mem_erase.mp hx
        have nd : d x ≠ a := fun h => noY ⟨x, xB, xv, h⟩
        have := mx x
        omega
      _ ≤ D := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => Nat.zero_le _)
    have small : b ≤ k + 3 := by
      have h := Finset.card_erase_of_mem vb
      change (B.erase v).card = b - 1 at h
      omega
    have big : 10 ≤ k := by omega
    have sm : s ∈ S := by
      by_contra h
      have sr : s ∈ R := Finset.mem_range.mpr (Nat.lt_succ_self _)
      have := costM (Finset.mem_sdiff.mpr ⟨sr, h⟩)
      omega
    obtain ⟨w, hw, ef⟩ := Finset.mem_image.mp sm
    obtain ⟨wA, wd⟩ := Finset.mem_filter.mp hw
    have dw : d w = a := by change d w - b = s at ef; omega
    have sub : H ⊆ (G.neighborFinset w)ᶜ := by
      intro x hx
      obtain ⟨xA, xd⟩ := Finset.mem_filter.mp hx
      apply Finset.mem_compl.mpr
      intro wx
      obtain ⟨z, zA, xz, zw⟩ := findN (x := x) {w} (by simpa using xd)
      exact bad (memA.mp zA) xz.symm ((memN _ _).mp wx).symm (memA.mp xA).ne
        (memA.mp wA).ne (by simpa using zw) dw.symm
    have sizeH : H.card ≤ 2 * n + 1 - a := by
      simpa only [Finset.card_compl, Finset.card_univ, V, Fintype.card_fin, cardN, dw] using
        Finset.card_le_card sub
    have sizeS : S.card ≤ H.card := Finset.card_image_le
    have sizeMS : M.card + S.card = s + 1 := by simpa [R, smul_eq_mul] using rest (fun _ => 1)
    let T := M \ Finset.range 2
    have left : M.card ≤ T.card + 2 := by
      have sub' : M ⊆ T ∪ Finset.range 2 := by
        intro t ht
        by_cases h : t ∈ Finset.range 2
        · exact Finset.mem_union.mpr (.inr h)
        · exact Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨ht, h⟩))
      simpa using (Finset.card_le_card sub').trans (Finset.card_union_le _ _)
    have valT : T.card * 2 ≤ P := calc
      _ = ∑ _t ∈ T, 2 := by simp [smul_eq_mul]
      _ ≤ ∑ t ∈ T, t := by
        apply Finset.sum_le_sum
        intro t ht
        have hout : t ∉ Finset.range 2 :=
          (Finset.mem_sdiff.mp (show t ∈ M \ Finset.range 2 from ht)).2
        exact le_of_not_gt (fun hlt => hout (Finset.mem_range.mpr hlt))
      _ ≤ P := Finset.sum_le_sum_of_subset_of_nonneg
        (show T ⊆ M by intro t ht; exact (Finset.mem_sdiff.mp ht).1) (fun _ _ _ => Nat.zero_le _)
    omega
  have vny : v ∉ G.neighborFinset y := fun h => memB.mp yB (memA.mpr ((memN _ _).mp h).symm)
  have ntv {z : V} (hz : z ∈ G.neighborFinset y) : v ≠ z := fun h => vny (h.symm ▸ hz)
  have toB (z : V) (hz : z ∈ G.neighborFinset y) : G.neighborFinset z ⊆ B := by
    intro x hx
    apply memB.mpr
    intro xA
    exact bad (memA.mp xA) ((memN _ _).mp hx).symm ((memN _ _).mp hz).symm
      (ntv hz) hyv.symm (fun e => memB.mp yB (e ▸ xA)) dy.symm
  have ny : G.neighborFinset y = A := by
    apply Finset.eq_of_subset_of_card_le ?_ (by simp [ca, cardN, dy])
    intro z hz
    by_contra hza
    have zB := memB.mpr hza
    have vn : v ∉ G.neighborFinset z := fun h => hza (memA.mpr ((memN _ _).mp h).symm)
    have vi : v ∉ insert z (G.neighborFinset z) := by simp [ntv hz, vn]
    have zz : z ∉ G.neighborFinset z := by simp
    have sub : insert v (insert z (G.neighborFinset z)) ⊆ B :=
      Finset.insert_subset_iff.mpr ⟨vb, Finset.insert_subset_iff.mpr ⟨zB, toB z hz⟩⟩
    have hc : d z + 1 + 1 ≤ b := by simpa [vi, zz, cardN, b] using Finset.card_le_card sub
    have := costB zB
    omega
  have subA (x : V) (hx : x ∈ A) : G.neighborFinset x ⊆ B := toB x (by simpa only [ny] using hx)
  let C := ∑ x ∈ A, (b - d x)
  have hc : (∑ x ∈ A, d x) + C = a * b := by
    simpa only [ca] using deficit A b (fun x hx => by
      simpa only [cardN] using Finset.card_le_card (subA x hx))
  have full : C + D + 2 * (k * (k + 1)) ≤ 0 := by nlinarith only [hc, hd, total, hm, prodEq]
  have cz : C = 0 := by omega
  have k0 : k = 0 := by
    have h : k * (k + 1) = 0 := by omega
    simpa using h
  have na (x : V) (hx : x ∈ A) : G.neighborFinset x = B := by
    apply Finset.eq_of_subset_of_card_le (subA x hx)
    rw [cardN]
    change b ≤ d x
    have h : b - d x ≤ C := Finset.single_le_sum (fun z _ => Nat.zero_le (b - d z)) hx
    omega
  have nb (x : V) (hx : x ∈ B) : G.neighborFinset x = A := by
    symm
    apply Finset.eq_of_subset_of_card_le ?_ (by simpa only [cardN, ca] using mx x)
    intro z hz
    exact (memN x z).mpr (((memN z x).mp (by simpa only [na z hz] using hx)).symm)
  have rel (x z : V) : G.Adj x z ↔ (x ∈ A ∧ z ∉ A) ∨ (x ∉ A ∧ z ∈ A) := by
    rw [← memN x z]
    by_cases h : x ∈ A
    · simp [h, na x h, B]
    · simp [h, nb x (memB.mpr h)]
  have ac : A.card = n + 1 := by omega
  have bc : B.card = n := by change b = n; omega
  let eA : Fin (n + 1) ≃ ↥A := Fintype.equivOfCardEq (by simp [ac])
  let eB : Fin n ≃ ↥B := Fintype.equivOfCardEq (by simp [bc])
  let eC : ↥B ≃ {x : V // x ∉ A} := Equiv.subtypeEquivRight fun x => memB (x := x)
  let e : (Fin n ⊕ Fin (n + 1)) ≃ V :=
    (Equiv.sumComm _ _).trans ((eA.sumCongr (eB.trans eC)).trans (Equiv.sumCompl (fun x => x ∈ A)))
  have el (i : Fin n) : e (.inl i) ∉ A := ((eB.trans eC) i).property
  have er (j : Fin (n + 1)) : e (.inr j) ∈ A := (eA j).property
  apply niso
  refine ⟨(show completeBipartiteGraph (Fin n) (Fin (n + 1)) ≃g G from
    { toEquiv := e, map_rel_iff' := ?_ }).symm⟩
  intro i j
  change G.Adj (e i) (e j) ↔ _
  cases i <;> cases j <;> simp [rel, el, er, completeBipartiteGraph_adj]

open scoped Classical in
/-- In $K_{n,n+1}$ every vertex of the part of size $n$ has degree $n + 1$. -/
theorem erdos_816.degree_inl (n : ℕ) (a : Fin n) :
    (completeBipartiteGraph (Fin n) (Fin (n + 1))).degree (Sum.inl a) = n + 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  have : (Finset.univ.filter ((completeBipartiteGraph (Fin n) (Fin (n + 1))).Adj (Sum.inl a)))
      = Finset.univ.map Function.Embedding.inr := by
    ext x
    cases x <;> simp
  rw [this, Finset.card_map]
  simp

open scoped Classical in
/-- In $K_{n,n+1}$ every vertex of the part of size $n + 1$ has degree $n$. -/
theorem erdos_816.degree_inr (n : ℕ) (b : Fin (n + 1)) :
    (completeBipartiteGraph (Fin n) (Fin (n + 1))).degree (Sum.inr b) = n := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  have : (Finset.univ.filter ((completeBipartiteGraph (Fin n) (Fin (n + 1))).Adj (Sum.inr b)))
      = Finset.univ.map Function.Embedding.inl := by
    ext x
    cases x <;> simp
  rw [this, Finset.card_map]
  simp

open scoped Classical in
/-- The example of $K_{n,n+1}$ shows that this fails if we only have $n^2+n$ edges. -/
theorem erdos_816.variants.complete_bipartite : ∀ n : ℕ,
    (completeBipartiteGraph (Fin n) (Fin (n + 1))).edgeFinset.card = n ^ 2 + n ∧
      ¬ HasEqualDegreePathThree (completeBipartiteGraph (Fin n) (Fin (n + 1))) := by
  classical
  intro n
  refine ⟨?_, ?_⟩
  · have h := sum_degrees_eq_twice_card_edges (completeBipartiteGraph (Fin n) (Fin (n + 1)))
    rw [Fintype.sum_sum_type] at h
    simp only [erdos_816.degree_inl, erdos_816.degree_inr, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at h
    nlinarith
  · rintro ⟨u, v, -, hdeg, p, -, hlen⟩
    cases p with
    | nil => simp at hlen
    | cons h1 p =>
      cases p with
      | nil => simp at hlen
      | cons h2 p =>
        cases p with
        | nil => simp at hlen
        | cons h3 p =>
          cases p with
          | nil =>
            rename_i a b
            rcases u with x | x <;> rcases a with y | y <;> rcases b with z | z <;>
              rcases v with w | w <;>
              simp [completeBipartiteGraph_adj, erdos_816.degree_inl,
                erdos_816.degree_inr] at h1 h2 h3 hdeg
          | cons _ _ => simp at hlen

end Erdos816
