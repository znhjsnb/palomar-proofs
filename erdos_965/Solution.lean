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
# Erdős Problem 965

For every 2-coloring of ℝ, is there an uncountable set $A ⊆ ℝ$ such that
all sums $a + b$ for $a, b ∈ A, a ≠ b$ have the same colour?

*References:*
- [erdosproblems.com/965](https://www.erdosproblems.com/965)
- [Er75b] Erdős, Paul, Problems and results in combinatorial number theory. Journées Arithmétiques de Bordeaux (Conf., Univ. Bordeaux, Bordeaux, 1974) (1975), 295-310.
- [HLS17] Hindman, Neil and Leader, Imre and Strauss, Dona, Pairwise sums in colourings of the reals. Abh. Math. Semin. Univ. Hambg. (2017), 275--287.
- [Ko16] Komjáth, Péter, A certain 2-coloring of the reals. Real Anal. Exchange (2016), 227--231.
- [SWCol] Sokoup Dániel and Weiss, William, Sums and Anti-Ramsey Colourings of ℝ. https://danieltsoukup.github.io/academic/finset_colouring.pdf
-/

@[expose] public section

namespace Erdos965

/--
For every 2-coloring of ℝ, is there some $k ≥ 2$ and an uncountable set $A ⊆ ℝ$ such that all
sums $a_1 + \cdots + a_k$ of $k$ distinct elements of $A$ have the same colour?

In fact, in both [Ko16] and [SWCol] a single 2-coloring of ℝ is constructed such that for every
$k ≥ 2$ and every uncountable $A ⊆ ℝ$ the sums of $k$ distinct elements of $A$ are not
monochromatic.
-/
theorem erdos_965.variants.generalization :
    ¬ ∀ f : ℝ → Fin 2, ∃ k ≥ 2, ∃ A : Set ℝ, ¬ A.Countable ∧ ∀ s t : Finset ℝ,
      ↑s ⊆ A → ↑t ⊆ A → s.card = k → t.card = k → f (s.sum id) = f (t.sum id) := by
  classical
  let I := Module.Free.ChooseBasisIndex ℚ ℝ
  let b := Module.Free.chooseBasis ℚ ℝ
  let S (x : ℝ) : Finset I := (b.repr x).support
  let rank : I → Ordinal := Ordinal.typein (@WellOrderingRel I)
  have hrank : Function.Injective rank := Ordinal.typein_injective _
  let tag (n : ℕ) (i : I) := (Finset.range n).filter fun k =>
    (((Encodable.decode k : Option ℚ).getD 0 : ℚ) : ℝ) < b i
  have trunc (m n : ℕ) (hm : m ≤ n) (i : I) :
      tag n i ∩ Finset.range m = tag m i := by
    ext k
    simp only [tag, Finset.mem_inter, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨lt_of_lt_of_le h.1 hm, h.2⟩, h.1⟩⟩
  have down {m n : ℕ} (hm : m ≤ n) {i j : I} (h : tag n i = tag n j) :
      tag m i = tag m j := by
    rw [← trunc m n hm i, ← trunc m n hm j, h]
  have faithful {i j : I} (h : ∀ n, tag n i = tag n j) : i = j := by
    have hcut (q : ℚ) : (q : ℝ) < b i ↔ (q : ℝ) < b j := by
      simpa [tag, Encodable.encodek] using
        (Finset.ext_iff.mp (h (Encodable.encode q + 1)) (Encodable.encode q))
    apply b.injective
    apply le_antisymm
    · by_contra! hji
      obtain ⟨q, hjq, hqi⟩ := exists_rat_btwn hji
      exact (not_lt_of_ge hjq.le) ((hcut q).mp hqi)
    · by_contra! hij
      obtain ⟨q, hiq, hqj⟩ := exists_rat_btwn hij
      exact (not_lt_of_ge hiq.le) ((hcut q).mpr hqj)
  have separate (i j : I) : ∃ n, tag n i = tag n j → i = j := by
    by_contra! h
    exact (h 0).2 (faithful fun n => (h n).1)
  choose N hN using separate
  have sep (s : Finset I) : ∃ n, Set.InjOn (tag n) (s : Set I) := by
    refine ⟨s.sup (fun i => s.sup (N i)), ?_⟩
    intro i hi j hj he
    have h₁ : N i j ≤ s.sup (N i) := Finset.le_sup hj
    have h₂ := Finset.le_sup (f := fun u => s.sup (N u)) (show i ∈ s from hi)
    exact hN i j (down (h₁.trans h₂) he)
  let depth (s : Finset I) := Nat.find (sep s)
  have inj (s : Finset I) : Set.InjOn (tag (depth s)) (s : Set I) :=
    Nat.find_spec (sep s)
  let valid (n : ℕ) (D : Finset (Finset ℕ)) (p : Finset ℕ × Finset ℕ) :=
    p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 ≠ p.2 ∧
      p.1 ∩ Finset.range (n - 1) = p.2 ∩ Finset.range (n - 1)
  let pick (n : ℕ) (D : Finset (Finset ℕ)) := Classical.epsilon (valid n D)
  have picked (s : Finset I) (hn : 0 < depth s) :
      valid (depth s) (s.image (tag (depth s))) (pick (depth s) (s.image (tag (depth s)))) := by
    apply Classical.epsilon_spec
    have h : ¬ Set.InjOn (tag (depth s - 1)) (s : Set I) :=
      Nat.find_min (sep s) (show depth s - 1 < depth s by omega)
    unfold Set.InjOn at h
    push_neg at h
    obtain ⟨i, hi, j, hj, he, hne⟩ := h
    refine ⟨(tag (depth s) i, tag (depth s) j), Finset.mem_image_of_mem _ hi,
      Finset.mem_image_of_mem _ hj, fun e => hne (inj s hi hj e), ?_⟩
    exact (trunc _ _ (Nat.sub_le (depth s) 1) i).trans
      (he.trans (trunc _ _ (Nat.sub_le (depth s) 1) j).symm)
  let col (s : Finset I) : Fin 2 :=
    let n := depth s
    let p := pick n (s.image (tag n))
    if ∃ i ∈ s, ∃ j ∈ s, tag n i = p.1 ∧ tag n j = p.2 ∧ rank i < rank j then 1 else 0
  have readCol (s : Finset I) (n : ℕ) (p : Finset ℕ × Finset ℕ)
      (hd : depth s = n) (hp : pick n (s.image (tag n)) = p)
      {i j : I} (hi : i ∈ s) (hj : j ∈ s) (hip : tag n i = p.1) (hjp : tag n j = p.2) :
      col s = (if rank i < rank j then 1 else 0) := by
    have H : Set.InjOn (tag n) (s : Set I) := by simpa only [hd] using inj s
    have e : (∃ a ∈ s, ∃ c ∈ s, tag n a = p.1 ∧ tag n c = p.2 ∧ rank a < rank c) ↔
        rank i < rank j := by
      constructor
      · rintro ⟨a, ha, c, hc, hap, hcp, hac⟩
        simpa only [H ha hi (hap.trans hip.symm), H hc hj (hcp.trans hjp.symm)] using hac
      · exact fun h => ⟨i, hi, j, hj, hip, hjp, h⟩
    simp only [col, hd, hp, e]
  intro H
  obtain ⟨k, hk, A, hA, hmono⟩ := H (fun x => col (S x))
  have finiteSubset (n : ℕ) : ∃ d : Finset ℝ, (d : Set ℝ) ⊆ A ∧ d.card = n := by
    induction n with
    | zero => exact ⟨∅, by simp, rfl⟩
    | succ n ih =>
      obtain ⟨d, hd, hdn⟩ := ih
      obtain ⟨a, ha, had⟩ := Set.not_subset.mp
        (fun h : A ⊆ (d : Set ℝ) => hA (d.finite_toSet.countable.mono h))
      change a ∉ d at had
      refine ⟨insert a d, ?_, by simp [had, hdn]⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha
      · exact hd hx
  obtain ⟨d, hd, hdc⟩ := finiteSubset (k - 2)
  let c := d.sum id / 2
  let B : Set ℝ := {x | x - c ∈ A ∧ x - c ∉ d}
  have hB : ¬ B.Countable := by
    intro h
    apply hA
    refine ((h.image (fun x => x - c)).union d.finite_toSet.countable).mono ?_
    intro a ha
    by_cases had : a ∈ d
    · exact Or.inr had
    · exact Or.inl ⟨a + c, by simp [B, ha, had], by simp⟩
  have pairSum {u v : ℝ} (hu : u ∈ B) (hv : v ∈ B) (hne : u ≠ v) :
      ∃ s : Finset ℝ, (s : Set ℝ) ⊆ A ∧ s.card = k ∧ s.sum id = u + v := by
    rcases hu with ⟨hua, hud⟩
    rcases hv with ⟨hva, hvd⟩
    have he : u - c ≠ v - c := fun e => hne (by linarith)
    have hnot : u - c ∉ insert (v - c) d := by simp [he, hud]
    refine ⟨insert (u - c) (insert (v - c) d), ?_, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hua
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hva
      · exact hd ha
    · rw [Finset.card_insert_of_notMem hnot, Finset.card_insert_of_notMem hvd, hdc]
      omega
    · have hc : c * 2 = d.sum id :=
        div_mul_cancel₀ (d.sum id) (by norm_num : (2 : ℝ) ≠ 0)
      calc
        (insert (u - c) (insert (v - c) d)).sum id =
            (u - c) + ((v - c) + d.sum id) := by
          simp only [Finset.sum_insert hnot, Finset.sum_insert hvd, id]
        _ = u + v := by
          rw [← hc]
          ring
  have mono {u v w : ℝ} (hu : u ∈ B) (hv : v ∈ B) (hw : w ∈ B)
      (huv : u ≠ v) (hwv : w ≠ v) : col (S (u + v)) = col (S (w + v)) := by
    obtain ⟨s, hs, hsk, hsu⟩ := pairSum hu hv huv
    obtain ⟨t, ht, htk, htu⟩ := pairSum hw hv hwv
    simpa only [hsu, htu] using hmono s t hs ht hsk htk
  let desc (x : ℝ) : ℕ × Finset (Finset ℕ × ℚ) :=
    (depth (S x), (S x).image (fun i => (tag (depth (S x)) i, b.repr x i)))
  obtain ⟨⟨m, D⟩, hD⟩ : ∃ p, ¬ {x ∈ B | desc x = p}.Countable := by
    by_contra! h
    apply hB
    refine (Set.countable_iUnion h).mono ?_
    intro x hx
    exact Set.mem_iUnion.2 ⟨desc x, hx, rfl⟩
  let X := {x : ℝ // x ∈ B ∧ desc x = (m, D)}
  let J := ↥D
  have dep (x : X) : depth (S x.1) = m := congrArg Prod.fst x.2.2
  have dataEq (x : X) : (S x.1).image (fun i => (tag m i, b.repr x.1 i)) = D := by
    simpa only [desc, dep x] using congrArg Prod.snd x.2.2
  have im (x : X) : Set.InjOn (tag m) (S x.1 : Set I) := by
    simpa only [dep x] using inj (S x.1)
  have coordEx (x : X) (j : J) : ∃ i ∈ S x.1, (tag m i, b.repr x.1 i) = j.1 := by
    apply Finset.mem_image.mp
    rw [dataEq x]
    exact j.2
  choose v hv he using coordEx
  have vt (x : X) (j : J) : tag m (v x j) = j.1.1 := congrArg Prod.fst (he x j)
  have vq (x : X) (j : J) : b.repr x.1 (v x j) = j.1.2 := congrArg Prod.snd (he x j)
  have tagInj (x : X) {j l : J} (e : j.1.1 = l.1.1) : j = l := by
    have h := im x (hv x j) (hv x l) ((vt x j).trans (e.trans (vt x l).symm))
    exact Subtype.ext ((he x j).symm.trans
      ((congrArg (fun i => (tag m i, b.repr x.1 i)) h).trans (he x l)))
  have aligned {x y : X} {j l : J} (e : v x j = v y l) : j = l :=
    tagInj x ((vt x j).symm.trans ((congrArg (tag m) e).trans (vt y l)))
  have covers (x : X) (i : I) : i ∈ S x.1 ↔ ∃ j : J, v x j = i := by
    constructor
    · intro hi
      have hmem : (tag m i, b.repr x.1 i) ∈ D := by
        simpa only [dataEq x] using
          (Finset.mem_image_of_mem (fun a : I => (tag m a, b.repr x.1 a)) hi)
      let j : J := ⟨(tag m i, b.repr x.1 i), hmem⟩
      exact ⟨j, im x (hv x j) hi (vt x j)⟩
    · rintro ⟨j, rfl⟩
      exact hv x j
  have sumSupp (x y : X) : S (x.1 + y.1) = S x.1 ∪ S y.1 := by
    ext i
    have eqCoeff (hx : i ∈ S x.1) (hy : i ∈ S y.1) : b.repr x.1 i = b.repr y.1 i := by
      obtain ⟨j, hj⟩ := (covers x i).1 hx
      obtain ⟨l, hl⟩ := (covers y i).1 hy
      have ejl := aligned (hj.trans hl.symm)
      subst l
      simpa only [hj, hl] using (vq x j).trans (vq y j).symm
    simp only [S, Finset.mem_union, Finsupp.mem_support_iff, map_add, Finsupp.add_apply] at eqCoeff ⊢
    by_cases hx : b.repr x.1 i = 0
    · simp [hx]
    by_cases hy : b.repr y.1 i = 0
    · simp [hy]
    exact iff_of_true (fun hz => hx (by linarith [eqCoeff hx hy])) (Or.inl hx)
  have ident {x y : X} (h : ∀ j, v x j = v y j) : x = y := by
    apply Subtype.ext
    apply b.repr.injective
    apply Finsupp.ext
    intro i
    by_cases hi : i ∈ S x.1
    · obtain ⟨j, hj⟩ := (covers x i).1 hi
      have hl := (h j).symm.trans hj
      simpa only [hj, hl] using (vq x j).trans (vq y j).symm
    · have hy : i ∉ S y.1 := by
        intro e
        obtain ⟨j, hj⟩ := (covers y i).1 e
        exact hi ((covers x i).2 ⟨j, (h j).trans hj⟩)
      simp only [S, Finsupp.mem_support_iff, not_not] at hi hy
      exact hi.trans hy.symm
  let Reg (V : Set X) (j : J) :=
    (∀ x ∈ V, ∀ y ∈ V, v x j = v y j) ∨
      ∀ x ∈ V, {y ∈ V | rank (v y j) ≤ rank (v x j)}.Countable
  have thin (V : Set X) (hV : ¬ V.Countable) (j : J) :
      ∃ U ⊆ V, ¬ U.Countable ∧ Reg U j := by
    let L (a : Ordinal) : Set X := {x ∈ V | rank (v x j) ≤ a}
    by_cases h : ∃ a, ¬ (L a).Countable
    · obtain ⟨o, ho⟩ := h
      let P (q : Ordinal) : Prop :=
        ¬ (L q).Countable → ∃ a, ¬ (L a).Countable ∧ ∀ p < a, (L p).Countable
      have step (q : Ordinal) (ih : ∀ p : Ordinal, p < q → P p) : P q := by
        intro hq
        by_cases hh : ∃ p < q, ¬ (L p).Countable
        · obtain ⟨p, hp, hu⟩ := hh
          exact ih p hp hu
        · refine ⟨q, hq, ?_⟩
          intro p hp
          by_contra hu
          exact hh ⟨p, hp, hu⟩
      have least : P o := wellFounded_lt.induction o step
      obtain ⟨a, ha, hmin⟩ := least ho
      let E : Set X := {x ∈ V | rank (v x j) = a}
      by_cases hE : E.Countable
      · let U : Set X := {x ∈ V | rank (v x j) < a}
        have hU : ¬ U.Countable := by
          intro hu
          apply ha
          refine (hu.union hE).mono ?_
          rintro x ⟨hx, hxa⟩
          rcases lt_or_eq_of_le hxa with hl | hl
          · exact Or.inl ⟨hx, hl⟩
          · exact Or.inr ⟨hx, hl⟩
        refine ⟨U, ?_, hU, Or.inr ?_⟩
        · intro x hx
          exact hx.1
        · intro x hx
          have hxlt : rank (v x j) < a := hx.2
          refine (hmin (rank (v x j)) hxlt).mono ?_
          intro y hy
          exact ⟨hy.1.1, hy.2⟩
      · refine ⟨E, ?_, hE, Or.inl ?_⟩
        · intro x hx
          exact hx.1
        · intro x hx y hy
          exact hrank (hx.2.trans hy.2.symm)
    · refine ⟨V, ?_, hV, Or.inr ?_⟩
      · intro x hx
        exact hx
      · intro x _
        by_contra hn
        exact h ⟨rank (v x j), hn⟩
  have hereditary {U V : Set X} (h : U ⊆ V) {j : J} (hv' : Reg V j) : Reg U j := by
    rcases hv' with hf | hs
    · exact Or.inl fun x hx y hy => hf x (h hx) y (h hy)
    · refine Or.inr ?_
      intro x hx
      refine (hs x (h hx)).mono ?_
      intro y hy
      exact ⟨h hy.1, hy.2⟩
  have hX : ¬ (Set.univ : Set X).Countable := by
    intro h
    apply hD
    refine (h.image (fun x : X => x.1)).mono ?_
    intro a ha
    exact ⟨⟨a, ha⟩, Set.mem_univ _, rfl⟩
  have many (F : Finset J) : ∃ T : Set X, ¬ T.Countable ∧ ∀ j ∈ F, Reg T j := by
    induction F using Finset.induction_on with
    | empty => exact ⟨Set.univ, hX, by simp⟩
    | @insert j F hj ih =>
      obtain ⟨V, hV, hF⟩ := ih
      obtain ⟨U, hUV, hU, hreg⟩ := thin V hV j
      refine ⟨U, hU, fun l hl => ?_⟩
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact hreg
      · exact hereditary hUV (hF _ hl)
  obtain ⟨T, hT, hreg⟩ := many Finset.univ
  let fixed (j : J) := ∀ x ∈ T, ∀ y ∈ T, v x j = v y j
  obtain ⟨j₀, hj₀⟩ : ∃ j : J, ¬ fixed j := by
    by_contra! h
    apply hT
    have hs : T.Subsingleton := by
      intro x hx y hy
      exact ident (fun j => h j x hx y hy)
    exact hs.finite.countable
  let laterThan (y x : X) := ∀ j, ¬ fixed j → rank (v x j) < rank (v y j)
  have distinct {y x : X} (h : laterThan y x) : x.1 ≠ y.1 := by
    intro e
    have exy : x = y := Subtype.ext e
    subst y
    exact lt_irrefl _ (h j₀ hj₀)
  have later (U : Set X) (hUT : U ⊆ T) (hU : ¬ U.Countable) (x : X) (hx : x ∈ T) :
      ∃ y ∈ U, laterThan y x := by
    let bad (j : {j : J // ¬ fixed j}) := {y ∈ T | rank (v y j.1) ≤ rank (v x j.1)}
    have hc : (⋃ j, bad j).Countable := Set.countable_iUnion fun j =>
      (Or.resolve_left (hreg j.1 (Finset.mem_univ _)) j.2) x hx
    obtain ⟨y, hy, he⟩ := Set.not_subset.mp (fun h : U ⊆ ⋃ j, bad j => hU (hc.mono h))
    refine ⟨y, hy, fun j hj => lt_of_not_ge (fun h => he ?_)⟩
    exact Set.mem_iUnion.2 ⟨⟨j, hj⟩, hUT hy, h⟩
  let shape (n : ℕ) (x : X) := fun j : J => tag n (v x j)
  obtain ⟨x, hx, hcx⟩ : ∃ x ∈ T, ∀ n, ¬ {y ∈ T | shape n y = shape n x}.Countable := by
    let fiber (p : ℕ × (J → Finset ℕ)) := {y ∈ T | shape p.1 y = p.2}
    by_contra! h
    apply hT
    refine (Set.countable_iUnion (fun p : {p // (fiber p).Countable} => p.property)).mono ?_
    intro a ha
    obtain ⟨n, hn⟩ := h a ha
    exact Set.mem_iUnion.2 ⟨⟨(n, shape n a), hn⟩, ha, rfl⟩
  obtain ⟨y, hy, hxy⟩ := later T (fun _ h => h) hT x hx
  let K := J ⊕ {j : J // ¬ fixed j}
  let w (a : X) : K → I := Sum.elim (v y) (fun j => v a j.1)
  have reps (a : X) (ha : a ∈ T) (i : I) :
      i ∈ S (a.1 + y.1) ↔ ∃ l : K, w a l = i := by
    rw [sumSupp, Finset.mem_union, covers a, covers y]
    constructor
    · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
      · by_cases hf : fixed j
        · exact ⟨Sum.inl j, (hf y hy a ha).trans hj⟩
        · exact ⟨Sum.inr ⟨j, hf⟩, hj⟩
      · exact ⟨Sum.inl j, hj⟩
    · rintro ⟨j | j, hj⟩
      · exact Or.inr ⟨j, hj⟩
      · exact Or.inl ⟨j.1, hj⟩
  have winj (a : X) (ha : ∀ j, ¬ fixed j → v a j ≠ v y j) : Function.Injective (w a) := by
    intro p q e
    rcases p with j | ⟨j, hj⟩ <;> rcases q with l | ⟨l, hl⟩
    · exact congrArg Sum.inl (aligned (show v y j = v y l from e))
    · change v y j = v a l at e
      have ej := aligned e
      subst l
      exact (ha j hl e.symm).elim
    · change v a j = v y l at e
      have ej := aligned e
      subst l
      exact (ha j hj e).elim
    · exact congrArg Sum.inr (Subtype.ext (aligned (show v a j = v a l from e)))
  let s := S (x.1 + y.1)
  let n := depth s
  have mn : m < n := by
    by_contra! hn
    have h₁ : v x j₀ ∈ s := (reps x hx _).2 ⟨Sum.inr ⟨j₀, hj₀⟩, rfl⟩
    have h₂ : v y j₀ ∈ s := (reps x hx _).2 ⟨Sum.inl j₀, rfl⟩
    have heq := inj s h₁ h₂ (down hn ((vt x j₀).trans (vt y j₀).symm))
    exact (ne_of_lt (hxy j₀ hj₀)) (congrArg rank heq)
  obtain ⟨z, hz', hyz⟩ := later {a ∈ T | shape n a = shape n x}
    (fun _ ha => ha.1) (hcx n) y hy
  have hz : z ∈ T := hz'.1
  let t := S (z.1 + y.1)
  have agree (r : ℕ) (hr : r ≤ n) (p : K) : tag r (w z p) = tag r (w x p) := by
    rcases p with j | j
    · rfl
    · exact down hr (congrFun hz'.2 j.1)
  have test (a : X) (ha : a ∈ T) (hw : Function.Injective (w a)) (r : ℕ) :
      Set.InjOn (tag r) (S (a.1 + y.1) : Set I) ↔ Function.Injective (fun p => tag r (w a p)) := by
    constructor
    · intro h p q heq
      exact hw (h ((reps a ha _).2 ⟨p, rfl⟩) ((reps a ha _).2 ⟨q, rfl⟩) heq)
    · intro h i hi j hj heq
      obtain ⟨p, rfl⟩ := (reps a ha _).1 hi
      obtain ⟨q, rfl⟩ := (reps a ha _).1 hj
      exact congrArg (w a) (h heq)
  have ix := winj x (fun j hj e => (ne_of_lt (hxy j hj)) (congrArg rank e))
  have iz := winj z (fun j hj e => (ne_of_lt (hyz j hj)) (congrArg rank e.symm))
  have tests (r : ℕ) (hr : r ≤ n) :
      Set.InjOn (tag r) (t : Set I) ↔ Set.InjOn (tag r) (s : Set I) := by
    rw [test z hz iz r, test x hx ix r, funext (agree r hr)]
  have hle : depth t ≤ n := Nat.find_min' (sep t) ((tests n le_rfl).2 (inj s))
  have ht : depth t = n := le_antisymm hle (Nat.find_min' (sep s) ((tests _ hle).1 (inj t)))
  have images : t.image (tag n) = s.image (tag n) := by
    ext q
    simp only [s, t, Finset.mem_image, reps z hz, reps x hx]
    constructor
    · rintro ⟨i, ⟨p, rfl⟩, hp⟩
      exact ⟨_, ⟨p, rfl⟩, (agree n le_rfl p).symm.trans hp⟩
    · rintro ⟨i, ⟨p, rfl⟩, hp⟩
      exact ⟨_, ⟨p, rfl⟩, (agree n le_rfl p).trans hp⟩
  let p := pick n (s.image (tag n))
  have hp : valid n (s.image (tag n)) p := picked s (show 0 < n by omega)
  obtain ⟨i, hi, hip⟩ := Finset.mem_image.mp hp.1
  obtain ⟨j, hj, hjp⟩ := Finset.mem_image.mp hp.2.1
  obtain ⟨l, rfl⟩ := (reps x hx i).1 hi
  obtain ⟨r, rfl⟩ := (reps x hx j).1 hj
  have hlr : l ≠ r := by
    rintro rfl
    exact hp.2.2.1 (hip.symm.trans hjp)
  have prev : tag (n - 1) (w x l) = tag (n - 1) (w x r) := by
    have hq : p.1 ∩ Finset.range (n - 1) = p.2 ∩ Finset.range (n - 1) := hp.2.2.2
    simpa only [← hip, ← hjp, trunc (n - 1) n (Nat.sub_le n 1)] using hq
  have hsCol : col s = (if rank (w x l) < rank (w x r) then (1 : Fin 2) else 0) :=
    readCol s n p rfl rfl hi hj hip hjp
  have htCol : col t = (if rank (w z l) < rank (w z r) then (1 : Fin 2) else 0) :=
    readCol t n p ht (congrArg (pick n) images)
      ((reps z hz _).2 ⟨l, rfl⟩) ((reps z hz _).2 ⟨r, rfl⟩)
      ((agree n le_rfl l).trans hip) ((agree n le_rfl r).trans hjp)
  have hst : col s = col t :=
    mono x.2.1 y.2.1 z.2.1 (distinct hxy) (distinct hyz).symm
  have hcolors :
      (if rank (w x l) < rank (w x r) then (1 : Fin 2) else 0) =
      (if rank (w z l) < rank (w z r) then (1 : Fin 2) else 0) :=
    hsCol.symm.trans (hst.trans htCol)
  have same : tag m (w x l) = tag m (w x r) :=
    down (show m ≤ n - 1 by omega) prev
  let base : K → J := Sum.elim id (fun j => j.1)
  have baseTag (u : K) : tag m (w x u) = (base u).1.1 := by
    rcases u with j | j
    · exact vt y j
    · exact vt x j.1
  have hbase : base l = base r :=
    tagInj x ((baseTag l).symm.trans (same.trans (baseTag r)))
  rcases l with a | ⟨a, ha⟩ <;> rcases r with b' | ⟨b', hb⟩
  · change a = b' at hbase
    exact hlr (congrArg Sum.inl hbase)
  · change a = b' at hbase
    subst b'
    change (if rank (v y a) < rank (v x a) then (1 : Fin 2) else 0) =
      (if rank (v y a) < rank (v z a) then (1 : Fin 2) else 0) at hcolors
    exact (by decide : (0 : Fin 2) ≠ 1) (by
      simpa only [if_neg (not_lt_of_ge (hxy a hb).le), if_pos (hyz a hb)] using hcolors)
  · change a = b' at hbase
    subst b'
    change (if rank (v x a) < rank (v y a) then (1 : Fin 2) else 0) =
      (if rank (v z a) < rank (v y a) then (1 : Fin 2) else 0) at hcolors
    exact (by decide : (1 : Fin 2) ≠ 0) (by
      simpa only [if_pos (hxy a ha), if_neg (not_lt_of_ge (hyz a ha).le)] using hcolors)
  · change a = b' at hbase
    exact hlr (congrArg Sum.inr (Subtype.ext hbase))

end Erdos965
