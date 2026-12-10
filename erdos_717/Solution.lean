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
# Erdős Problem 717

*References:*
- [erdosproblems.com/717](https://www.erdosproblems.com/717)
- [ErFa81] Erdős, Paul and Fajtlowicz, Siemion, *On the conjecture of Hajós*. Combinatorica 1
  (1981), 141-143. [PDF](https://www.renyi.hu/~p_erdos/1981-17.pdf)
- [FLS13] Fox, Jacob and Lee, Choongbum and Sudakov, Benny, *Chromatic number, clique
  subdivisions, and the conjectures of Hajós and Erdős-Fajtlowicz*. Combinatorica 33 (2013),
  181-197. [arXiv:1107.1920](https://arxiv.org/abs/1107.1920)
-/

@[expose] public section

open Filter Topology

namespace Erdos717

/-- The edges of $K_r$ on `Fin r`, each written as a pair `(i, j)` with `i < j`. -/

abbrev CliqueEdge (r : ℕ) := {e : Fin r × Fin r // e.1 < e.2}

/-- The vertices of a walk other than its two endpoints. -/
def walkInteriorSet {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) : Set V :=
  {x | x ∈ p.support ∧ x ≠ u ∧ x ≠ v}

/--
A subdivision of the complete graph $K_r$ in `G`: `r` distinct branch vertices, and for each
edge `(i, j)` of $K_r$ a path in `G` from the `i`th to the `j`th branch vertex. The interiors of
these paths are pairwise disjoint and contain no branch vertex.
-/
structure CliqueSubdivision {V : Type*} (G : SimpleGraph V) (r : ℕ) where
  branch : Fin r ↪ V
  path : ∀ e : CliqueEdge r, G.Walk (branch e.1.1) (branch e.1.2)
  path_isPath : ∀ e, (path e).IsPath
  interior_avoids_branch : ∀ e, Disjoint (walkInteriorSet (path e)) (Set.range branch)
  interior_pairwise : Pairwise fun e f =>
    Disjoint (walkInteriorSet (path e)) (walkInteriorSet (path f))

/-- `G` contains a subdivision of the complete graph $K_r$. -/
def ContainsCliqueSubdivision {V : Type*} (G : SimpleGraph V) (r : ℕ) : Prop :=
  Nonempty (CliqueSubdivision G r)

open scoped Classical in
/--
$\sigma(G)$: the largest `r` such that `G` contains a subdivision of $K_r$.

A subdivision of $K_r$ has `r` distinct branch vertices, so it is enough to search `r ≤ |V|`.
Every graph contains a subdivision of $K_0$, so $\sigma(G) = 0$ only if `V` is empty.
-/
noncomputable def cliqueSubdivisionNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Nat.findGreatest (ContainsCliqueSubdivision G) (Fintype.card V)

/-- The complete graph $K_1$ has no edges. -/
theorem CliqueEdge.isEmpty_one : IsEmpty (CliqueEdge 1) :=
  ⟨fun e => (lt_irrefl e.1.1) (Subsingleton.elim e.1.2 e.1.1 ▸ e.2)⟩

/-- A single vertex is a subdivision of $K_1$. -/
theorem containsCliqueSubdivision_one {V : Type*} (G : SimpleGraph V) (v : V) :
    ContainsCliqueSubdivision G 1 := by
  have := CliqueEdge.isEmpty_one
  exact ⟨{
    branch := ⟨fun _ => v, fun a b _ => Subsingleton.elim a b⟩
    path := fun e => isEmptyElim e
    path_isPath := fun e => isEmptyElim e
    interior_avoids_branch := fun e => isEmptyElim e
    interior_pairwise := fun e => isEmptyElim e }⟩

/-- A subdivision of $K_r$ has `r` distinct branch vertices, so `r ≤ |V|`. -/
theorem card_le_of_containsCliqueSubdivision {V : Type*} [Fintype V] {G : SimpleGraph V}
    {r : ℕ} (h : ContainsCliqueSubdivision G r) : r ≤ Fintype.card V := by
  obtain ⟨S⟩ := h
  simpa using Fintype.card_le_of_injective S.branch S.branch.injective

/-- If `G` contains a subdivision of $K_r$, then $r \leq \sigma(G)$. -/
theorem le_cliqueSubdivisionNumber {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}
    (h : ContainsCliqueSubdivision G r) : r ≤ cliqueSubdivisionNumber G := by
  classical
  exact Nat.le_findGreatest (card_le_of_containsCliqueSubdivision h) h

/-- Every graph with a vertex has $\sigma(G) \geq 1$. -/
theorem one_le_cliqueSubdivisionNumber {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : 1 ≤ cliqueSubdivisionNumber G :=
  le_cliqueSubdivisionNumber (containsCliqueSubdivision_one G (Classical.choice inferInstance))

/--
Erdős and Fajtlowicz [ErFa81, Theorem 3] showed that for almost all graphs on $n$ vertices
$$\chi(G) \gg \frac{n^{1/2}}{\log n}\sigma(G).$$
As in [ErFa81, p. 141], "almost all" means all but $o(2^{\binom{n}{2}})$ labelled graphs on $n$
vertices.
-/
theorem erdos_717.variants.erdos_fajtlowicz :
    ∃ C : ℝ, 0 < C ∧
      Tendsto (fun n : ℕ =>
        (Nat.card {G : SimpleGraph (Fin n) //
          ¬ (C * (Real.sqrt n / Real.log n) * (cliqueSubdivisionNumber G : ℝ) <
            (G.chromaticNumber.toNat : ℝ))} : ℝ) / 2 ^ n.choose 2) atTop (𝓝 0) := by
  classical
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlim : Tendsto (fun n : ℕ => (2 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ⟨Real.log 2 / 90, by positivity,
    squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hlim⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have two (k : ℕ) : 2 * k.choose 2 + k = k * k := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      nlinarith only [ih]
  let d := Nat.log 2 n
  let t := 4 * (d + 1) + 1
  have hd₀ : 2 ^ d ≤ n := by apply Nat.pow_log_le_self <;> omega
  have hd₁ : n < 2 ^ (d + 1) := by apply Nat.lt_pow_succ_log_self <;> omega
  have hd : 1 ≤ d := by
    by_cases hz : d = 0
    · simp [hz] at hd₁
      omega
    · omega
  have htlog : (t : ℝ) * Real.log 2 ≤ 9 * Real.log n := by
    have hpow : (2 : ℝ) ^ d ≤ n := by exact_mod_cast hd₀
    have hl := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ d) hpow
    rw [Real.log_pow] at hl
    have ht : (t : ℝ) ≤ 9 * (d : ℝ) := by
      exact_mod_cast (show t ≤ 9 * d by dsimp [t]; omega)
    nlinarith only [hl, mul_le_mul_of_nonneg_right ht hlog₂.le]
  have hcount : n.choose t * n ≤ 2 ^ (t.choose 2) := by
    have he : (d + 1) * t + (d + 1) ≤ t.choose 2 := by
      have h := two t
      dsimp only [t] at h ⊢
      nlinarith only [h, Nat.zero_le d, Nat.zero_le (d * d)]
    calc
      n.choose t * n ≤ n ^ t * n := Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)
      _ ≤ (2 ^ (d + 1)) ^ t * 2 ^ (d + 1) := by gcongr <;> omega
      _ = 2 ^ ((d + 1) * t + (d + 1)) := by
        rw [pow_add (2 : ℕ) ((d + 1) * t) (d + 1), pow_mul]
      _ ≤ _ := by gcongr <;> omega
  let E := Finset (Fin n)
  let pairs (s : E) := s.powersetCard 2
  let U := pairs Finset.univ
  have hU : U.card = n.choose 2 := by simp [U, pairs, Finset.card_powersetCard]
  have subU (s : E) : pairs s ⊆ U := fun _ he =>
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp he).2⟩
  let code (G : SimpleGraph (Fin n)) :=
    U.filter fun e => ∀ x ∈ e, ∀ y ∈ e, ¬ G.Adj x y
  have pair_mem (G : SimpleGraph (Fin n)) {i j : Fin n} (h : i ≠ j) :
      ({i, j} : E) ∈ code G ↔ ¬ G.Adj i j := by
    constructor
    · intro he
      have hall : ∀ x ∈ ({i, j} : Finset (Fin n)), ∀ y ∈ ({i, j} : Finset (Fin n)),
          ¬ G.Adj x y := (Finset.mem_filter.mp he).2
      exact hall i (Finset.mem_insert.mpr (Or.inl rfl)) j
        (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl)))
    · intro hij
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, Finset.card_pair h⟩, ?_⟩
      intro x hx y hy hxy
      change x ∈ ({i, j} : Finset (Fin n)) at hx
      change y ∈ ({i, j} : Finset (Fin n)) at hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hxy.ne rfl
      · exact hij hxy
      · exact hij hxy.symm
      · exact hxy.ne rfl
  have inj : Function.Injective code := by
    intro G H h
    ext i j
    by_cases he : i = j
    · subst j
      simp
    · have hh : (¬ G.Adj i j) ↔ ¬ H.Adj i j := by
        rw [← pair_mem G he, ← pair_mem H he, h]
      tauto
  let complete (p : Finset E) (F : Finset (Finset E)) :=
    (F.product (U \ p).powerset).image fun a => a.1 ∪ a.2
  have mem_complete (G : SimpleGraph (Fin n)) (p : Finset E) (F : Finset (Finset E))
      (h : code G ∩ p ∈ F) : code G ∈ complete p F := by
    refine Finset.mem_image.mpr ⟨(code G ∩ p, code G \ p),
      Finset.mem_product.mpr ⟨h, Finset.mem_powerset.mpr ?_⟩, ?_⟩
    · intro a ha
      obtain ⟨hz, hp⟩ := Finset.mem_sdiff.mp ha
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hz).1, hp⟩
    · ext a
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
  have completions (p : Finset E) (F : Finset (Finset E)) (hp : p ⊆ U) :
      ((complete p F).card : ℝ) / 2 ^ U.card ≤ (F.card : ℝ) / 2 ^ p.card := by
    have hc : (complete p F).card ≤ F.card * 2 ^ (U.card - p.card) := by
      calc
        _ ≤ (F.product (U \ p).powerset).card := by apply Finset.card_image_le
        _ = _ := by simp [Finset.card_sdiff_of_subset hp]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ ((F.card : ℝ) * 2 ^ (U.card - p.card)) * 2 ^ p.card :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
      _ = _ := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (Finset.card_le_card hp)]
  have union_bound (s : Finset E) (f : E → Finset (Finset E)) (w : ℝ)
      (h : ∀ i ∈ s, ((f i).card : ℝ) / 2 ^ U.card ≤ w) :
      ((s.biUnion f).card : ℝ) / 2 ^ U.card ≤ s.card * w := by
    have hp : (0 : ℝ) < 2 ^ U.card := by positivity
    apply (div_le_iff₀ hp).mpr
    calc
      _ ≤ ∑ i ∈ s, ((f i).card : ℝ) := by
        exact_mod_cast (show (s.biUnion f).card ≤ ∑ i ∈ s, (f i).card by
          apply Finset.card_biUnion_le)
      _ ≤ ∑ _i ∈ s, w * 2 ^ U.card :=
        Finset.sum_le_sum fun i hi => (div_le_iff₀ hp).mp (h i hi)
      _ = _ := by simp [nsmul_eq_mul, mul_assoc]
  let X := (Finset.univ : Finset (Fin n)).powersetCard t
  let independent (s : E) := complete (pairs s) {pairs s}
  let A := X.biUnion independent
  have hA : (A.card : ℝ) / 2 ^ U.card ≤ 1 / (n : ℝ) := by
    calc
      _ ≤ (X.card : ℝ) * (1 / (2 : ℝ) ^ (t.choose 2)) := by
        refine union_bound X independent _ ?_
        intro s hsX
        have hs : s.card = t := (Finset.mem_powersetCard.mp hsX).2
        have hp : (pairs s).card = t.choose 2 := by
          simp [pairs, Finset.card_powersetCard, hs]
        simpa only [independent, Finset.card_singleton, Nat.cast_one, ← hp] using
          completions (pairs s) {pairs s} (subU s)
      _ ≤ _ := by
        have hx : X.card = n.choose t := by simp [X, Finset.card_powersetCard]
        rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) hn', one_mul, hx]
        exact_mod_cast hcount
  let sparse (p : Finset E) := p.powerset.filter fun q => q.card ≤ n
  have sparse_bound (p : Finset E) :
      ((sparse p).card : ℝ) ≤ 2 ^ n * (3 / 2 : ℝ) ^ p.card := by
    calc
      _ = ∑ _q ∈ sparse p, (1 : ℝ) := by simp
      _ ≤ ∑ q ∈ sparse p, (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ q.card := by
        refine Finset.sum_le_sum fun q hq => ?_
        rw [div_pow, one_pow, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), one_mul]
        exact pow_le_pow_right₀ (by norm_num) (Finset.mem_filter.mp hq).2
      _ ≤ ∑ q ∈ p.powerset, (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ q.card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)
      _ = _ := by
        rw [← Finset.mul_sum]
        congr 1
        calc
          _ = ∏ _i ∈ p, ((1 / 2 : ℝ) + 1) := by rw [Finset.prod_add] <;> simp
          _ = _ := by norm_num <;> rw [div_pow]
  let Y := (Finset.univ : Finset (Fin n)).powerset.filter fun s => 8 * n ≤ (pairs s).card
  let dense (s : E) := complete (pairs s) (sparse (pairs s))
  let B := Y.biUnion dense
  have hB : (B.card : ℝ) / 2 ^ U.card ≤ 1 / (n : ℝ) := by
    have hy : Y.card ≤ 2 ^ n := by
      calc
        _ ≤ (Finset.univ : Finset (Fin n)).powerset.card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        _ = _ := by simp
    calc
      _ ≤ (Y.card : ℝ) * (2 ^ n * (3 / 4 : ℝ) ^ (8 * n)) := by
        refine union_bound Y dense _ ?_
        intro s hs
        let p := pairs s
        calc
          _ ≤ ((sparse p).card : ℝ) / 2 ^ p.card := completions p _ (subU s)
          _ ≤ (2 ^ n * (3 / 2 : ℝ) ^ p.card) / 2 ^ p.card :=
            div_le_div_of_nonneg_right (sparse_bound p) (by positivity)
          _ = (2 : ℝ) ^ n * (3 / 4 : ℝ) ^ p.card := by
            rw [mul_div_assoc, ← div_pow, show (3 / 2 : ℝ) / 2 = 3 / 4 by norm_num]
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.mem_filter.mp hs).2)
            (by positivity)
      _ ≤ (2 : ℝ) ^ n * (2 ^ n * (3 / 4 : ℝ) ^ (8 * n)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hy) (by positivity)
      _ = ((2 : ℝ) * (2 * (3 / 4) ^ 8)) ^ n := by simp only [mul_pow, pow_mul]
      _ ≤ (1 / 2 : ℝ) ^ n := by gcongr <;> norm_num
      _ ≤ 1 / (n : ℝ) := by
        rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hn']
        simpa only [one_mul] using
          (show (n : ℝ) ≤ 2 ^ n by
            exact_mod_cast (show n < 2 ^ n from Nat.lt_two_pow_self).le)
  have missing (G : SimpleGraph (Fin n)) {r : ℕ} (S : CliqueSubdivision G r) :
      (code G ∩ pairs (Finset.univ.map S.branch)).card ≤ n := by
    have rep (e : ↥(code G ∩ pairs (Finset.univ.map S.branch))) : ∃ a : CliqueEdge r,
        e.val = {S.branch a.val.1, S.branch a.val.2} ∧
          ¬ G.Adj (S.branch a.val.1) (S.branch a.val.2) := by
      obtain ⟨hg, hb⟩ := Finset.mem_inter.mp e.property
      obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp hb
      obtain ⟨x, y, hxy, he⟩ := Finset.card_eq_two.mp hc
      have hx : x ∈ Finset.univ.map S.branch := hs (by simp [he])
      have hy : y ∈ Finset.univ.map S.branch := hs (by simp [he])
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy
      have hna := (pair_mem G hxy).mp (he ▸ hg)
      rcases lt_trichotomy i j with h | rfl | h
      · exact ⟨⟨(i, j), h⟩, he, hna⟩
      · exact (hxy rfl).elim
      · exact ⟨⟨(j, i), h⟩, he.trans (Finset.pair_comm _ _), fun h => hna h.symm⟩
    choose a ha hna using rep
    have interior {u v : Fin n} (p : G.Walk u v) (hd : u ≠ v) (hnadj : ¬ G.Adj u v) :
        ∃ x, x ∈ walkInteriorSet p := by
      cases p with
      | nil => exact (hd rfl).elim
      | cons h q =>
        exact ⟨_, List.mem_cons_of_mem _ q.start_mem_support, h.ne.symm, fun he => hnadj (he ▸ h)⟩
    have pick (e : ↥(code G ∩ pairs (Finset.univ.map S.branch))) :
        ∃ x, x ∈ walkInteriorSet (S.path (a e)) :=
      interior _ (fun h => (a e).property.ne (S.branch.injective h)) (hna e)
    choose v hv using pick
    have hv' : Function.Injective v := by
      intro e f hef
      by_contra h
      have hne : a e ≠ a f := by
        intro he
        exact h (Subtype.ext (by rw [ha e, ha f, he]))
      exact Set.disjoint_left.mp (S.interior_pairwise hne) (hv e) (by rw [hef]; exact hv f)
    have hc : Fintype.card ↥(code G ∩ pairs (Finset.univ.map S.branch)) ≤ Fintype.card (Fin n) :=
      Fintype.card_le_of_injective v hv'
    simpa only [Fintype.card_coe, Fintype.card_fin] using hc
  let bad (G : SimpleGraph (Fin n)) := ¬ (Real.log 2 / 90 * (Real.sqrt n / Real.log n) *
    (cliqueSubdivisionNumber G : ℝ) < (G.chromaticNumber.toNat : ℝ))
  have cover (G : SimpleGraph (Fin n)) (hg : bad G) : code G ∈ A ∪ B := by
    by_cases ha : code G ∈ A
    · exact Finset.mem_union.mpr (Or.inl ha)
    by_cases hb : code G ∈ B
    · exact Finset.mem_union.mpr (Or.inr hb)
    exfalso
    apply hg
    have hcol : G.Colorable n := ⟨⟨id, fun {_ _} h => h.ne⟩⟩
    have hfin : G.chromaticNumber ≠ ⊤ := (lt_of_le_of_lt hcol.chromaticNumber_le (by simp)).ne
    have hopt : G.Colorable G.chromaticNumber.toNat := by
      rw [← SimpleGraph.chromaticNumber_le_iff_colorable] <;>
        simp [ENat.natCast_toNat hfin]
    obtain ⟨c⟩ := hopt
    let K (i : Fin G.chromaticNumber.toNat) := Finset.univ.filter fun x : Fin n => c x = i
    have hK (i) : (K i).card ≤ t := by
      by_contra! hc
      obtain ⟨s, hs, hst⟩ := Finset.exists_subset_card_eq (le_of_lt hc)
      apply ha
      refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hst⟩, ?_⟩
      have same (x) (hx : x ∈ s) : c x = i := (Finset.mem_filter.mp (hs hx)).2
      have hp : pairs s ⊆ code G := by
        intro e he
        have hsub := (Finset.mem_powersetCard.mp he).1
        exact Finset.mem_filter.mpr ⟨subU s he, fun x hx y hy hxy =>
          c.valid hxy ((same x (hsub hx)).trans (same y (hsub hy)).symm)⟩
      exact mem_complete G (pairs s) {pairs s} (by simp [Finset.inter_eq_right.mpr hp])
    have hfull : (Finset.univ : Finset (Fin n)) ⊆ Finset.univ.biUnion K := by
      intro x _
      exact Finset.mem_biUnion.mpr
        ⟨c x, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hχ : n ≤ G.chromaticNumber.toNat * t := calc
      n = (Finset.univ : Finset (Fin n)).card := by simp
      _ ≤ _ := Finset.card_le_card hfull
      _ ≤ ∑ i, (K i).card := by apply Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin G.chromaticNumber.toNat, t := Finset.sum_le_sum fun i _ => hK i
      _ = _ := by simp
    have small (r : ℕ) (S : CliqueSubdivision G r) : (r : ℝ) ≤ 5 * Real.sqrt n := by
      let s := Finset.univ.map S.branch
      have hs : s.card = r := by simp [s]
      have hm : r.choose 2 < 8 * n := by
        by_contra! hm
        apply hb
        refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩, ?_⟩
        · simpa only [pairs, Finset.card_powersetCard, hs] using hm
        · exact mem_complete G (pairs s) (sparse (pairs s)) (Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, missing G S⟩)
      have hr : r ≤ n := by simpa using Fintype.card_le_of_injective S.branch S.branch.injective
      have hsquare : r ^ 2 ≤ 25 * n := by
        have h := two r
        rw [pow_two]
        omega
      apply (sq_le_sq₀ (by positivity : (0 : ℝ) ≤ r) (by positivity : 0 ≤ 5 * Real.sqrt n)).mp
      calc
        (r : ℝ) ^ 2 ≤ 25 * (n : ℝ) := by exact_mod_cast hsquare
        _ = (5 * Real.sqrt n) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (show 0 ≤ (n : ℝ) by positivity)] <;> norm_num
    have bound (m : ℕ) :
        (Nat.findGreatest (ContainsCliqueSubdivision G) m : ℝ) ≤ 5 * Real.sqrt n := by
      induction m with
      | zero => simp only [Nat.findGreatest, Nat.cast_zero]; positivity
      | succ m ih =>
        by_cases h : ContainsCliqueSubdivision G (m + 1)
        · simpa only [Nat.findGreatest, if_pos h] using small _ (Classical.choice h)
        · simpa only [Nat.findGreatest, if_neg h] using ih
    have hσ : (cliqueSubdivisionNumber G : ℝ) ≤ 5 * Real.sqrt n := bound _
    have hχ' : (n : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) * t := by exact_mod_cast hχ
    have hprod : (n : ℝ) * Real.log 2 ≤
        (G.chromaticNumber.toNat : ℝ) * (9 * Real.log n) := calc
      _ ≤ ((G.chromaticNumber.toNat : ℝ) * t) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hχ' hlog₂.le
      _ = (G.chromaticNumber.toNat : ℝ) * ((t : ℝ) * Real.log 2) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left htlog (by positivity)
    have hroot : Real.sqrt n * (cliqueSubdivisionNumber G : ℝ) ≤ 5 * (n : ℝ) := calc
      _ ≤ Real.sqrt n * (5 * Real.sqrt n) :=
        mul_le_mul_of_nonneg_left hσ (Real.sqrt_nonneg _)
      _ = 5 * (Real.sqrt n) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt (show 0 ≤ (n : ℝ) by positivity)]
    have hweighted := mul_le_mul_of_nonneg_left hroot hlog₂.le
    calc
      Real.log 2 / 90 * (Real.sqrt n / Real.log n) * (cliqueSubdivisionNumber G : ℝ) =
          (Real.log 2 * (Real.sqrt n * (cliqueSubdivisionNumber G : ℝ)) / 90) /
            Real.log n := by
              simp only [div_eq_mul_inv]
              ring
      _ < (G.chromaticNumber.toNat : ℝ) := by
        apply (div_lt_iff₀ hlog).mpr
        apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 90)).mpr
        nlinarith only [hweighted, hprod, mul_pos hn' hlog₂]
  let enc : {G : SimpleGraph (Fin n) // bad G} → ↥(A ∪ B) :=
    fun G => ⟨code G.val, cover G.val G.property⟩
  have henc : Function.Injective enc := by
    intro G H he
    apply Subtype.ext
    apply inj
    exact congrArg (fun z : ↥(A ∪ B) => z.val) he
  have hN : Nat.card {G : SimpleGraph (Fin n) // bad G} ≤ (A ∪ B).card := by
    let _ : Fintype {G : SimpleGraph (Fin n) // bad G} := Fintype.ofInjective enc henc
    rw [Nat.card_eq_fintype_card]
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective enc henc
  have hsum : Nat.card {G : SimpleGraph (Fin n) // bad G} ≤ A.card + B.card :=
    hN.trans (by apply Finset.card_union_le)
  change (Nat.card {G : SimpleGraph (Fin n) // bad G} : ℝ) / 2 ^ n.choose 2 ≤ 2 / (n : ℝ)
  rw [← hU]
  calc
    _ ≤ ((A.card : ℝ) + (B.card : ℝ)) / 2 ^ U.card :=
      div_le_div_of_nonneg_right (by exact_mod_cast hsum) (by positivity)
    _ = (A.card : ℝ) / 2 ^ U.card + (B.card : ℝ) / 2 ^ U.card := add_div _ _ _
    _ ≤ 1 / (n : ℝ) + 1 / (n : ℝ) := add_le_add hA hB
    _ = _ := by ring

end Erdos717
