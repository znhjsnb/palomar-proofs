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
# Erdős Problem 805

*References:*
- [erdosproblems.com/805](https://www.erdosproblems.com/805)
- [Er91] Erdős, P., *Problems and results in combinatorial analysis and combinatorial number
  theory*. Graph theory, combinatorics, and applications, Vol. 1 (Kalamazoo, MI, 1988) (1991),
  397-406.
- [AlSu07] Alon, N. and Sudakov, B., *On graphs with subgraphs having large independence
  numbers*. J. Graph Theory 56 (2007), 149-157.
  [arXiv:0706.4099](https://arxiv.org/abs/0706.4099)
- [ABS21] Alon, N., Bucić, M. and Sudakov, B., *Large cliques and independent sets all over the
  place*. Proc. Amer. Math. Soc. 149 (2021), 3145-3157.
  [arXiv:2004.04718](https://arxiv.org/abs/2004.04718)
-/

@[expose] public section

open Filter

namespace Erdos805

/-- `IsLocallyRamsey G m k`: every set of `m` vertices of `G` contains a clique with at least `k`
vertices and an independent set with at least `k` vertices. -/

def IsLocallyRamsey {n : ℕ} (G : SimpleGraph (Fin n)) (m k : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card = m →
    (∃ C ⊆ S, k ≤ C.card ∧ G.IsClique (C : Set (Fin n))) ∧
    (∃ I ⊆ S, k ≤ I.card ∧ G.IsIndepSet (I : Set (Fin n)))

/-- If every set of `m` vertices contains a clique and an independent set of size `k`, so does
every set of `m' ≥ m` vertices. Thus "every induced subgraph on exactly `m` vertices" and "every
set of at least `m` vertices" (the formulation of [ABS21]) agree. -/
theorem IsLocallyRamsey.mono {n m m' k : ℕ} {G : SimpleGraph (Fin n)}
    (h : IsLocallyRamsey G m k) (hm : m ≤ m') : IsLocallyRamsey G m' k := by
  intro S hS
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (show m ≤ S.card by omega)
  obtain ⟨⟨C, hCT, hCk, hC⟩, ⟨I, hIT, hIk, hI⟩⟩ := h T hT
  exact ⟨⟨C, hCT.trans hTS, hCk, hC⟩, ⟨I, hIT.trans hTS, hIk, hI⟩⟩

/-- `HasRamseyGraphs g`: for all sufficiently large `n` there is a graph on `n` vertices in
which every induced subgraph on `g n` vertices contains a clique and an independent set of size
at least $\log n$ (that is, of at least `⌈log n⌉` vertices; `log` is the natural logarithm). -/
def HasRamseyGraphs (g : ℕ → ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n), IsLocallyRamsey G (g n) ⌈Real.log n⌉₊

/--
Alon and Sudakov [AlSu07] proved that there is no such graph with
$$g(n)=\frac{c}{\log\log n}(\log n)^3$$
for some constant $c>0$.

Here `log` is the natural logarithm, as in [AlSu07], and the statement is for all large `n`.
-/
theorem erdos_805.variants.alon_sudakov :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ¬ ∃ G : SimpleGraph (Fin n),
      IsLocallyRamsey G ⌊c * Real.log n ^ 3 / Real.log (Real.log n)⌋₊ ⌈Real.log n⌉₊ := by
  classical
  have embed {α β : Type} [Fintype α] [Fintype β]
      (hc : Fintype.card α ≤ Fintype.card β) : Nonempty (α ↪ β) := by
    let ι : Fin (Fintype.card α) ↪ Fin (Fintype.card β) :=
      ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hc⟩,
        fun _ _ heq => Fin.ext (congrArg (fun z : Fin (Fintype.card β) => z.val) heq)⟩
    exact ⟨(Fintype.equivFin α).toEmbedding.trans
      (ι.trans (Fintype.equivFin β).symm.toEmbedding)⟩
  have count {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
      (f : α → β) (b : ℕ) (hf : ∀ u, Fintype.card {x // f x = f u} ≤ b) :
      Fintype.card α ≤ Fintype.card β * b := by
    have H (y : β) : Fintype.card {x // f x = y} ≤ b := by
      by_cases hy : ∃ x, f x = y
      · obtain ⟨x, rfl⟩ := hy
        exact hf x
      · letI : IsEmpty {x // f x = y} := ⟨fun z => hy ⟨z.1, z.2⟩⟩
        simp
    calc
      Fintype.card α = Fintype.card (Σ y : β, {x // f x = y}) :=
        Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm
      _ = Finset.univ.sum (fun y : β => Fintype.card {x // f x = y}) := by
        simp only [Fintype.card_sigma]
      _ ≤ Finset.univ.sum (fun _ : β => b) := Finset.sum_le_sum fun y _ => H y
      _ = _ := by simp
  have restrictCount {X : Type} [Fintype X] {m q : ℕ}
      (d : X → Fin m → Fin q) (hd : Function.Injective d) (J : Finset (Fin m))
      (agree : ∀ x y : X, ∀ i ∈ J, d x i = d y i) :
      Fintype.card X ≤ q ^ (m - J.card) := by
    let u (x : X) (i : ↥(Finset.univ \ J)) : Fin q := d x i.1
    have hu : Function.Injective u := by
      intro x y hxy
      apply hd
      funext i
      by_cases hi : i ∈ J
      · exact agree x y i hi
      · let z : ↥(Finset.univ \ J) :=
          ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
        have hz := congrFun hxy z
        exact hz
    have hJ : (Finset.univ \ J).card = m - J.card := by
      simp only [Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ,
        Fintype.card_fin]
    have H := Fintype.card_le_of_injective u hu
    simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hJ] using H
  have obstruction {n m r t k : ℕ} (G : SimpleGraph (Fin n))
      (hr : 2 ≤ r) (hm : 2 * r ≤ m) (hK : 2 * r ≤ k)
      (hmt : r * (r * t) = m) (cap : r * (m ^ 3) ^ t ≤ n)
      (h : IsLocallyRamsey G m k) : False := by
    have hrk : r < k := by omega
    have hm₁ : 1 < m := by omega
    have hmpos : 0 < m := by omega
    have hF : 0 < m ^ 3 := pow_pos hmpos _
    have hm₂ : m < m ^ 2 := by
      simpa only [one_mul, pow_two] using mul_lt_mul_of_pos_right hm₁ hmpos
    have tooFew (D q : ℕ) (hq : m * D < q) :
        (m * q) ^ r * (D ^ r * q ^ (m - 2 * r)) < q ^ m := by
      have hqp : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hq
      have hpow : (m * D) ^ r < q ^ r :=
        pow_lt_pow_left₀ hq (Nat.zero_le (m * D)) (by omega)
      have hexp : r + (r + (m - 2 * r)) = m := by omega
      calc
        (m * q) ^ r * (D ^ r * q ^ (m - 2 * r))
            = (m * D) ^ r * (q ^ r * q ^ (m - 2 * r)) := by
                simp only [mul_pow]
                rw [mul_mul_mul_comm (m ^ r) (q ^ r) (D ^ r) (q ^ (m - 2 * r))] <;> ac_rfl
        _ < q ^ r * (q ^ r * q ^ (m - 2 * r)) :=
          mul_lt_mul_of_pos_right hpow (mul_pos (pow_pos hqp _) (pow_pos hqp _))
        _ = q ^ m := by
          rw [← pow_add q r (m - 2 * r), ← pow_add q r (r + (m - 2 * r)), hexp]
    let nbr (S A : Finset (Fin n)) := S.filter fun b => ∀ a ∈ A, G.Adj a b
    have step (S : Finset (Fin n)) (D : ℕ) (hD : 0 < D) (hS : m ^ 3 * D ≤ S.card) :
        ∃ A ⊆ S, A.card = r ∧ G.IsClique (A : Set _) ∧ D ≤ (nbr S A).card := by
      by_contra hbad
      obtain ⟨q, hqS, hq⟩ : ∃ q : ℕ, m * q ≤ S.card ∧ m * D < q := by
        refine ⟨m ^ 2 * D, ?_, mul_lt_mul_of_pos_right hm₂ hD⟩
        rwa [← Nat.mul_assoc, ← pow_succ' m 2]
      obtain ⟨e⟩ := embed (α := Fin m × Fin q) (β := ↥S) (by
        simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using hqS)
      let v (z : Fin m × Fin q) : Fin n := (e z).1
      have hv : Function.Injective v := Subtype.val_injective.comp e.injective
      have pick (f : Fin m → Fin q) :
          ∃ p : (Bool × Fin r) ↪ Fin m, ∀ i j, i ≠ j →
            G.Adj (v (p i, f (p i))) (v (p j, f (p j))) := by
        let d (i : Fin m) := v (i, f i)
        have hd : Function.Injective d :=
          fun _ _ heq => congrArg (fun z : Fin m × Fin q => z.1) (hv heq)
        let X := Finset.univ.image d
        have hX : X.card = m := by
          simp [X, Finset.card_image_of_injective Finset.univ hd]
        obtain ⟨C, hCX, hk, hcl⟩ := (h X hX).1
        obtain ⟨u⟩ := embed (α := Bool × Fin r) (β := ↥C) (by simpa using hK.trans hk)
        have hh (i : Bool × Fin r) : ∃ j, d j = (u i).1 := by
          simpa only [X, Finset.mem_image, Finset.mem_univ, true_and] using hCX (u i).2
        choose p hp using hh
        have hip : Function.Injective p := by
          intro i j heq
          exact u.injective (Subtype.ext ((hp i).symm.trans ((congrArg d heq).trans (hp j))))
        refine ⟨⟨p, hip⟩, ?_⟩
        intro i j hij
        change G.Adj (d (p i)) (d (p j))
        rw [hp i, hp j]
        exact hcl (u i).2 (u j).2 (fun heq => hij (u.injective (Subtype.ext heq)))
      choose p hp using pick
      let w (f : Fin m → Fin q) (z : Bool × Fin r) : Fin m × Fin q := (p f z, f (p f z))
      let a (f : Fin m → Fin q) (j : Fin r) := w f (false, j)
      let C (f : Fin m → Fin q) := Finset.univ.image (fun j => v (a f j))
      have small (f : Fin m → Fin q) : (nbr S (C f)).card ≤ D := by
        have hi : Function.Injective (fun j => v (a f j)) := by
          intro i j heq
          have hpij : p f (false, i) = p f (false, j) :=
            congrArg (fun z : Fin m × Fin q => z.1) (hv heq)
          exact congrArg (fun z : Bool × Fin r => z.2) ((p f).injective hpij)
        have hc : (C f).card = r := by
          simp [C, Finset.card_image_of_injective Finset.univ hi]
        have hsub : C f ⊆ S := by
          intro x hx
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
          exact (e _).2
        have hcl : G.IsClique (C f : Set (Fin n)) := by
          intro x hx y hy hxy
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
          exact hp f (false, i) (false, j)
            (fun heq => hxy (congrArg (fun z => v (w f z)) heq))
        exact le_of_lt (lt_of_not_ge (fun hh => hbad ⟨C f, hsub, hc, hcl, hh⟩))
      have bound (f₀ : Fin m → Fin q) :
          Fintype.card {f // a f = a f₀} ≤ D ^ r * q ^ (m - 2 * r) := by
        let Y := {f : Fin m → Fin q // a f = a f₀}
        let B := nbr S (C f₀)
        have hit (f : Y) (j : Fin r) : v (w f.1 (true, j)) ∈ B := by
          refine Finset.mem_filter.mpr ⟨(e _).2, ?_⟩
          intro x hx
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
          rw [← congrFun f.2 i]
          exact hp f.1 (false, i) (true, j) (by simp)
        let b (f : Y) (j : Fin r) : ↥B := ⟨v (w f.1 (true, j)), hit f j⟩
        have decode (x y : Y) (j : Fin r) (heq : b x j = b y j) :
            w x.1 (true, j) = w y.1 (true, j) := by
          have hvv : v (w x.1 (true, j)) = v (w y.1 (true, j)) :=
            congrArg (fun z : ↥B => z.val) heq
          exact hv hvv
        have hb (g : Y) : Fintype.card {f : Y // b f = b g} ≤ q ^ (m - 2 * r) := by
          let Z := {f : Y // b f = b g}
          let J := Finset.univ.image (p g.1)
          have hJ : J.card = 2 * r := by
            simp [J, Finset.card_image_of_injective Finset.univ (p g.1).injective]
          have same (f : Z) (z : Bool × Fin r) : w f.1.1 z = w g.1 z := by
            rcases z with ⟨s, j⟩
            cases s with
            | false => exact congrFun (f.1.2.trans g.2.symm) j
            | true =>
              have heq := congrFun f.property j
              exact decode f.1 g j heq
          have fixed (f : Z) {i : Fin m} (hi : i ∈ J) : f.1.1 i = g.1 i := by
            obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hi
            have h₁ : p f.1.1 z = p g.1 z :=
              congrArg (fun x : Fin m × Fin q => x.1) (same f z)
            have h₂ : f.1.1 (p f.1.1 z) = g.1 (p g.1 z) :=
              congrArg (fun x : Fin m × Fin q => x.2) (same f z)
            simpa only [h₁] using h₂
          have hi : Function.Injective (fun f : Z => f.1.1) := by
            intro x y hxy
            exact Subtype.ext (Subtype.ext hxy)
          have H := restrictCount (fun f : Z => f.1.1) hi J
            (fun x y i hiJ => (fixed x hiJ).trans (fixed y hiJ).symm)
          simpa only [hJ] using H
        have H := count (α := Y) (β := Fin r → ↥B) b (q ^ (m - 2 * r)) hb
        have hB : B.card ≤ D := small f₀
        calc
          Fintype.card Y ≤ B.card ^ r * q ^ (m - 2 * r) := by
            simpa only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] using H
          _ ≤ D ^ r * q ^ (m - 2 * r) :=
            Nat.mul_le_mul_right _ (pow_le_pow_left₀ (Nat.zero_le _) hB r)
      have H₀ := count (α := Fin m → Fin q) (β := Fin r → Fin m × Fin q)
        a (D ^ r * q ^ (m - 2 * r)) bound
      have H : q ^ m ≤ (m * q) ^ r * (D ^ r * q ^ (m - 2 * r)) := by
        simpa only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin] using H₀
      exact (not_lt_of_ge H) (tooFew D q hq)
    have big (i : ℕ) (S : Finset (Fin n)) (hS : (m ^ 3) ^ i ≤ S.card) :
        ∃ C ⊆ S, C.card = r * i ∧ G.IsClique (C : Set _) := by
      induction i generalizing S with
      | zero =>
        refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
        intro x hx
        simp at hx
      | succ i ih =>
        obtain ⟨A, hAS, hAr, hA, hB⟩ := step S _ (pow_pos hF i) (by
          simpa only [pow_succ' (m ^ 3) i] using hS)
        obtain ⟨C, hCB, hCr, hC⟩ := ih (nbr S A) hB
        have cross {a b} (ha : a ∈ A) (hb : b ∈ C) : G.Adj a b :=
          (Finset.mem_filter.mp (hCB hb)).2 a ha
        have hd : Disjoint A C := by
          refine Finset.disjoint_left.mpr ?_
          intro x ha hc
          simpa using cross ha hc
        refine ⟨A ∪ C, ?_, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_union.mp hx with ha | hc
          · exact hAS ha
          · exact (Finset.mem_filter.mp (hCB hc)).1
        · rw [Finset.card_union_of_disjoint hd, hAr, hCr, Nat.mul_succ, Nat.add_comm r (r * i)]
        · intro a ha b hb hab
          rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
          · exact hA ha hb hab
          · exact cross ha hb
          · exact (cross hb ha).symm
          · exact hC ha hb hab
    have pack (j : ℕ) (S : Finset (Fin n)) (hS : j * (m ^ 3) ^ t ≤ S.card) :
        ∃ U ⊆ S, U.card = j * (r * t) ∧
          ∀ I : Finset (Fin n), I ⊆ U → G.IsIndepSet (I : Set _) → I.card ≤ j := by
      induction j generalizing S with
      | zero =>
        refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
        intro I hI _
        simpa using Finset.card_le_card hI
      | succ j ih =>
        rw [Nat.succ_mul] at hS
        obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (show (m ^ 3) ^ t ≤ S.card by omega)
        obtain ⟨C, hCT, hCc, hC⟩ := big t T hT.ge
        obtain ⟨U, hUR, hUc, hU⟩ := ih (S \ T) (by
          rw [Finset.card_sdiff_of_subset hTS, hT]
          omega)
        have hd : Disjoint U C := by
          refine Finset.disjoint_left.mpr ?_
          intro x hu hc
          exact (Finset.mem_sdiff.mp (hUR hu)).2 (hCT hc)
        refine ⟨U ∪ C, ?_, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_union.mp hx with hu | hc
          · exact (Finset.mem_sdiff.mp (hUR hu)).1
          · exact hTS (hCT hc)
        · rw [Finset.card_union_of_disjoint hd, hUc, hCc, Nat.succ_mul]
        · intro I hIU hI
          have hs : I \ C ⊆ U := by
            intro x hx
            obtain ⟨hi, hc⟩ := Finset.mem_sdiff.mp hx
            exact (Finset.mem_union.mp (hIU hi)).resolve_right hc
          have hi : G.IsIndepSet (↑(I \ C) : Set (Fin n)) := by
            intro x hx y hy hxy
            exact hI (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hxy
          have h₁ := hU (I \ C) hs hi
          have h₂ : (I ∩ C).card ≤ 1 := by
            apply Finset.card_le_one.mpr
            intro x hx y hy
            by_contra hxy
            have hadj := hC (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2 hxy
            have hind := hI (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1
            simpa [SimpleGraph.compl_adj, hxy, hadj] using hind
          have hcover : I ⊆ (I \ C) ∪ (I ∩ C) := by
            intro x hx
            by_cases hc : x ∈ C <;> simp [hx, hc]
          have hcard := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
          exact hcard.trans (Nat.add_le_add h₁ h₂)
    obtain ⟨U, -, hUc, hUi⟩ := pack r Finset.univ (by
      simpa only [Finset.card_univ, Fintype.card_fin] using cap)
    obtain ⟨I, hIU, hIk, hI⟩ := (h U (hUc.trans hmt)).2
    exact hrk.not_ge (hIk.trans (hUi I hIU hI))
  refine ⟨1 / 288, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop ⌈Real.exp (4096 + Real.exp 1)⌉₊] with n hn
  let L := Real.log (n : ℝ)
  let l := Real.log L
  have he : Real.exp (4096 + Real.exp 1) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hlarge : 4096 + Real.exp 1 ≤ L := by
    simpa only [L, Real.log_exp] using Real.log_le_log (Real.exp_pos _) he
  have hL : 4096 ≤ L := by linarith only [hlarge, Real.exp_pos 1]
  have hLp : 0 < L := by linarith only [hL]
  have hl : 1 ≤ l := by
    simpa only [l, Real.log_exp] using
      Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ L by linarith only [hlarge])
  have hlp : 0 < l := by linarith only [hl]
  have hlb : 32 * l ≤ L := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < L / 64 by positivity)
    rw [Real.log_div (ne_of_gt hLp) (by norm_num)] at hh
    change 32 * Real.log L ≤ L
    linarith only [hh, hL, Real.log_le_sub_one_of_pos (by norm_num : 0 < (64 : ℝ))]
  let r := ⌊L / 2⌋₊
  let t := ⌊L / (32 * l)⌋₊ + 1
  let m := r * r * t
  have hr₁ : L / 3 ≤ (r : ℝ) := by
    have hh : L / 2 < (r : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hh, hL]
  have hr₂ : (r : ℝ) ≤ L / 2 := Nat.floor_le (by positivity)
  have hr : 2 ≤ r := by exact_mod_cast (show (2 : ℝ) ≤ r by linarith only [hr₁, hL])
  have ht : 1 ≤ t := Nat.succ_pos _
  have ht₁ : L / (32 * l) ≤ (t : ℝ) := by
    simpa only [t, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (L / (32 * l))).le
  have ht₂ : (t : ℝ) * (16 * l) ≤ L := by
    have hh := (le_div_iff₀ (show 0 < 32 * l by positivity)).mp
      (Nat.floor_le (show 0 ≤ L / (32 * l) by positivity))
    simp only [t, Nat.cast_add, Nat.cast_one]
    nlinarith only [hh, hlb]
  have hK : 2 * r ≤ ⌈L⌉₊ := by
    exact_mod_cast (show (2 : ℝ) * r ≤ (⌈L⌉₊ : ℝ) by linarith only [hr₂, Nat.le_ceil L])
  have hm : 2 * r ≤ m := calc
    2 * r ≤ r * r := Nat.mul_le_mul_right r hr
    _ ≤ r * r * t := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (r * r) ht
  have hlo : (1 / 288 : ℝ) * L ^ 3 / l ≤ (m : ℝ) := calc
    _ = (L / 3) * (L / 3) * (L / (32 * l)) := by field_simp [ne_of_gt hlp] <;> ring
    _ ≤ (r : ℝ) * r * t :=
      mul_le_mul (mul_le_mul hr₁ hr₁ (by positivity) (by positivity)) ht₁
        (by positivity) (by positivity)
    _ = (m : ℝ) := by simp [m]
  have htL : (t : ℝ) ≤ L := by
    nlinarith only [ht₂, mul_nonneg (show (0 : ℝ) ≤ t by positivity)
      (show 0 ≤ 16 * l - 1 by linarith only [hl])]
  have hrL : (r : ℝ) ≤ L := by linarith only [hr₂, hLp]
  have hhi : (m : ℝ) ≤ L ^ 3 := calc
    _ = (r : ℝ) * r * t := by simp [m]
    _ ≤ L * L * L :=
      mul_le_mul (mul_le_mul hrL hrL (by positivity) hLp.le) htL (by positivity) (by positivity)
    _ = _ := by ring
  have h9 : (m : ℝ) ^ 3 ≤ L ^ 9 := calc
    _ ≤ (L ^ 3) ^ 3 := pow_le_pow_left₀ (by positivity) hhi _
    _ = _ := (pow_mul L 3 3).symm
  have cap : r * (m ^ 3) ^ t ≤ n := by
    have hh : (r : ℝ) * ((m : ℝ) ^ 3) ^ t ≤ (n : ℝ) := calc
      _ ≤ L * (L ^ 9) ^ t :=
        mul_le_mul hrL (pow_le_pow_left₀ (by positivity) h9 _) (by positivity) hLp.le
      _ = Real.exp (l + (t : ℝ) * (((9 : ℕ) : ℝ) * l)) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
          show Real.exp l = L from Real.exp_log hLp]
      _ ≤ Real.exp L := Real.exp_le_exp.mpr (by
        change l + (t : ℝ) * (9 * l) ≤ L
        nlinarith only [ht₂, hlb, hLp])
      _ = n := Real.exp_log (lt_of_lt_of_le (Real.exp_pos _) he)
    exact_mod_cast hh
  rintro ⟨G, hG⟩
  have h : IsLocallyRamsey G m ⌈L⌉₊ := hG.mono (by
    exact_mod_cast (Nat.floor_le (show 0 ≤ (1 / 288 : ℝ) * L ^ 3 / l by positivity)).trans hlo)
  exact obstruction (r := r) (m := m) (t := t) (k := ⌈L⌉₊) G hr hm hK
    (Nat.mul_assoc r r t).symm cap h

end Erdos805
