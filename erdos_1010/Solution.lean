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
# Erdős Problem 1010

*References:*
- [erdosproblems.com/1010](https://www.erdosproblems.com/1010)
- [Er62d] Erdős, P., *On a theorem of Rademacher-Turán*. Illinois J. Math. (1962), 122-127.
- [LoSi76] Lovász, L. and Simonovits, Miklós, *On the number of complete subgraphs of a graph*.
  (1976), 431-441.
- [NiKh81] Nikiforov, V. S. and Khadzhiivanov, N. G., *Solution of the problem of P. Erdős on the
  number of triangles in graphs with $n$ vertices and $[n^2/4]+l$ edges*. C. R. Acad. Bulgare
  Sci. (1981), 969-970.
-/

@[expose] public section

open SimpleGraph

namespace Erdos1010

open scoped Classical in
/--
Erdős [Er62d] proved that every graph on $n$ vertices with $\lfloor n^2/4\rfloor+t$ edges contains
at least $t\lfloor n/2\rfloor$ triangles, for all $t<cn$, for some constant $c>0$.
-/
theorem erdos_1010.variants.erdos : ∃ c : ℝ, 0 < c ∧ ∀ n t : ℕ, t < c * n →
    ∀ G : SimpleGraph (Fin n), G.edgeFinset.card = n ^ 2 / 4 + t →
      t * (n / 2) ≤ (G.cliqueFinset 3).card := by
  classical
  refine ⟨(1 / 6 : ℝ), by norm_num, ?_⟩
  intro n t ht G he
  by_cases hz : t = 0
  · simp [hz]
  by_contra! hlt
  let k := n / 2
  let e : ℤ := G.edgeFinset.card
  let K := G.cliqueFinset 3
  have hlt' : (K.card : ℤ) < (t : ℤ) * k := by exact_mod_cast hlt
  have ht6 : (6 : ℤ) * t ≤ n := by
    have h : (6 : ℝ) * t < n := by linarith only [ht]
    exact_mod_cast h.le
  have he4 : (n : ℤ) ^ 2 ≤ 4 * e := by
    have h : n ^ 2 ≤ 4 * G.edgeFinset.card := by rw [he]; omega
    dsimp only [e]
    exact_mod_cast h
  have hk₀ : 2 * (k : ℤ) ≤ n := by dsimp only [k]; omega
  have hk₁ : (n : ℤ) ≤ 2 * k + 1 := by dsimp only [k]; omega
  have base : n ^ 2 / 4 = k * (n - k) := by
    have hp : n = 2 * k ∨ n = 2 * k + 1 := by dsimp only [k]; omega
    rcases hp with h | h
    · have hs : n ^ 2 = 4 * (k * k) := by rw [h]; ring
      rw [show n - k = k by omega, hs] <;> omega
    · have hs : n ^ 2 = 4 * (k * (k + 1)) + 1 := by rw [h]; ring
      rw [show n - k = k + 1 by omega, hs] <;> omega
  have heb : e = (k : ℤ) * ((n : ℤ) - k) + t := by
    have hk : k ≤ n := by dsimp only [k]; omega
    dsimp only [e]
    rw [← Nat.cast_sub hk]
    exact_mod_cast he.trans (congrArg (fun z : ℕ => z + t) base)
  have gap (a b : ℤ) (hab : a + b = n) :
      (k : ℤ) - a ≤ (k : ℤ) * ((n : ℤ) - k) - a * b := by
    have h : 0 ≤ (a - k) * (a + k + 1 - n) := by
      by_cases ha : (k : ℤ) ≤ a
      · exact mul_nonneg (by omega) (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    rw [show b = (n : ℤ) - a by omega]
    nlinarith only [h]
  let U : Finset (Fin n) := Finset.univ
  let A (i j : Fin n) : ℤ := if G.Adj i j then 1 else 0
  let d (i : Fin n) := ∑ j, A i j
  let N (i : Fin n) := U.filter (G.Adj i)
  let E (X Y : Finset (Fin n)) := ∑ i ∈ X, ∑ j ∈ Y, A i j
  let F (i j l : Fin n) := A i j * A i l * A j l
  let T (X Y Z : Finset (Fin n)) := ∑ i ∈ X, ∑ j ∈ Y, ∑ l ∈ Z, F i j l
  have sym (i j : Fin n) : A i j = A j i := by
    by_cases h : G.Adj i j
    · simp only [A, if_pos h, if_pos (G.adj_symm h)]
    · have hj : ¬ G.Adj j i := fun hji => h (G.adj_symm hji)
      simp only [A, if_neg h, if_neg hj]
  have bits (i j : Fin n) : A i j = 0 ∨ A i j = 1 := by
    by_cases h : G.Adj i j <;> simp [A, h]
  have A₀ (i j : Fin n) : 0 ≤ A i j := by rcases bits i j with h | h <;> simp [h]
  have A₁ (i j : Fin n) : A i j ≤ 1 := by rcases bits i j with h | h <;> simp [h]
  have count {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
      (∑ i ∈ s, if p i then (1 : ℤ) else 0) = ((s.filter p).card : ℤ) := by
    rw [← Finset.sum_filter] <;> simp [nsmul_eq_mul]
  have deg (i : Fin n) : d i = (G.degree i : ℤ) := by
    have hi : N i = G.neighborFinset i := by ext j; simp [N, U]
    calc
      d i = ((N i).card : ℤ) := count U (G.Adj i)
      _ = (G.degree i : ℤ) := by
        rw [hi] <;> exact_mod_cast G.card_neighborFinset_eq_degree i
  have hd : ∑ i, d i = 2 * e := by
    simp only [deg, e, ← Nat.cast_sum]
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have esym (X Y : Finset (Fin n)) : E X Y = E Y X := by
    dsimp only [E]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => sym i j
  have eadd (X Y : Finset (Fin n)) : E X Y + E X Yᶜ = E X U := by
    dsimp only [E]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_add_sum_compl _ _
  have ecut (X : Finset (Fin n)) : E X X + E Xᶜ Xᶜ + 2 * E X Xᶜ = 2 * e := by
    linarith only [eadd X X, eadd Xᶜ X, eadd U X, esym U X, esym U Xᶜ,
      esym Xᶜ X, show E U U = 2 * e from hd]
  have ane {i j : Fin n} (h : G.Adj i j) : i ≠ j := by
    rintro rfl
    simp at h
  have triangle {i j l : Fin n} (h : G.Adj i j) (g : G.Adj i l) (f : G.Adj j l) :
      ({i, j, l} : Finset (Fin n)) ∈ K := by
    apply SimpleGraph.mem_cliqueFinset_iff.mpr
    refine ⟨?_, by simp [ane h, ane g, ane f]⟩
    intro v hv w hw hvw
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hv hw
    rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
    · exact (hvw rfl).elim
    · exact h
    · exact g
    · exact G.adj_symm h
    · exact (hvw rfl).elim
    · exact f
    · exact G.adj_symm g
    · exact G.adj_symm f
    · exact (hvw rfl).elim
  let mark (C : Finset (Fin n)) (i j : Fin n) : ℤ :=
    if i ∈ C ∧ j ∈ C ∧ i ≠ j then 1 else 0
  have row (i j : Fin n) : ∑ l, F i j l ≤ ∑ C ∈ K, mark C i j := by
    by_cases h : G.Adj i j
    · let L := U.filter (fun l => G.Adj i l ∧ G.Adj j l)
      let D := K.filter (fun C => i ∈ C ∧ j ∈ C ∧ i ≠ j)
      have hinj : L.card ≤ D.card := by
        apply Finset.card_le_card_of_injOn (fun l => ({i, j, l} : Finset (Fin n)))
        · intro l hl
          have hh : G.Adj i l ∧ G.Adj j l := (Finset.mem_filter.mp hl).2
          exact Finset.mem_filter.mpr ⟨triangle h hh.1 hh.2, by simp [ane h]⟩
        · intro l hl z _ heq
          have hh : G.Adj i l ∧ G.Adj j l := (Finset.mem_filter.mp hl).2
          change ({i, j, l} : Finset (Fin n)) = {i, j, z} at heq
          have hm : l ∈ ({i, j, l} : Finset (Fin n)) := by simp
          rw [heq] at hm
          simpa only [Finset.mem_insert, Finset.mem_singleton, Ne.symm (ane hh.1),
            Ne.symm (ane hh.2), false_or] using hm
      calc
        (∑ l : Fin n, F i j l) =
            ∑ l : Fin n, if G.Adj i l ∧ G.Adj j l then (1 : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun l _ => ?_
          by_cases g : G.Adj i l <;> by_cases f : G.Adj j l <;> simp [F, A, h, g, f]
        _ = (L.card : ℤ) := count U _
        _ ≤ (D.card : ℤ) := by exact_mod_cast hinj
        _ = ∑ C ∈ K, mark C i j := (count K (fun C => i ∈ C ∧ j ∈ C ∧ i ≠ j)).symm
    · have hzero : (∑ l : Fin n, F i j l) = 0 := by simp [F, A, h]
      rw [hzero]
      refine Finset.sum_nonneg fun C _ => ?_
      dsimp only [mark]
      split <;> norm_num
  have marks (C : Finset (Fin n)) (hC : C ∈ K) : (∑ i, ∑ j, mark C i j) = 6 := by
    have hc : C.card = 3 := (SimpleGraph.mem_cliqueFinset_iff.mp hC).2
    have hr (i : Fin n) : (∑ j, mark C i j) = if i ∈ C then 2 else 0 := by
      by_cases hi : i ∈ C
      · have hf : U.filter (fun j => j ∈ C ∧ i ≠ j) = C.erase i := by
          ext j; simp [U, and_comm, ne_comm]
        simp only [mark, hi, true_and, if_true]
        rw [count, hf, Finset.card_erase_of_mem hi, hc] <;> norm_num
      · simp [mark, hi]
    have hf : U.filter (fun i => i ∈ C) = C := by ext i; simp [U]
    simp_rw [hr]
    rw [← Finset.sum_filter, hf]
    norm_num [hc, nsmul_eq_mul]
  have tall : T U U U ≤ 6 * (K.card : ℤ) := calc
    T U U U ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ C ∈ K, mark C i j :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => row i j
    _ = ∑ i : Fin n, ∑ C ∈ K, ∑ j : Fin n, mark C i j :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ C ∈ K, ∑ i : Fin n, ∑ j : Fin n, mark C i j := Finset.sum_comm
    _ = ∑ _C ∈ K, (6 : ℤ) := Finset.sum_congr rfl marks
    _ = 6 * (K.card : ℤ) := by simp only [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have dsq : (n : ℤ) * e ≤ ∑ i, d i ^ 2 := by
    have h (i : Fin n) : 4 * (n : ℤ) * d i - (n : ℤ) ^ 2 ≤ 4 * d i ^ 2 := by
      nlinarith only [sq_nonneg (2 * d i - (n : ℤ))]
    have hs := Finset.sum_le_sum (s := U) (fun i _ => h i)
    simp only [U, Finset.sum_sub_distrib, ← Finset.mul_sum, hd, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    nlinarith only [hs, mul_nonneg (show (0 : ℤ) ≤ n by positivity) (sub_nonneg.mpr he4)]
  have nsum (x : Fin n) (g : Fin n → ℤ) : ∑ i ∈ N x, g i = ∑ i, A x i * g i := by
    simp [N, U, Finset.sum_filter, A, ite_mul]
  have wt (x : Fin n) : E (N x) (N x) = ∑ i, ∑ j, F x i j := by
    simp only [E, nsum, Finset.mul_sum, F, mul_assoc]
  have d₂ : (∑ x, ∑ i ∈ N x, d i) = ∑ i, d i ^ 2 := by
    simp only [nsum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : (∑ x, A x i) = d i := Finset.sum_congr rfl fun j _ => sym j i
    rw [← Finset.sum_mul, h, pow_two]
  let I (X : Finset (Fin n)) := E X X + E Xᶜ Xᶜ
  have eqI (x : Fin n) : I (N x) =
      2 * e - 2 * (∑ i ∈ N x, d i) + 2 * (∑ i, ∑ j, F x i j) := by
    have h : E (N x) (N x) + E (N x) (N x)ᶜ = ∑ i ∈ N x, d i := eadd (N x) (N x)
    dsimp only [I]
    linarith only [h, ecut (N x), wt x]
  have avg : ∑ x, I (N x) ≤ 2 * T U U U := calc
    (∑ x, I (N x)) = (n : ℤ) * (2 * e) - 2 * (∑ i, d i ^ 2) + 2 * T U U U := by
      simp only [eqI, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, d₂, T, U] <;> ring
    _ ≤ 2 * T U U U := by linarith only [dsq]
  obtain ⟨x, hx⟩ : ∃ x, I (N x) ≤ 2 * (k : ℤ) := by
    by_contra! h
    have hs := Finset.sum_le_sum (s := U) (fun x _ => (h x).le)
    have hh : (n : ℤ) * (2 * (k : ℤ)) ≤ ∑ x, I (N x) := by
      simpa only [U, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hs
    nlinarith only [hh, avg, tall, hlt', mul_nonneg (sub_nonneg.mpr ht6)
      (show 0 ≤ (k : ℤ) by positivity)]
  let S := N x
  let B := Sᶜ
  have cyc (X Y Z : Finset (Fin n)) : T X Y Z = T Y Z X := by
    dsimp only [T]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    dsimp only [F]
    rw [sym j i, sym l i]
    ring
  have split₁ (Y Z : Finset (Fin n)) : T U Y Z = T S Y Z + T B Y Z :=
    (Finset.sum_add_sum_compl _ _).symm
  have split₂ (X Z : Finset (Fin n)) : T X U Z = T X S Z + T X B Z := by
    rw [cyc X U Z, split₁, ← cyc X S Z, ← cyc X B Z]
  have split₃ (X Y : Finset (Fin n)) : T X Y U = T X Y S + T X Y B := by
    rw [cyc X Y U, split₂, ← cyc X Y S, ← cyc X Y B]
  have posT (X Y Z : Finset (Fin n)) : 0 ≤ T X Y Z :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
      mul_nonneg (mul_nonneg (A₀ i j) (A₀ i l)) (A₀ j l)
  have mix : 3 * (T S S B + T B B S) ≤ T U U U := by
    simp only [split₁, split₂, split₃]
    linarith only [cyc B S S, cyc S B S, cyc S B B, cyc B S B, posT S S S, posT B B B]
  let miss (X Y : Finset (Fin n)) := (X.card : ℤ) * Y.card - E X Y
  have msum (X Y : Finset (Fin n)) :
      (∑ j ∈ Y, ∑ i ∈ X, (1 - A i j)) = miss X Y := by
    rw [Finset.sum_comm]
    simp [miss, E, Finset.sum_sub_distrib, nsmul_eq_mul]
  have bound (X Y : Finset (Fin n)) :
      E X X * ((Y.card : ℤ) - miss X Y) ≤ T X X Y := by
    dsimp only [E, T]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    have col (l : Fin n) : 1 - (∑ w ∈ X, (1 - A w l)) ≤ A i l * A j l := by
      have H (w : Fin n) (hw : w ∈ X) : 1 - A w l ≤ ∑ u ∈ X, (1 - A u l) :=
        Finset.single_le_sum (fun u _ => sub_nonneg.mpr (A₁ u l)) hw
      rcases bits i l with h | h <;> rcases bits j l with g | g <;>
        rw [h, g] <;> linarith only [H i hi, H j hj, h, g]
    have hp : (Y.card : ℤ) - miss X Y ≤ ∑ l ∈ Y, A i l * A j l := calc
      (Y.card : ℤ) - miss X Y =
          (∑ _l ∈ Y, (1 : ℤ)) - ∑ l ∈ Y, ∑ w ∈ X, (1 - A w l) := by
        rw [msum] <;> simp [nsmul_eq_mul]
      _ = ∑ l ∈ Y, (1 - ∑ w ∈ X, (1 - A w l)) := by rw [← Finset.sum_sub_distrib]
      _ ≤ ∑ l ∈ Y, A i l * A j l := Finset.sum_le_sum fun l _ => col l
    calc
      A i j * ((Y.card : ℤ) - miss X Y) ≤ A i j * (∑ l ∈ Y, A i l * A j l) :=
        mul_le_mul_of_nonneg_left hp (A₀ i j)
      _ = ∑ l ∈ Y, F i j l := by simp only [Finset.mul_sum, F, mul_assoc]
  let r := e - E S B
  have hr : E S S + E B B = 2 * r := by
    dsimp only [r, B]
    linarith only [ecut S]
  have hrk : r ≤ k := by
    change E S S + E B B ≤ 2 * (k : ℤ) at hx
    linarith only [hr, hx]
  have bal : r = (k : ℤ) * ((n : ℤ) - k) + t - (S.card : ℤ) * B.card + miss S B := by
    dsimp only [r, miss]
    rw [heb]
    ring
  have hc : (S.card : ℤ) + B.card = n := by
    simpa [B, nsmul_eq_mul] using Finset.sum_add_sum_compl S (fun _ => (1 : ℤ))
  have bs : (k : ℤ) - r + t ≤ (S.card : ℤ) - miss S B := by
    linarith only [bal, gap _ _ hc]
  have bb : (k : ℤ) - r + t ≤ (B.card : ℤ) - miss S B := by
    have h := gap (B.card : ℤ) (S.card : ℤ) (by linarith only [hc])
    nlinarith only [bal, h]
  have htr : (t : ℤ) ≤ r := by
    have hm : 0 ≤ miss S B := by
      rw [← msum]
      exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => sub_nonneg.mpr (A₁ i j)
    omega
  have flip : miss B S = miss S B := by
    dsimp only [miss]
    rw [esym B S, mul_comm (B.card : ℤ) (S.card : ℤ)]
  have posE (X : Finset (Fin n)) : 0 ≤ E X X :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => A₀ i j
  have hB := bound B S
  rw [flip] at hB
  have lower : 2 * r * ((k : ℤ) - r + t) ≤ T S S B + T B B S := by
    rw [← hr, add_mul]
    exact add_le_add ((mul_le_mul_of_nonneg_left bb (posE S)).trans (bound S B))
      ((mul_le_mul_of_nonneg_left bs (posE B)).trans hB)
  nlinarith only [lower, mix, tall, hlt', mul_nonneg (sub_nonneg.mpr htr) (sub_nonneg.mpr hrk)]

end Erdos1010
