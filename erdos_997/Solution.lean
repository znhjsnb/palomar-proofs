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
# Erdős Problem 997

*References:*
- [erdosproblems.com/997](https://www.erdosproblems.com/997)
- [APSSV26] B. Alexeev, M. Putterman, M. Sawhney, M. Sellke, and G. Valiant,
  [Short proofs in combinatorics and number theory](https://arxiv.org/abs/2603.29961).
  arXiv:2603.29961 (2026).
- [CLLW24] J. Champagne, T. Le, Y.-R. Liu, and T. D. Wooley, Well-distribution modulo one and the
  primes. arXiv:2406.19491 (2024).
- [Er64b] Erdős, P., Problems and results on diophantine approximations. Compositio Math. (1964),
  52-65.
- [Er85e] Erdős, P., Some problems and results in number theory. Number theory and combinatorics.
  Japan 1984 (Tokyo, Okayama and Kyoto, 1984) (1985), 65-87.
- [Hl55] Hlawka, Edmund, Zur formalen {T}heorie der {G}leichverteilung in kompakten {G}ruppen. Rend.
  Circ. Mat. Palermo (2) (1955), 33--47.
- [Mo26] P. Monticone, [Lean formalisation of Erdős problem 997](https://live.lean-lang.org/#project=mathlib-v4.28.0&url=https://gist.githubusercontent.com/pitmonticone/016f2ed66b4cd1c4c4b9998095170e60/raw/b7dfc05c525ae385b5835f89f1ada721443e4305/Erdos997.lean) (2026)
-/

@[expose] public section


/-- Say a sequence is lacunary if there exists some $\lambda > 1$ such that
$a_{n+1}/a_n > \lambda$ for all sufficiently large $n$. -/
def IsLacunary (n : ℕ → ℕ) : Prop :=
  ∃ c > (1 : ℝ), ∀ᶠ k in Filter.atTop, c * n k < n (k + 1)

lemma IsLacunary.eventually_lt {n : ℕ → ℕ} (hn : IsLacunary n) :
    ∀ᶠ k in Filter.atTop, n k < n (k + 1) := by
  obtain ⟨c, hc, h⟩ := hn
  obtain ⟨N, h⟩ := Filter.eventually_atTop.1 h
  refine Filter.eventually_atTop.2 ⟨N, fun b hb ↦ ?_⟩
  grw [hc] at h
  simpa using h _ hb

open Set

namespace Erdos997

/--
Call $x_1,x_2,\ldots \in (0,1)$ well-distributed if, for every $\epsilon>0$, if $k$ is
sufficiently large then, for all $n>0$ and intervals $I\subseteq [0,1]$,
$\lvert \# \{ n < m\leq n+k : x_m\in I\} - \lvert I\rvert k\rvert < \epsilon k.$

The notion of a well-distributed sequence was introduced by Hlawka and Petersen [Hl55].
-/

def IsWellDistributed (x : ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ k in Filter.atTop, ∀ n : ℕ,
  ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 →
    letI I := Ico a b
    let count := (Finset.Ioc n (n + k)).filter (fun m ↦ x m ∈ I)
    abs ((count.card : ℝ) - (b - a) * k) < ε * k

/--
Erdős proved that, if $n_k$ is a lacunary sequence, then the sequence $\{ \alpha n_k\}$ is not
well-distributed for almost all $\alpha$.
-/
theorem erdos_997.variants.lacunary (n : ℕ → ℕ) (h : IsLacunary n) :
    ∀ᵐ α, ¬ IsWellDistributed (fun k ↦ Int.fract (α * (n k : ℝ))) := by
  exact open Filter MeasureTheory Topology in by
    classical
    have hlt := h.eventually_lt
    obtain ⟨c, hc, hstep⟩ := h
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hstep.and hlt)
    let f (s : ℕ) : ℝ := n (N + 1 + s)
    have hsize (s : ℕ) : s < n (N + 1 + s) := by
      induction s with
      | zero => exact (Nat.zero_le _).trans_lt (hN N le_rfl).2
      | succ s ih => exact (Nat.succ_le_of_lt ih).trans_lt (hN (N + 1 + s) (by omega)).2
    have hf (s : ℕ) : (s : ℝ) < f s := by
      change (s : ℝ) < (n (N + 1 + s) : ℝ)
      exact_mod_cast hsize s
    have hfpos (s : ℕ) : 0 < f s := (Nat.cast_nonneg s).trans_lt (hf s)
    have hcpos : 0 < c := by linarith
    have grow (s k : ℕ) : c ^ k * f s ≤ f (s + k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left ih hcpos.le).trans (hN (N + 1 + (s + k)) (by omega)).1.le
    have decay : ∀ᶠ j : ℕ in atTop, (j : ℝ) / c ^ j < 1 / 8 := by
      simpa using (tendsto_pow_const_div_const_pow_of_one_lt 1 hc).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
    obtain ⟨d, hd, hdc⟩ := ((eventually_ge_atTop (1 : ℕ)).and decay).exists
    let D := 8 * d
    have hD : (8 : ℝ) ≤ D := by exact_mod_cast (show 8 ≤ 8 * d by omega)
    have hDpos : (0 : ℝ) < D := by linarith
    have hcast : (D : ℝ) = 8 * (d : ℝ) := by simp [D]
    have hDc : (D : ℝ) ≤ c ^ d := by
      rw [hcast]
      linarith [(div_lt_iff₀ (pow_pos hcpos d)).mp hdc]
    have gap (s : ℕ) : (D : ℝ) * f s ≤ f (s + d) :=
      (mul_le_mul_of_nonneg_right hDc (hfpos s).le).trans (grow s d)
    let W (s : ℕ) : Set ℝ := ⋃ z : ℤ,
      (fun x : ℝ => (x * f s - z) * D) ⁻¹' Ioo 0 4
    let U (l : ℕ) : Set ℝ := ⋃ s : ℕ, ⋂ j : Fin l, W (s + j.val * d)
    have hopen (l : ℕ) : IsOpen (U l) :=
      isOpen_iUnion fun s => isOpen_iInter_of_finite fun j =>
        isOpen_iUnion fun z => isOpen_Ioo.preimage (by fun_prop)
    have cover (l : ℕ) : ∃ (ι : Type) (_ : Fintype ι), ∀ s : ℕ, ∃ t : ι → ℝ,
        (∀ i, 0 ≤ t i ∧ t i * f s ≤ 2) ∧
        ∀ x : ℝ, ∃ i, ∀ j < l, x + t i ∈ W (s + j * d) := by
      induction l with
      | zero =>
        refine ⟨Unit, inferInstance, fun s => ⟨fun _ => 0, ?_, ?_⟩⟩
        · intro i
          norm_num
        · exact fun _ => ⟨(), fun j hj => (Nat.not_lt_zero j hj).elim⟩
      | succ l ih =>
        obtain ⟨ι, inst, ih⟩ := ih
        let _ : Fintype ι := inst
        refine ⟨Fin (D + 2) × ι, inferInstance, ?_⟩
        intro s
        obtain ⟨t, ht, hit⟩ := ih (s + d)
        let F := (D : ℝ) * f s
        have hF : 0 < F := mul_pos hDpos (hfpos s)
        have tail (i : ι) : t i * F ≤ 2 :=
          (mul_le_mul_of_nonneg_left (gap s) (ht i).1).trans (ht i).2
        let u (a : Fin (D + 2)) : ℝ := (a.val : ℝ) / F
        have hu (a : Fin (D + 2)) : u a * F = a.val := div_mul_cancel₀ _ hF.ne'
        refine ⟨fun p => u p.1 + t p.2, ?_, ?_⟩
        · rintro ⟨a, i⟩
          refine ⟨add_nonneg (div_nonneg (Nat.cast_nonneg _) hF.le) (ht i).1, ?_⟩
          have ha : (a.val : ℝ) ≤ (D : ℝ) + 1 := by
            exact_mod_cast (Nat.le_of_lt_succ a.isLt : a.val ≤ D + 1)
          have H : (u a + t i) * F ≤ 2 * (D : ℝ) := by
            rw [add_mul, hu]
            linarith [tail i]
          change (u a + t i) * f s ≤ 2
          exact (mul_le_mul_iff_left₀ hDpos).mp (by
            simpa only [F, mul_assoc, mul_comm, mul_left_comm] using H)
        · intro x
          let z : ℤ := ⌊x * f s⌋ + 1
          let v := ((z : ℝ) - x * f s) * D
          have h₀ : 0 ≤ (z : ℝ) - x * f s := by
            simp only [z, Int.cast_add, Int.cast_one]
            linarith [Int.lt_floor_add_one (x * f s)]
          have h₁ : (z : ℝ) - x * f s ≤ 1 := by
            simp only [z, Int.cast_add, Int.cast_one]
            linarith [Int.floor_le (x * f s)]
          have hv₀ : 0 ≤ v := mul_nonneg h₀ hDpos.le
          have hv₁ : v ≤ (D : ℝ) := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right h₁ hDpos.le
          let a := ⌊v⌋₊ + 1
          have ha : v < (a : ℝ) := by simpa [a] using Nat.lt_floor_add_one v
          have ha' : (a : ℝ) ≤ v + 1 := by
            simpa [a] using add_le_add_right (Nat.floor_le hv₀) (1 : ℝ)
          have haD : a ≤ D + 1 := by
            exact_mod_cast (show (a : ℝ) ≤ (D : ℝ) + 1 by linarith)
          let q : Fin (D + 2) := ⟨a, by omega⟩
          obtain ⟨i, hi⟩ := hit (x + u q)
          refine ⟨(q, i), ?_⟩
          intro j hj
          cases j with
          | zero =>
            simp only [Nat.zero_mul, Nat.add_zero]
            refine mem_iUnion.mpr ⟨z, ?_⟩
            change ((x + (u q + t i)) * f s - z) * D ∈ Ioo 0 4
            have H : ((x + (u q + t i)) * f s - z) * D = (a : ℝ) - v + t i * F := by
              have Hq : u q * F = (a : ℝ) := hu q
              dsimp only [F, v] at Hq ⊢
              linear_combination Hq
            rw [H]
            constructor <;> linarith [tail i, mul_nonneg (ht i).1 hF.le]
          | succ j =>
            simpa [Nat.succ_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, add_assoc]
              using hi j (by omega)
    have full (l R : ℕ) : ∀ᵐ x : ℝ, x ∈ Icc (-(R : ℝ)) R → x ∈ U l := by
      let K := (U l)ᶜ ∩ Icc (-(R : ℝ)) R
      let B := Icc (-(R : ℝ) - 1) ((R : ℝ) + 1)
      let V (m : ℕ) := (B \ K) ∩ ⋃ y ∈ K, Metric.ball y (1 / ((m : ℝ) + 1))
      have hK : IsClosed K := (hopen l).isClosed_compl.inter isClosed_Icc
      have hV (m : ℕ) : MeasurableSet (V m) :=
        (measurableSet_Icc.diff hK.measurableSet).inter
          (isOpen_iUnion fun y => isOpen_iUnion fun _ => Metric.isOpen_ball).measurableSet
      have anti : Antitone V := by
        intro i j hij x hx
        obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx.2
        refine ⟨hx.1, mem_iUnion₂.mpr ⟨y, hy, Metric.ball_subset_ball ?_ hxy⟩⟩
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
      have hempty : (⋂ m, V m) = ∅ := by
        refine le_antisymm ?_ (empty_subset _)
        intro x hx
        have hxV (m : ℕ) : x ∈ V m := mem_iInter.mp hx m
        apply (hxV 0).1.2
        rw [← hK.closure_eq, Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
        obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hxV m).2
        exact ⟨y, hy, by simpa only [dist_comm] using (Metric.mem_ball.mp hxy).trans hm⟩
      have fin₀ : volume (V 0) ≠ ⊤ :=
        ne_top_of_le_ne_top (show volume B ≠ ⊤ by simp [B, Real.volume_Icc])
          (measure_mono (show V 0 ⊆ B by intro x hx; exact hx.1.1))
      have fin : ∃ m, volume (V m) ≠ ⊤ := ⟨0, fin₀⟩
      have meas (m : ℕ) : NullMeasurableSet (V m) volume := (hV m).nullMeasurableSet
      have lim : Tendsto (fun m => volume (V m)) atTop (nhds (volume (⋂ m, V m))) := by
        apply tendsto_measure_iInter_atTop <;> assumption
      rw [hempty, measure_empty] at lim
      obtain ⟨ι, inst, C⟩ := cover l
      let _ : Fintype ι := inst
      have bound (m : ℕ) : volume K ≤ Finset.univ.sum (fun _ : ι => volume (V m)) := by
        let s := 2 * (m + 1)
        obtain ⟨t, ht, hit⟩ := C s
        have tiny (i : ι) : t i < 1 / ((m : ℝ) + 1) := by
          have hs : 2 * ((m : ℝ) + 1) < f s := by simpa [s] using hf s
          exact ((le_div_iff₀ (hfpos s)).mpr (ht i).2).trans_lt
            ((div_lt_div_iff₀ (hfpos s) (by positivity)).mpr (by linarith))
        have hr : 1 / ((m : ℝ) + 1) ≤ 1 :=
          (div_le_iff₀ (by positivity)).mpr (by linarith [show (0 : ℝ) ≤ m by positivity])
        have sub : K ⊆ ⋃ i : ι, (fun x : ℝ => t i + x) ⁻¹' V m := by
          intro x hx
          obtain ⟨i, hi⟩ := hit x
          have hu : x + t i ∈ U l :=
            mem_iUnion.mpr ⟨s, mem_iInter.mpr fun j => hi j.val j.isLt⟩
          refine mem_iUnion.mpr ⟨i, ?_⟩
          change t i + x ∈ V m
          rw [add_comm (t i) x]
          refine ⟨⟨⟨?_, ?_⟩, fun h => h.1 hu⟩, mem_iUnion₂.mpr ⟨x, hx, ?_⟩⟩
          · linarith [hx.2.1, (ht i).1]
          · linarith [hx.2.2, tiny i]
          · simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (ht i).1] using tiny i
        calc
          volume K ≤ volume (⋃ i : ι, (fun x : ℝ => t i + x) ⁻¹' V m) := measure_mono sub
          _ ≤ tsum (fun i : ι => volume ((fun x : ℝ => t i + x) ⁻¹' V m)) := measure_iUnion_le _
          _ = _ := by
            rw [tsum_fintype]
            exact Finset.sum_congr rfl fun i _ =>
              (measurePreserving_add_left volume (t i)).measure_preimage (meas m)
      have limSum (A : Finset ι) :
          Tendsto (fun m => A.sum (fun _ => volume (V m))) atTop (nhds 0) := by
        induction A using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
        | @insert i A hi ih => simpa only [Finset.sum_insert hi, add_zero] using lim.add ih
      have hz : volume K = 0 := le_antisymm
        (le_of_tendsto_of_tendsto' tendsto_const_nhds (limSum Finset.univ) bound) (zero_le)
      have hev : ∀ᵐ x : ℝ, x ∉ K := by rw [ae_iff]; simpa using hz
      filter_upwards [hev] with x hx
      intro hxR
      by_contra hn
      exact hx ⟨hn, hxR⟩
    have hall : ∀ᵐ x : ℝ, ∀ l R : ℕ, x ∈ Icc (-(R : ℝ)) R → x ∈ U l :=
      ae_all_iff.mpr fun l => ae_all_iff.mpr fun R => full l R
    filter_upwards [hall] with α hα
    intro hw
    let b := 4 / (D : ℝ)
    have hb : 0 < b := div_pos (by norm_num) hDpos
    have hb1 : b ≤ 1 := (div_le_iff₀ hDpos).mpr (by linarith)
    have hbmul : 2 * (b * (d : ℝ)) = 1 := by
      have H : b * (D : ℝ) = 4 := div_mul_cancel₀ _ hDpos.ne'
      rw [hcast] at H
      nlinarith only [H]
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hw b hb)
    let L := K + 1
    obtain ⟨R, hR⟩ := exists_nat_gt |α|
    obtain ⟨s, hs⟩ := mem_iUnion.mp (hα L R ⟨(abs_lt.mp hR).1.le, (abs_lt.mp hR).2.le⟩)
    let p (j : ℕ) := N + 1 + (s + j * d)
    let cnt := (Finset.Ioc (N + s) (N + s + L * d)).filter
      (fun m => Int.fract (α * (n m : ℝ)) ∈ Ico 0 b)
    have hp (j : ℕ) (hj : j < L) : p j ∈ cnt := by
      obtain ⟨z, hz⟩ := mem_iUnion.mp (mem_iInter.mp hs (⟨j, hj⟩ : Fin L))
      change 0 < (α * f (s + j * d) - z) * D ∧ (α * f (s + j * d) - z) * D < 4 at hz
      have hlo : (z : ℝ) ≤ α * f (s + j * d) := sub_nonneg.mp
        ((mul_le_mul_iff_left₀ hDpos).mp (by
          simpa only [zero_mul, mul_zero, mul_comm] using hz.1.le))
      have hhi : α * f (s + j * d) - z < b := (lt_div_iff₀ hDpos).mpr hz.2
      have hfloor : ⌊α * f (s + j * d)⌋ = z :=
        Int.floor_eq_iff.mpr ⟨hlo, by linarith⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩
      · dsimp [p]; omega
      · have H := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hj)
        rw [Nat.succ_mul] at H
        dsimp [p]; omega
      · change 0 ≤ Int.fract (α * f (s + j * d)) ∧ Int.fract (α * f (s + j * d)) < b
        exact ⟨Int.fract_nonneg _, by simpa only [Int.fract, hfloor] using hhi⟩
    have mono : StrictMono p := strictMono_nat_of_lt_succ fun j => by
      dsimp [p]; rw [Nat.succ_mul]; omega
    have hcard : L ≤ cnt.card := calc
      L = ((Finset.range L).image p).card := by
        rw [Finset.card_image_of_injective _ mono.injective, Finset.card_range]
      _ ≤ cnt.card := Finset.card_le_card (by
        intro m hm
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
        exact hp j (Finset.mem_range.mp hj))
    have hk : K ≤ L * d :=
      (show K ≤ L by dsimp [L]; omega).trans (by simpa using Nat.mul_le_mul_left L hd)
    have H := hK (L * d) hk (N + s) 0 b le_rfl hb.le hb1
    change |(cnt.card : ℝ) - (b - 0) * ((L * d : ℕ) : ℝ)| < b * ((L * d : ℕ) : ℝ) at H
    simp only [sub_zero, Nat.cast_mul] at H
    have hlen : 2 * (b * ((L : ℝ) * d)) = L := by linear_combination (L : ℝ) * hbmul
    have hcount : (L : ℝ) ≤ cnt.card := by exact_mod_cast hcard
    linarith only [(abs_lt.mp H).2, hlen, hcount]

end Erdos997
