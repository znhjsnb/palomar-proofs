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
# Erdős Problem 1022

*References:*
- [erdosproblems.com/1022](https://www.erdosproblems.com/1022)
- [Er71] Erdős, P., *Some unsolved problems in graph theory and combinatorial analysis*.
  Combinatorial Mathematics and its Applications (Proc. Conf., Oxford, 1969) (1971), 97-109.
- [Lo68] Lovász, L., *On covering of graphs*. Theory of Graphs (Proc. Colloq., Tihany, 1966)
  (1968), 231-236.
- [Wo13b] Wood, D. R., *Hypergraph colouring and degeneracy*. arXiv:1310.2972 (2013).
-/

@[expose] public section


namespace Finset

/-- A family `F` of finite sets has **property B** (equivalently, chromatic number `2`) if there
is a `2`-colouring of the ground set under which no member of `F` is monochromatic. -/
def HasPropertyB {α : Type*} (F : Finset (Finset α)) : Prop :=
  ∃ f : α → Fin 2, ∀ A ∈ F, ∃ x ∈ A, ∃ y ∈ A, f x ≠ f y

/-- The edges induced on a vertex set. -/
def hypergraphInduce {V : Type*} [DecidableEq V]
    (H : Finset (Finset V)) (S : Finset V) : Finset (Finset V) :=
  H.filter (· ⊆ S)

end Finset

namespace Erdos1022

/-- `SparseImpliesPropertyB t c` asserts that every finite family `F` of finite sets, all of
size at least `t`, such that for every nonempty finite set `X` there are `< c * |X|` many
`A ∈ F` with `A ⊆ X`, has property B. -/

def SparseImpliesPropertyB (t : ℕ) (c : ℝ) : Prop :=
  ∀ F : Finset (Finset ℕ), (∀ A ∈ F, t ≤ A.card) →
    (∀ X : Finset ℕ, X.Nonempty → ((F.hypergraphInduce X).card : ℝ) < c * (X.card : ℝ)) →
    F.HasPropertyB

/--
This is false, and $c_t<2$ for all $t$: a counterexample is provided by Wood [Wo13b], who
constructs, for any $r\geq 2$, a triangle-free $2$-degenerate $r$-uniform hypergraph with
chromatic number $3$. A similar counterexample was found independently by KoishiChan in the
comments.
-/
theorem erdos_1022.variants.lt_two :
    ∀ (t : ℕ) (c : ℝ), SparseImpliesPropertyB t c → c < 2 := by
  classical
  have coloring {F : Finset (Finset ℕ)} (h : F.HasPropertyB) :
      ∃ R : Set ℕ, ∀ A ∈ F, (∃ x ∈ A, x ∈ R) ∧ ¬ (∀ x ∈ A, x ∈ R) := by
    obtain ⟨B, hB⟩ := h
    letI : Membership ℕ (ℕ → Bool) := ⟨fun f x => f x = true⟩
    letI : Membership ℕ (ℕ → Fin 2) := ⟨fun f x => f x = 0⟩
    have mb (f : ℕ → Bool) (x : ℕ) : x ∈ f ↔ f x = true := Iff.rfl
    have mf (f : ℕ → Fin 2) (x : ℕ) : x ∈ f ↔ f x = 0 := Iff.rfl
    have sub (s u : Finset ℕ) : s ⊆ u ↔ ∀ x ∈ s, x ∈ u := Iff.rfl
    refine ⟨{x | x ∈ B}, fun A hA => ?_⟩
    simp [mb, mf, sub, Set.subset_def, Finset.Nonempty, Set.Nonempty,
      Finset.disjoint_left, Set.disjoint_left, Finset.ext_iff, Set.ext_iff] at hB ⊢
    constructor <;> by_contra! hn <;> grind
  intro t c hs
  by_contra! hc
  let d (v : ℕ) := (Encodable.decode v : Option (Finset ℕ × ℕ)).getD (∅, 0)
  have hd (A : Finset ℕ) (i : ℕ) : d (Encodable.encode (A, i)) = (A, i) := by
    simp only [d, Encodable.encodek, Option.getD]
  let e (A : Finset ℕ) : ℕ ↪ ℕ :=
    ⟨fun i => Encodable.encode (A, i), by
      intro i j h
      have hp : (A, i) = (A, j) :=
        (hd A i).symm.trans ((congrArg d h).trans (hd A j))
      exact congrArg Prod.snd hp⟩
  let K (A : Finset ℕ) := (Finset.range (t + 2 + A.card)).map (e A) \ A
  have large (A : Finset ℕ) : t + 2 ≤ (K A).card := by
    have h : (Finset.range (t + 2 + A.card)).map (e A) ⊆ K A ∪ A := by
      intro x hx
      by_cases ha : x ∈ A
      · exact Finset.mem_union_right _ ha
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, ha⟩)
    have hcard := (Finset.card_le_card h).trans (Finset.card_union_le (K A) A)
    simp only [Finset.card_map, Finset.card_range] at hcard
    omega
  have parent {A : Finset ℕ} {v : ℕ} (hv : v ∈ K A) : (d v).1 = A ∧ v ∉ A := by
    obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hm
    exact ⟨congrArg Prod.fst (hd A i), hn⟩
  let L : ℕ → Finset (Finset ℕ) :=
    Nat.rec (motive := fun _ => Finset (Finset ℕ)) {∅}
      (fun _ U => U.biUnion fun A => (K A).image (fun v => insert v A))
  let U := (Finset.range (t + 1)).biUnion L
  let F := (U.image K ∪ L (t + 1)).filter fun A => t ≤ A.card
  have hB : F.HasPropertyB := by
    apply hs F (fun _ h => (Finset.mem_filter.mp h).2)
    rintro X ⟨m, hm⟩
    let G := (X.erase m).image fun v => K (d v).1
    let H := X.image fun v => insert v (d v).1
    have sub : F.hypergraphInduce X ⊆ G ∪ H := by
      intro A hA
      obtain ⟨ha, hAX⟩ : A ∈ F ∧ A ⊆ X := by
        simpa [Finset.hypergraphInduce, and_comm] using hA
      rcases Finset.mem_union.mp (Finset.mem_filter.mp ha).1 with hk | hp
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hk
        obtain ⟨v, hv, hne⟩ : ∃ v ∈ K p, v ≠ m := by
          by_contra! he
          have hsub : K p ⊆ ({m} : Finset ℕ) := by
            intro x hx
            exact Finset.mem_singleton.mpr (he x hx)
          have hle := Finset.card_le_card hsub
          simp only [Finset.card_singleton] at hle
          have hsize := large p
          omega
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨v, Finset.mem_erase.mpr ⟨hne, hAX hv⟩, by simp [(parent hv).1]⟩)
      · change A ∈ (L t).biUnion (fun p => (K p).image (fun v => insert v p)) at hp
        obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨v, hAX (Finset.mem_insert_self v p), by simp [(parent hv).1]⟩)
    have hlt : (F.hypergraphInduce X).card < 2 * X.card := calc
      (F.hypergraphInduce X).card ≤ G.card + H.card :=
        (Finset.card_le_card sub).trans (Finset.card_union_le G H)
      _ ≤ (X.erase m).card + X.card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ < 2 * X.card := by
        have herase := Finset.card_erase_add_one hm
        omega
    calc
      ((F.hypergraphInduce X).card : ℝ) < 2 * (X.card : ℝ) := by exact_mod_cast hlt
      _ ≤ c * (X.card : ℝ) := mul_le_mul_of_nonneg_right hc (by positivity)
  obtain ⟨R, hR⟩ := coloring hB
  have walk (n : ℕ) : n ≤ t + 1 → ∃ A ∈ L n, A.card = n ∧ ∀ x ∈ A, x ∈ R := by
    induction n with
    | zero => exact fun _ => ⟨∅, by simp [L], rfl, by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨A, ha, hcard, hr⟩ := ih (by omega)
      have hu : A ∈ U :=
        Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (by omega), ha⟩
      have hk : K A ∈ F := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem K hu), ?_⟩
        change t ≤ (K A).card
        have hsize := large A
        omega
      obtain ⟨v, hv, hrv⟩ := (hR (K A) hk).1
      refine ⟨insert v A, ?_, ?_, ?_⟩
      · change insert v A ∈ (L n).biUnion (fun p => (K p).image (fun w => insert w p))
        exact Finset.mem_biUnion.mpr
          ⟨A, ha, Finset.mem_image_of_mem (fun w => insert w A) hv⟩
      · simp [(parent hv).2, hcard]
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxA
        · exact hrv
        · exact hr x hxA
  obtain ⟨A, ha, hcard, hr⟩ := walk (t + 1) le_rfl
  have hAF : A ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ ha, ?_⟩
    change t ≤ A.card
    omega
  exact (hR A hAF).2 hr

end Erdos1022
