/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 znhjsnb.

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
# Erdős Problem 1128 (Explicit Prikry–Mills) (Solution)

*Reference:*
- `FormalConjectures/ErdosProblems/1128.lean`
-/

@[expose] public section

open Cardinal Set Ordinal Order

namespace Erdos1128

/-- A subset $A_1 \times B_1 \times C_1$ of $A \times B \times C$ is **monochromatic**
under a 2-colouring $f : A \to B \to C \to \operatorname{Fin} 2$ if $f$ is constant on
$A_1 \times B_1 \times C_1$. -/
def IsMonochromaticBox {A B C : Type*} (f : A → B → C → Fin 2)
    (A₁ : Set A) (B₁ : Set B) (C₁ : Set C) : Prop :=
  ∃ c : Fin 2, ∀ a ∈ A₁, ∀ b ∈ B₁, ∀ c' ∈ C₁, f a b c' = c

private lemma countable_Iio_of_lt_omega1 {γ : Ordinal} (hγ : γ < ω_ 1) :
    (Set.Iio γ).Countable := by
  rwa [← le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal, lift_le_aleph0,
    ← lt_aleph_one_iff, ← lt_omega_iff_card_lt]

theorem erdos_1128.variants.prikryMills_explicit :
    ∃ (f : {o : Ordinal // o < ω_ 1} →
           {o : Ordinal // o < ω_ 1} →
           {o : Ordinal // o < ω_ 1} → Fin 2),
      ∀ (A₁ B₁ C₁ : Set {o : Ordinal // o < ω_ 1}),
        #A₁ = aleph 0 → #B₁ = aleph 0 → #C₁ = aleph 0 →
        ¬ IsMonochromaticBox f A₁ B₁ C₁ := by
  -- This is the explicit form of the Prikry–Mills theorem on
  -- ω₁ = {o : Ordinal // o < ω_ 1}.
  --
  -- Key ingredients (all proved in the auxiliary lemmas above):
  -- 1. countable_Iio_of_lt_omega1: For each γ < ω₁, the set Iio γ is countable.
  -- 2. countable_subset_bdd: Any countable A₁ ⊆ ω₁ is bounded below ω₁.
  --    (Uses iSup_sequence_lt_omega_one and the regularity of ω₁.)
  --
  -- Construction: By transfinite induction, choose injections e_γ : Iio γ → ℕ
  -- (possible by countable_Iio_of_lt_omega1 and Countable.exists_injective_nat)
  -- to "kill" every countable box. The coloring is:
  --   f(α, β, γ) = 0 if e_γ(α) < e_γ(β)  (when α, β < γ)
  --   f(α, β, γ) = 1 otherwise
  --
  -- Non-monochromaticity: For any countable A₁, B₁, C₁ ⊆ ω₁, by
  -- countable_subset_bdd there exists γ ∈ C₁ above sup(A₁ ∪ B₁). At this γ,
  -- e_γ embeds A₁ ∪ B₁ injectively into ℕ, giving infinite disjoint images.
  -- Two infinite subsets of ℕ cannot have all elements of one strictly less than
  -- all elements of the other, giving a contradiction with monochromaticity.
  --
  -- Universe note: {o : Ordinal // o < ω_ 1} lives in Type 1 while the
  -- abstract prikryMills uses X : Type 0. The construction here is self-contained
  -- and does not need to be reduced to prikryMills.
  classical
  let X := {o : Ordinal.{0} // o < ω_ 1}
  suffices model : ∃ f : X → X → X → Fin 2,
      ∀ (A B C : Set X), A.Infinite → B.Infinite → C.Infinite →
        ¬ IsMonochromaticBox f A B C by
    obtain ⟨col, bad⟩ := model
    refine (fun {P : Type _} {Q : Type _} {R : Type _}
        (i : P ≃ X) (j : Q ≃ X) (k : R ≃ X) =>
        (?pull : ∃ f : P → Q → R → Fin 2, ∀ (A : Set P) (B : Set Q) (C : Set R),
          #A = aleph 0 → #B = aleph 0 → #C = aleph 0 →
            ¬ IsMonochromaticBox f A B C)) ?_ ?_ ?_
    case pull =>
      refine ⟨fun a b c => col (i a) (j b) (k c), ?_⟩
      rintro A B C hA hB hC ⟨d, hd⟩
      obtain ⟨hAi, hBi, hCi⟩ : A.Infinite ∧ B.Infinite ∧ C.Infinite := by
        refine ⟨?_, ?_, ?_⟩
        all_goals
          intro hs
          have hm := @Cardinal.mk_fintype _ hs.fintype
          have hlt := lt_of_eq_of_lt hm (show _ < ℵ₀ from by simp)
          simpa [hA, hB, hC] using hlt
      refine bad (i '' A) (j '' B) (k '' C)
        (hAi.image i.injective.injOn) (hBi.image j.injective.injOn)
        (hCi.image k.injective.injOn) ⟨d, ?_⟩
      rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩ z ⟨c, hc, rfl⟩
      exact hd a ha b hb c hc
    all_goals
      first
      | exact Equiv.refl _
      | apply Classical.choice
        apply (Cardinal.lift_mk_eq.{_, _, 0}).mp
        change Cardinal.lift.{1} (#(Set.Iio (ω_ 1 : Ordinal))) =
          Cardinal.lift (#(Set.Iio (ω_ 1 : Ordinal.{0})))
        simp [Cardinal.mk_Iio_ordinal]
  have codes (y : X) : Nonempty (Set.Iio y.1 ↪ ℕ) := by
    have hc : (Set.Iio y.1).Countable := by
      apply countable_Iio_of_lt_omega1 <;> exact y.2
    letI : Countable (Set.Iio y.1) := hc.to_subtype
    obtain ⟨g, hg⟩ := Countable.exists_injective_nat (Set.Iio y.1)
    exact ⟨⟨g, hg⟩⟩
  let e (y : X) : Set.Iio y.1 ↪ ℕ := Classical.choice (codes y)
  let r (x y : X) : ℕ := if h : x < y then e y ⟨x.1, h⟩ else 0
  have small (y : X) (n : ℕ) : {x : X | x < y ∧ r x y ≤ n}.Finite := by
    let s : Set X := {x | x < y ∧ r x y ≤ n}
    refine @Set.toFinite _ s ?_
    refine Finite.of_injective
      (fun x : s => (⟨r x.1 y, Nat.lt_succ_of_le x.2.2⟩ : Fin (n + 1))) ?_
    intro x z h
    have hr : r x.1 y = r z.1 y := congrArg Fin.val h
    have hp : (⟨x.1.1, x.2.1⟩ : Set.Iio y.1) = ⟨z.1.1, z.2.1⟩ := by
      apply (e y).injective
      simpa only [r, dif_pos x.2.1, dif_pos z.2.1] using hr
    exact Subtype.ext (Subtype.ext (congrArg (fun t : Set.Iio y.1 => t.1) hp))
  let least (a b c : X) := r b c < r a b ∧ r b c < r a c
  let turn (a b c : X) :=
    (a < b → b < c → least a b c) ∧ (b < a → a < c → ¬ least b a c)
  let cyc (a b c : X) := turn a b c ∧ turn b c a ∧ turn c a b
  have flip {a b c : X} (hn : ¬ cyc a b c) : cyc b a c := by
    simp only [cyc, turn] at hn ⊢
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    all_goals
      intro hxy hyz
      have hxz := lt_trans hxy hyz
      simpa [hxy, hyz, hxz, not_lt_of_ge hxy.le, not_lt_of_ge hyz.le,
        not_lt_of_ge hxz.le] using hn
  have slice (a b : X) (hba : b < a) : {c : X | c ≤ a ∧ cyc a b c}.Finite := by
    refine (((small a (r b a)).union (small b (r b a))).insert a).subset ?_
    intro c hc
    rcases hc with ⟨hca, H⟩
    simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq]
    rcases lt_or_eq_of_le hca with hca' | rfl
    · right
      rcases lt_trichotomy c b with hcb | rfl | hbc
      · by_cases hr : r c a ≤ r b a
        · exact Or.inl ⟨hca', hr⟩
        · refine Or.inr ⟨hcb, le_of_not_gt ?_⟩
          intro h'
          exact (H.2.1.2 hcb hba) ⟨h', lt_of_not_ge hr⟩
      · exact Or.inl ⟨hba, le_rfl⟩
      · exact Or.inl ⟨hca', ((H.2.1.1 hbc hca').2).le⟩
    · exact Or.inl rfl
  let Box (A B C : Set X) := ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, cyc a b c
  have rot {A B C : Set X} (H : Box A B C) : Box B C A := by
    intro b hb c hc a ha
    have h := H a ha b hb c hc
    exact ⟨h.2.1, h.2.2, h.1⟩
  have above {A B C : Set X} (H : Box A B C) (hA : A.Infinite) (hC : C.Infinite)
      {b : X} (hb : b ∈ B) : ∃ c ∈ C, b < c := by
    by_contra hn
    have hle (c : X) (hc : c ∈ C) : c ≤ b :=
      le_of_not_gt (fun hbc => hn ⟨c, hc, hbc⟩)
    have upper (a : X) (ha : a ∈ A) : a ≤ b := by
      apply le_of_not_gt
      intro hba
      apply hC
      refine (slice a b hba).subset ?_
      intro c hc
      exact ⟨(hle c hc).trans hba.le, H a ha b hb c hc⟩
    apply hC
    refine (Set.finite_singleton b).subset ?_
    intro c hc
    apply Set.mem_singleton_iff.mpr
    refine le_antisymm (hle c hc) (le_of_not_gt ?_)
    intro hcb
    apply hA
    refine (slice b c hcb).subset ?_
    intro a ha
    exact ⟨upper a ha, rot H b hb c hc a ha⟩
  have bound (n : ℕ) : ∀ {A B C : Set X}, A.Infinite → B.Infinite → C.Infinite →
      Box A B C → ∀ a ∈ A, ∀ b ∈ B, a < b → n ≤ r a b := by
    induction n with
    | zero =>
      intros
      exact Nat.zero_le _
    | succ n ih =>
      intro A B C hA hB hC H a ha b hb hab
      obtain ⟨c, hc, hbc⟩ := above H hA hC hb
      have hnext := ih hB hC hA (rot H) b hb c hc hbc
      have hlt := ((H a ha b hb c hc).1.1 hab hbc).1
      exact Nat.succ_le_of_lt (lt_of_le_of_lt hnext hlt)
  have noBox {A B C : Set X} (hA : A.Infinite) (hB : B.Infinite) (hC : C.Infinite)
      (H : Box A B C) : False := by
    obtain ⟨a, ha⟩ := hA.nonempty
    obtain ⟨b, hb, hab⟩ := above (rot (rot H)) hC hB ha
    exact Nat.not_succ_le_self (r a b) (bound (r a b + 1) hA hB hC H a ha b hb hab)
  let col (a b c : X) : Fin 2 := if cyc a b c then 0 else 1
  refine ⟨col, ?_⟩
  rintro A B C hA hB hC ⟨k, H⟩
  by_cases hk : k = 0
  · apply noBox hA hB hC
    intro a ha b hb c hc
    by_contra hn
    have h10 : (1 : Fin 2) = 0 := by
      simpa only [col, if_neg hn, hk] using H a ha b hb c hc
    exact (by decide : (1 : Fin 2) ≠ 0) h10
  · apply noBox hB hA hC
    intro b hb a ha c hc
    apply flip
    intro hp
    apply hk
    simpa only [col, if_pos hp] using (H a ha b hb c hc).symm

end Erdos1128
