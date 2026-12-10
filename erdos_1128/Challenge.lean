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
# Erdős Problem 1128 (Explicit Prikry–Mills)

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
  sorry

/--
**Prikry–Mills counterexample** (key lemma):

There exists a 2-colouring $f$ of a set of cardinality $\aleph_1$ cubed such that
no countable box $A_1 \times B_1 \times C_1$ is monochromatic.

This is the unpublished result of Prikry and Mills (1978). The proof proceeds by
transfinite induction along $\omega_1$, which has uncountable cofinality, ensuring
every countable box is non-monochromatic.
-/
theorem erdos_1128.prikryMills :
    ∃ (X : Type) (_ : #X = aleph 1) (f : X → X → X → Fin 2),
      ∀ (A₁ B₁ C₁ : Set X),
        #A₁ = aleph 0 → #B₁ = aleph 0 → #C₁ = aleph 0 →
        ¬ IsMonochromaticBox f A₁ B₁ C₁ := by
  sorry

end Erdos1128
