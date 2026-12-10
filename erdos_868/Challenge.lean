/-
Copyright 2025 The Formal Conjectures Authors.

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
# Erdős Problem 868

*References:*
- [erdosproblems.com/868](https://www.erdosproblems.com/868)
- [LaLa26] Larsen and Larsen, [Erdős problem 868](https://github.com/Larsen-Daniel/Erdos-868/blob/main/868.pdf) (2026)
-/

@[expose] public section

open Filter

open scoped Pointwise

namespace Set

/-- A set is an asymptotic additive basis of order `n` if cofinitely many elements
can be expressed as sums of `n` elements of the set. -/
def IsAsymptoticAddBasisOfOrder {M : Type*} [AddCommMonoid M] (A : Set M) (n : ℕ) : Prop :=
  ∀ᶠ a in cofinite, a ∈ n • A

end Set

namespace Erdos868

/-- The number of ways in which a natural `n` can be written as the sum of
`o` members of the set `A`. Representations are counted as nondecreasing tuples, so that
two representations differing only in the order of their summands are counted once. -/

noncomputable
def ncard_add_repr (A : Set ℕ) (o : ℕ) (n : ℕ) : ℕ :=
  { a : Fin o → ℕ | Monotone a ∧ Set.range a ⊆ A ∧ ∑ i, a i = n }.ncard

/-- Erdős and Nathanson proved that if an asymptotic additive basis $A$ of order two has
more than $c \log n$ representations of $n$ as a sum of two elements of $A$, counted up to
order, for all sufficiently large $n$ and some fixed $c > (\log \frac{4}{3})^{-1}$, then $A$
contains an asymptotic additive subbasis of order two that loses this property when any
one of its elements is removed. -/
theorem erdos_868.variants.fixed_ε :
    ∀ᵉ (A : Set ℕ) (c > (Real.log (4 / 3))⁻¹), A.IsAsymptoticAddBasisOfOrder 2 →
      (∀ᶠ (n : ℕ) in atTop, c * Real.log n < ncard_add_repr A 2 n) → ∃ B ⊆ A,
      B.IsAsymptoticAddBasisOfOrder 2 ∧ ∀ b ∈ B, ¬(B \ {b}).IsAsymptoticAddBasisOfOrder 2 := by
  sorry

end Erdos868
