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
# Erdos Problem 806: Erdos-Newman Basis Lower Bound

*Reference:*
- `FormalConjectures/ErdosProblems/806.lean`
-/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos806

/--
Erdős and Newman [ErNe77] proved that there exist $A\subseteq\{1,\ldots,n\}$ with
$\lvert A\rvert\asymp n^{1/2}$ such that if $A\subseteq B+B$ then
$\lvert B\rvert \gg \frac{\log\log n}{\log n}n^{1/2}$.
-/
theorem erdos_806.variants.erdos_newman : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 n ∧ c * √n ≤ A.card ∧ (A.card : ℝ) ≤ √n ∧
      ∀ B : Finset ℤ, A.map Nat.castEmbedding ⊆ B + B →
        c * Real.log (Real.log n) / Real.log n * √n ≤ B.card := by
  sorry

end Erdos806
