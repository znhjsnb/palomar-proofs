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
# Erdos Problem 1195: Infinite-Measure Integer-Ratio-Free Set

*Reference:*
- `FormalConjectures/ErdosProblems/1195.lean`
-/

@[expose] public section

open Filter MeasureTheory

namespace Erdos1195

/-- `IntegerRatioFree S` says that $x/y$ is not an integer for all distinct $x,y\in S$. Negative
integers are included. Since `x / 0 = 0` in Lean, a set with at least two points cannot contain
`0`; this does not affect measures. -/
def IntegerRatioFree (S : Set ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → x ≠ y → ∀ z : ℤ, x / y ≠ z

/--
Schmidt [Sc69] asked whether such a set exists. Haight [Ha70] constructed a measurable set
$E\subset(0,\infty)$ of infinite Lebesgue measure such that $x_1/x_2$ is never an integer for
distinct $x_1,x_2\in E$, and Szemerédi [Sz71] independently constructed such a set.
-/
theorem erdos_1195.variants.exists_set :
    ∃ S : Set ℝ, MeasurableSet S ∧ S ⊆ Set.Ioi 0 ∧ volume S = ⊤ ∧ IntegerRatioFree S := by
  sorry

end Erdos1195
