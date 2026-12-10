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
# Erdős Problem 1084

*References:*
- [erdosproblems.com/1084](https://www.erdosproblems.com/1084)
- [Ha74b] Heiko Harborth, Lösung zu Problem 664A. Elem. Math. 29 (1974), 14--15.

Let `f_d(n)` be the maximum number of unit-distance pairs among `n` points in
`ℝ^d` with all pairwise distances at least `1`. Harborth [Ha74b] determined the
exact planar maximum `f_2(n) = ⌊3n − √(12n − 3)⌋` for `n ≥ 1`.

The theorem below states Erdős's classical planar upper bound. The broader open
problem asks for sharp estimates of `f_d(n)` in dimensions `d ≥ 3`.
-/

@[expose] public section


namespace Metric

/-- A set `s` is `≥ ε`-separated if its elements are pairwise at distance greater or equal to
 `ε` from each other. -/
def IsSeparated' {X : Type*} [PseudoEMetricSpace X]
    (ε : ENNReal) (s : Set X) : Prop := s.Pairwise (ε ≤ edist · ·)

end Metric

open Finset Filter Metric Real
open scoped Classical

/-- The number of pairs of points of a finite set `s` in a metric space that are distance 1 apart. -/
noncomputable def unitDistNum {X : Type*} [MetricSpace X] (s : Finset X) : ℕ :=
  #{p ∈ s.sym2 | dist p.out.1 p.out.2 = 1}

scoped[EuclideanGeometry] notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)

open scoped EuclideanGeometry

namespace Erdos1084
variable {n : ℕ}

/-- The maximal number of pairs of points which are distance 1 apart that a set of `n` 1-separated
points in `ℝ^d` make. -/

noncomputable def f (d n : ℕ) : ℕ :=
  ⨆ (s : Finset (ℝ^ d)) (_ : s.card = n) (_ : IsSeparated' 1 (s : Set (ℝ^ d))), unitDistNum s

/-- Erdős's classical planar upper bound. There is a constant $c > 0$ such that
$f_2(n) < 3n - c \sqrt{n}$ for every $n \ge 1$. -/
theorem erdos_1084.variants.upper_d2 : ∃ c > (0 : ℝ), ∀ n > 0, f 2 n < 3 * n - c * sqrt n := by
  sorry

end Erdos1084
