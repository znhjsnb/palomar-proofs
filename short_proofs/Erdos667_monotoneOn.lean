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

public import FormalConjecturesUtil

/-!
# Erdős Problem 667

A problem of Erdős, Faudree, Rousseau, and Schelp on the growth exponent of the largest clique
that is guaranteed inside a locally dense graph.

*References:*
* [erdosproblems.com/667](https://www.erdosproblems.com/667)
* [Er97f] P. Erdős, _Some unsolved problems_. In: Combinatorics, Geometry and Probability
  (Cambridge, 1993), Cambridge Univ. Press (1997), 1-10.
* [EFRS94] P. Erdős, R. J. Faudree, C. C. Rousseau and R. H. Schelp,
  _A local density condition for triangles_. Discrete Math. 127 (1994), 153-161.
-/

@[expose] public section
open SimpleGraph Filter

namespace Erdos667

/-- A graph `G` on `n` vertices is *`(p, q)`-locally dense* if every set of `p` of its vertices
spans at least `q` edges of `G`; equivalently, every induced subgraph on `p` vertices has at
least `q` edges. -/
def LocallyDense (p q : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ s : Finset (Fin n), s.card = p → q ≤ (G.induce s).edgeSet.ncard

open Classical in
/-- `H p q n` is `H(n) = H(n; p, q)`: the largest `m` such that *every* `(p, q)`-locally dense
graph on `n` vertices must contain a complete graph on `m` vertices `Kₘ`.

The condition "`G` contains `Kₘ`" is `¬ G.CliqueFree m`. Any `m`-clique needs `m ≤ n` vertices,
and the property is downward closed in `m`, so `Nat.findGreatest _ n` returns the genuine maximum. -/
noncomputable def H (p q n : ℕ) : ℕ :=
  Nat.findGreatest
    (fun m => ∀ G : SimpleGraph (Fin n), LocallyDense p q G → ¬ G.CliqueFree m) n

/-- The growth exponent `c(p, q) = liminf_{n → ∞} (log H(n)) / (log n)`. -/
noncomputable def c (p q : ℕ) : ℝ :=
  liminf (fun n : ℕ => Real.log (H p q n) / Real.log n) atTop

/--
Let $p, q \geq 1$ be fixed integers. Define $H(n) = H(n; p, q)$ to be the largest $m$ such that any
graph on $n$ vertices where every set of $p$ vertices spans at least $q$ edges must contain a
complete graph on $m$ vertices. Is
$$ c(p, q) = \liminf_{n \to \infty} \frac{\log H(n)}{\log n} $$
a strictly increasing function of $q$ for $1 \leq q \leq \binom{p-1}{2} + 1$?

A problem of Erdős, Faudree, Rousseau, and Schelp. When $q = 1$ this corresponds exactly to the
classical Ramsey problem, and hence $\tfrac{1}{p-1} \leq c(p, 1) \leq \tfrac{2}{p+1}$ for
$p \geq 3$. It is easy to see that if $q = \binom{p-1}{2} + 1$ then $c(p, q) = 1$.

erdosproblems.com/667 also states that Erdős, Faudree, Rousseau and Schelp showed
$c(p, \binom{p-1}{2}) \leq 1/2$. This cannot hold for all $p$: for $p = 6$, $q = 10$, the
complement of a $(6, 10)$-locally dense graph is $C_6$-free, so Bondy–Simonovits together with
$\alpha(F) \geq n^2 / (2e(F) + n)$ gives $c(6, 10) \geq 2/3$. That remark is therefore not
formalised here.
-/
@[category research open, question, AMS 5]
theorem erdos_667 :
    ∀ p : ℕ, StrictMonoOn (c p) (Set.Icc 1 (Nat.choose (p - 1) 2 + 1)) := by
  sorry

/--
That $c(p, q)$ is *nondecreasing* in $q$ for fixed $p$ is a straightforward consequence of the
definitions: enlarging $q$ shrinks the family of $(p, q)$-locally dense graphs, which can only
increase the guaranteed clique size $H(n)$, and hence the exponent.
-/
@[category textbook, AMS 5]
theorem erdos_667.variants.monotoneOn (p : ℕ) :
    MonotoneOn (c p) (Set.Icc 1 (Nat.choose (p - 1) 2 + 1)) := by
  classical
  intro a _ b _ hab
  have greatest {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q] (h : ∀ k, P k → Q k)
      (n : ℕ) : Nat.findGreatest P n ≤ Nat.findGreatest Q n ∧ Nat.findGreatest Q n ≤ n := by
    induction n with
    | zero => simp [Nat.findGreatest]
    | succ n ih =>
      obtain ⟨h₁, h₂⟩ := ih
      by_cases hp : P (n + 1)
      · simp [Nat.findGreatest, hp, h _ hp]
      · simp only [Nat.findGreatest, if_neg hp]
        constructor <;> split_ifs <;> omega
  have hH (n : ℕ) : H p a n ≤ H p b n ∧ H p b n ≤ n := by
    unfold H
    apply greatest
    exact fun _ hm G hG => hm G (fun s hs => hab.trans (hG s hs))
  have h0 (n : ℕ) : 0 ≤ Real.log n := by
    cases n with
    | zero => simp
    | succ n => exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
  have hlog {m n : ℕ} (h : m ≤ n) : Real.log m ≤ Real.log n := by
    cases m with
    | zero => simpa only [Nat.cast_zero, Real.log_zero] using h0 n
    | succ m => exact Real.log_le_log (by exact_mod_cast Nat.succ_pos m) (by exact_mod_cast h)
  let f (q n : ℕ) := Real.log (H p q n) / Real.log n
  have hlo : IsBoundedUnder (· ≥ ·) atTop (f a) :=
    ⟨0, show ∀ᶠ n in atTop, 0 ≤ f a n from
      Eventually.of_forall fun n => div_nonneg (h0 _) (h0 n)⟩
  have hhi : IsCoboundedUnder (· ≥ ·) atTop (f b) := by
    refine ⟨1, ?_⟩
    intro x hx
    obtain ⟨n, hn⟩ := (show ∀ᶠ n in atTop, x ≤ f b n from hx).exists
    refine hn.trans ((div_le_div_of_nonneg_right (hlog (hH n).2) (h0 n)).trans ?_)
    by_cases h : Real.log n = 0 <;> simp [h]
  change liminf (f a) atTop ≤ liminf (f b) atTop
  refine liminf_le_liminf ?_ (by assumption) (by assumption)
  exact Eventually.of_forall fun n => div_le_div_of_nonneg_right (hlog (hH n).1) (h0 n)

set_option linter.style.formal_proof_palomar false in
/--
The right endpoint: when $q = \binom{p-1}{2} + 1$ one has $c(p, q) = 1$
(stated as "easy to see" on erdosproblems.com/667).
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://github.com/linrock/math-proofs/blob/d16a9d73d85f1377e83798f5d9585ee4c4140979/erdos-667/Solution.lean#L45"]
theorem erdos_667.variants.endpoint (p : ℕ) (hp : 2 ≤ p) :
    c p (Nat.choose (p - 1) 2 + 1) = 1 := by
  sorry

/--
The case $q = 1$ is the classical Ramsey problem, giving the bounds
$\tfrac{1}{p-1} \leq c(p, 1) \leq \tfrac{2}{p+1}$ for $p \geq 3$. (For $p = 2$ the condition
forces $G$ to be complete, so $c(2, 1) = 1$ and the upper bound fails.)
-/
@[category research solved, AMS 5]
theorem erdos_667.variants.ramsey_bounds (p : ℕ) (hp : 3 ≤ p) :
    1 / ((p : ℝ) - 1) ≤ c p 1 ∧ c p 1 ≤ 2 / ((p : ℝ) + 1) := by
  sorry

end Erdos667
