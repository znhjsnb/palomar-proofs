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
# Erdős Problem 1100

*References:*
- [erdosproblems.com/1100](https://www.erdosproblems.com/1100)
- [ErHa78] Erdős, P. and Hall, R. R., *On some unconventional problems on the divisors of
  integers*. J. Austral. Math. Soc. Ser. A 25 (1978), 479-485.
  [PDF](https://www.renyi.hu/~p_erdos/1978-26.pdf)
- [Er81h] Erdős, P., *Some problems and results on additive and multiplicative number theory*.
  Analytic number theory (Philadelphia, Pa., 1980) (1981), 171-182.
  [PDF](https://www.renyi.hu/~p_erdos/1981-33.pdf)
- [ErTe89] Erdős, P. and Tenenbaum, G., *Sur les fonctions arithmétiques liées aux diviseurs
  consécutifs*. J. Number Theory 31 (1989), 285-311.
  [PDF](https://www.renyi.hu/~p_erdos/1989-37.pdf)

The function $\tau_\perp(n)$ is called $\tau_r(n)$ in [Er81h] and $f(n)$ in [ErHa78] and [ErTe89].
-/

@[expose] public section

open Filter Asymptotics
open scoped ArithmeticFunction.omega

namespace Erdos1100

/-- $\tau_\perp(n)$ is the number of indices $i$ such that the divisors $d_i<d_{i+1}$ of $n$ that
are consecutive in increasing order are coprime. As in `Erdos1099`, `Nat.nth (· ∣ n) i` is the
$(i+1)$-th smallest divisor of `n` (counting from $0$), and `i` runs over the $\tau(n)-1$ pairs of
consecutive divisors. For $n = 0$ and $n = 1$ there are no such pairs and the value is $0$. -/

noncomputable def tauPerp (n : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin (n.divisors.card - 1) ↦
    Nat.Coprime (Nat.nth (· ∣ n) i) (Nat.nth (· ∣ n) ((i : ℕ) + 1))).card

/-- $g(k)$ is the maximum of $\tau_\perp(n)$ over the squarefree $n$ with $\omega(n)=k$. The set of
values is nonempty (take $n$ a product of $k$ distinct primes) and bounded by $2^k$, because
$\tau_\perp(n)<\tau(n)=2^k$, so `sSup` is a true maximum. -/
noncomputable def g (k : ℕ) : ℕ :=
  sSup {t : ℕ | ∃ n : ℕ, Squarefree n ∧ ω n = k ∧ tauPerp n = t}

/--
For squarefree $n$ with $\omega(n)=k$ the bound $f(n)\leq 3\tau(n)B_1^{\omega_1(n)}$ of
[ErTe89, Theorem 1, (1.3), p. 287], with $B_1=3\cdot 2^{-5/3}$, gives
$$g(k)\leq 3\left(3\cdot 2^{-2/3}\right)^k,$$
and $3\cdot 2^{-2/3}=1.88988\ldots<2$.
-/
theorem erdos_1100.variants.erdos_tenenbaum_g (k : ℕ) :
    (g k : ℝ) ≤ 3 * (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ k := by
  sorry

/--
Erdős and Hall [ErHa78, Theorem 1, p. 480] prove, for all $\epsilon>0$ and sufficiently large $x$,
$$\max_{n<x} \tau_\perp(n) > \exp((\log\log x)^{2-\epsilon}).$$
We write the maximum as: some $n<x$ has $\tau_\perp(n)$ above the bound.
-/
theorem erdos_1100.variants.erdos_hall : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    ∃ n : ℕ, (n : ℝ) < x ∧ Real.exp (Real.log (Real.log x) ^ (2 - ε)) < (tauPerp n : ℝ) := by
  sorry

/--
Erdős and Tenenbaum [ErTe89, Theorem 4, p. 289] improved this considerably: for $x\geq 3$,
$$\max_{n\leq x}\tau_\perp(n)\geq \exp\Bigl(\bigl((\log 2)^2+o(1)\bigr)
\frac{\log x}{(\log\log x)^2}\Bigr).$$
We write $o(1)$ as an arbitrarily small $\delta>0$ and the maximum as: some $n\leq x$ has
$\tau_\perp(n)$ above the bound.
-/
theorem erdos_1100.variants.erdos_tenenbaum_max : ∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ in atTop,
    ∃ n : ℕ, (n : ℝ) ≤ x ∧
      Real.exp (((Real.log 2) ^ 2 - δ) * Real.log x / (Real.log (Real.log x)) ^ 2) ≤
        (tauPerp n : ℝ) := by
  sorry

end Erdos1100
