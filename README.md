# Palomar Formal Proofs (`znhjsnb`)

Standalone Lean 4 formalizations prepared for [Palomar Registry](https://palomar-registry.org/) verification (`https://submit.palomar-registry.org/`) and cross-linking back to [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures).

## Packages

- [`erdos_283/`](erdos_283/): Formal proof of `Erdos283.erdos_283.variants.burr` (Burr's multiset power-sum / Egyptian fraction theorem for $p(x) = x^k$, $k \ge 1$).
- [`erdos_1128/`](erdos_1128/): Formal proof of `Erdos1128.erdos_1128.variants.prikryMills_explicit` (explicit Prikry–Mills 2-colouring on $\omega_1^3$ with no countable monochromatic box).
- [`erdos_862/`](erdos_862/): Formal proof of `Erdos862.erdos_862.variants.lower_bound` (exponential lower bound $A_1(N) \ge 2^{(0.16 - \varepsilon) N^{1/2}}$ for maximal Sidon subsets of $\{1,\dots,N\}$).
- [`euler_brick/`](euler_brick/): Formal proof of `EulerBrick.cuboid_perfect_euler_brick` (nonexistence of a perfect Euler brick conditional on the three Cuboid conjectures).
- [`erdos_1047/`](erdos_1047/): Formal proof of `Erdos1047.erdos_1047.variants.goodman_simple_roots` (Goodman's degree-4 simple-roots polynomial with a non-convex sublevel-set component).
- [`erdos_808/`](erdos_808/): Formal proof of `Erdos808.erdos_808.variants.positive` (disproof of the graph sum-product lower bound for positive integers).
- [`erdos_856/`](erdos_856/): Formal proof of `Erdos856.erdos_856.variants.erdos_upper` (Erdős's $O(\log N / \log \log N)$ harmonic-sum upper bound without equal-LCM $k$-tuples).
- [`erdos_781/`](erdos_781/): Formal proof of `Erdos781.erdos_781.variants.brown_erdos_freedman` (Brown–Erdős–Freedman bounds $k^2 - k + 1 \le f(k) \le \frac{k^3 - 4k + 9}{3}$).
- [`erdos_214/`](erdos_214/): Formal proof of `Erdos214.erdos_214.variants.juhasz_twelve_points` (Juhász's 12-point Euclidean Ramsey counterexample, $\neg \mathrm{HasRedCopies}\ 12$).
