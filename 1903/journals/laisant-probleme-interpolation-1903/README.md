# Note sur un problème d’interpolation

> This formalization is of the published version of the paper (DOI `10.24033/bsmf.685`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Charles-Ange Laisant's 1903 note *"Note sur un problème d'interpolation"*, *Bulletin de la Société Mathématique de France*, tome 31 (1903), pp. 66–68 (DOI: `10.24033/bsmf.685`, Public Domain).

Laisant reduces the problem of finding a curve $y = f(x)$ from prescribed areas $F(a_i) = \int_0^{a_i} f(t)\,dt$ and first moments $G(a_i) = \int_0^{a_i} t f(t)\,dt$ at abscissas $a_1, \dots, a_n$ to first-order Hermite interpolation (Problem `(a)`) for the auxiliary function $S(x) = \int_0^x F(t)\,dt = x F(x) - G(x)$, recovering $f(x) = S''(x)$.

## Source & Attribution

- **Source:** Charles-Ange Laisant, *Note sur un problème d’interpolation*, *Bulletin de la Société Mathématique de France*, tome 31 (1903), pp. 66–68 — <https://doi.org/10.24033/bsmf.685>
- **License:** `LicenseRef-PublicDomain` (public domain worldwide; Lean 4 formalization licensed under Apache-2.0)

## Main Results

- `doubleAreaFunc_eq`: Laisant's fundamental identity $S(x) = x F(x) - G(x)$ for every continuous $f : \mathbb{R} \to \mathbb{R}$ and $x \in \mathbb{R}$ (p. 67).
- `laisant_reduction_forward`: forward reduction showing that if $f$ solves `IsAreaMomentSolution a F G`, then $S = \int_0^\cdot F$ solves `IsOriginNormalizedProblemASolution a (laisantValues a F G) F` and $S'' = f$ (pp. 67–68).
- `laisant_reduction_backward`: backward reconstruction showing that if $S$ solves `IsOriginNormalizedProblemASolution a (laisantValues a F G) F`, then $f = S''$ solves `IsAreaMomentSolution a F G` and $\int_0^\cdot F = S$ (p. 68).
- `laisant_bijection`: full two-way inverse correspondence between `IsAreaMomentSolution a F G` and `IsOriginNormalizedProblemASolution a (laisantValues a F G) F` (pp. 67–68).
- `exists_polynomial_problemA`: explicit polynomial first-order Hermite interpolant solving `IsProblemASolution a y d` for distinct abscissas `a` (pp. 66, 68).
- `exists_polynomial_areaMoment_solution`: explicit polynomial solution to `IsAreaMomentSolution a F G` for distinct nonzero abscissas `a` (p. 68).
- `nonvacuity_linear_witness`: concrete non-vacuity witness ($f(x) = 2x$, $S(x) = x^3 / 3$, $a = (1, 2)$, $F = (1, 4)$, $G = (2/3, 16/3)$).

## Formalization Notes

- **Continuity and $C^2$ regularity**: `IsAreaMomentSolution` assumes `Continuous f` on $\mathbb{R}$ (ensuring interval integrability and the fundamental theorem of calculus for $F$, $G$, and $S$), and `IsProblemASolution` assumes $S$ is globally $C^2$ so that $f = S''$ is continuous everywhere.
- **Origin normalization ($S(0) = 0$, $S'(0) = 0$)**: On p. 67, Laisant observes that $F(0) = G(0) = S(0) = 0$ (hence $S'(0) = 0$), and on p. 68 states that determining $S$ by an interpolation formula for Problem `(a)` yields a solution $f = S''$. Because modifying $S$ by a $C^2$ function vanishing to order $2$ at each $a_i$ can change $S(0)$ and $S'(0)$ (shifting $\int_0^{a_i} S''(t)\,dt = S'(a_i) - S'(0)$ and $\int_0^{a_i} t S''(t)\,dt = a_i S'(a_i) - S(a_i) + S(0)$), `IsOriginNormalizedProblemASolution` carries the boundary conditions $S(0) = 0$ and $S'(0) = 0$ explicitly, and `exists_polynomial_areaMoment_solution` enforces them by including $0$ as an additional Hermite node.
- **Distinct nonzero abscissas**: `exists_polynomial_problemA` assumes `Function.Injective a`, and `exists_polynomial_areaMoment_solution` additionally assumes `∀ i, a i ≠ 0` (matching Fig. 1 on p. 67, where $0 < a_1 < a_2 < \dots < a_n$), since $F(0) = G(0) = 0$ for every integrable function.
- Formalized in Lean 4 (`v4.36.0`) under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero custom axioms.
