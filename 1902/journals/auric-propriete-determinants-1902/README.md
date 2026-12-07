# Sur une propriété très générale des déterminants

> This formalization is of the published version of the paper (DOI `10.24033/bsmf.670`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of A. Auric, *Sur une propriété très générale des déterminants*,
*Bulletin de la Société Mathématique de France*, tome 30 (1902), pp. 177–179
(DOI: `10.24033/bsmf.670`; public domain).

## Source & Attribution

- **Source:** A. Auric, *Sur une propriété très générale des déterminants*, *Bulletin de la Société Mathématique de France*, tome 30 (1902), pp. 177–179 — <https://doi.org/10.24033/bsmf.670>
- **License:** `LicenseRef-PublicDomain` (public domain worldwide; Lean 4 formalization licensed under Apache-2.0)

## Main Results

- `auricT_eq_minor_ratio` — expression of `T_p^{p+k}` as `(-1)^k D_{p+k}^{p+k}(a_{p+k}^p) / D_{p+k}^{p+k}(a_{p+k}^{p+k})` (p. 178).
- `auric_general_determinant_identity` — Auric's general minor-ratio identity as an alternating sum over integer compositions of `k` (p. 179).
- `solution_eq_sum_auricT` — general solution `x_p = ∑_{k=0}^{n-p} θ_{p+k}^0 T_p^{p+k}` for the linear system (1) (pp. 178–179).
- `thetaRhs_eq_sum` — reciprocal linear relation `θ_p^0 = ∑_{k=0}^{n-p} x_{p+k} θ_p^{p+k}` (p. 179).
- `theta_eq_compAlternatingSum_auricT` — reciprocity expressing `θ_p^{p+k}` as a composition alternating sum in `T` (p. 179).
- `auricT_theta_orthogonality` — mutual orthogonality of `θ` and `T` (`thetaMatrix_mul_auricTMatrix`, `auricTMatrix_mul_thetaMatrix`, p. 179).
- `auric_case_k_eq_two_ratio`, `auric_case_k_eq_two_minors`, `auric_case_k_eq_two_det` — the `k = 2` application (Sylvester / Desnanot–Jacobi identity) in fractional, cleared-denominator minor, and `2 × 2` determinant forms (p. 179).
- `witnessMatrix_nonvacuous`, `witnessMatrix_nonzero_evaluations`, `auric_p178_p179_sign_discrepancy_counterexample`, `auric_p179_rhs_index_misprint_counterexample`, `allLeadingDetsNeZero_sharpness` — non-vacuity, non-collapse, source-clarification counterexamples, and hypothesis-sharpness theorems.

## Formalization Notes

Formalized in Lean 4 (`v4.36.0`) over an arbitrary `[Field K]` under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero custom axioms.

- **Cofactor sign `(-1)^k` in the minor-ratio and general determinant identities (Auric 1902, pp. 178–179):** In the printed 1902 note, the sign `(-1)^k` coming from cofactor expansion along column `p` at row `p + k` is omitted in the display `T_p^{p+k} = D_{p+k}^{p+k}(a_{p+k}^p) / D_{p+k}^{p+k}(a_{p+k}^{p+k})` on p. 178, and consequently the alternating sign in the general identity on p. 179 is printed as `(-1)^ν` instead of `(-1)^{k+ν}`. The formalization proves the sharp corrected statements with `(-1)^k` (`auricT_eq_minor_ratio`) and `(-1)^{k+ν}` (`auric_general_determinant_identity`), and `auric_p178_p179_sign_discrepancy_counterexample` verifies on `witnessMatrix` (`p = 0, k = 1`) that the literal printed formulas fail for odd `k` (while coinciding for even `k`, such as `k = 2` on p. 179).
- **Summation index in the reciprocal linear relation (Auric 1902, p. 179):** The second display under *"On a de même"* on p. 179 prints `θ_p^0 = ∑_{k=0}^{n-p} x_p θ_p^{p+k}` with `x_p` instead of `x_{p+k}`. `thetaRhs_eq_sum` proves the intended relation with `x_{p+k}`, and `auric_p179_rhs_index_misprint_counterexample` shows on `witnessMatrix` that the literal `x_p` print does not hold in general.
- **Orthogonality index domain (Auric 1902, p. 179):** Auric writes the orthogonality sums as `= 0` with `j > 0` implicit; `auricT_theta_orthogonality` handles both `i > 0` (`0`) and `i = 0` (`1`) uniformly as `if i = 0 then 1 else 0`.
- **Standing non-degeneracy hypothesis:** Auric assumes `D_q^q ≠ 0` for `1 ≤ q ≤ n` (`AllLeadingDetsNeZero A`), which is inhabited by `witnessMatrix` (`witnessMatrix_nonvacuous`, `witnessMatrix_nonzero_evaluations`) and shown sharp for `auric_general_determinant_identity` in `allLeadingDetsNeZero_sharpness`.
