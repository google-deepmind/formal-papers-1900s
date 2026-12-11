# Mendelian Proportions in a Mixed Population

> This formalization is of the published version of the letter (DOI `10.1126/science.28.706.49`) — see [`formalization.yaml`](formalization.yaml) for details. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of G. H. Hardy, *Mendelian Proportions in a Mixed Population*,
*Science*, New Series, vol. 28, no. 706 (10 July 1908), pp. 49–50
(DOI: `10.1126/science.28.706.49`; public domain). This letter is the source of the
Hardy–Weinberg law.

## Source & Attribution

- **Source:** G. H. Hardy, *Mendelian Proportions in a Mixed Population*, *Science*, N. S., vol. 28, no. 706 (10 July 1908), pp. 49–50 — <https://doi.org/10.1126/science.28.706.49>
- **License:** `LicenseRef-PublicDomain` (first published 1908; public domain in the United States, and the author died in 1947; Lean 4 formalization licensed under Apache-2.0)

## Main Results

All declarations are in `Papers/hardy_mendelian_proportions_1908/Main.lean`, namespace
`Papers.hardy_mendelian_proportions_1908`. A distribution `p : 2q : r` of pure dominants,
heterozygotes and pure recessives is a `Distribution K` over a field `K`.

| Source (Hardy 1908) | Lean declaration |
| :--- | :--- |
| "A little mathematics of the multiplication-table type": the next generation is `(p + q)² : 2(p + q)(q + r) : (q + r)²` (p. 49) | `offspring`, `sum_offspring`, `sum_weight_mul_weight_mul_offspring`, `Distribution.next` |
| "The condition for this is `q² = pr`" (p. 49) | `Distribution.sameRatio_next_iff` |
| "`q₁² = p₁r₁`, whatever the values of `p`, `q`, and `r` may be" (p. 49) | `Distribution.isStable_next` |
| "The distribution will in any case continue unchanged after the second generation" (p. 49) | `Distribution.sameRatio_next_next` |
| `p = 1`, `q = 0`, `r = 10,000` gives `p₁ = 1`, `q₁ = 10,000`, `r₁ = 100,000,000` (p. 49) | `brachydactyly`, `brachydactyly_next` |
| Dominant case: `20,001 : 100,020,001`, "practically `2 : 10,000`, twice that in the first generation" (p. 49) | `brachydactyly_dominant`, `brachydactyly_dominant_approx` |
| Recessive case: `1 : 100,020,001`, "practically `1 : 100,000,000`" (p. 49) | `brachydactyly_recessive`, `brachydactyly_recessive_approx` |
| "No tendency whatever to increase" / "no tendency to decrease" (p. 49) | `Distribution.IsStable.dominantFraction_next`, `Distribution.IsStable.pureFraction_next`, `Distribution.IsStable.recessiveFraction_next`, `brachydactyly_dominant_next`, `brachydactyly_recessive_next` |
| Yule's "three brachydactylous persons to one normal" is groundless (p. 49) | `brachydactyly_dominant_ne_three_quarters` |
| Small deviations give "a new 'stable' distribution differing but slightly from the original" (p. 50) | `Distribution.abs_next_sub_le` |
| "The 'stability' of the particular ratio `1 : 2 : 1`" (postscript, p. 50) | `isStable_one_two_one` |

Non-vacuity and sharpness: `isStable_one_four_four` (a stable distribution other than
`1 : 2 : 1`), `brachydactyly_not_isStable` (an unstable one), and
`not_sameRatio_next_of_total_eq_zero`.

## Formalization Notes

Formalized in Lean 4 (`v4.36.0`) under the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry` and zero custom axioms. The general statements hold over an
arbitrary field `K` (characteristic not two for the multiplication table, linearly ordered for
the stability estimate); the numerical instance is over `ℚ`.

- **The multiplication table (p. 49).** Hardy does not write the table out. It is formalized as
  Mendel's law `offspring g₁ g₂ g`, the proportion of offspring of variety `g` from parents of
  varieties `g₁` and `g₂`. Random mating with evenly distributed sexes and equal fertility is
  the statement that pairs of parents of varieties `g₁`, `g₂` occur as
  `weight g₁ * weight g₂`. `sum_weight_mul_weight_mul_offspring` sums the table and obtains
  `Distribution.next` exactly, not only up to proportionality: the unit is the number of pairs,
  so the total is `(p + 2q + r)²` (`Distribution.total_next`).
- **"As" (p. 49).** "The numbers are as `p : 2q : r`" is read as proportionality by a nonzero
  factor (`Distribution.SameRatio`).
- **Nonzero population.** Hardy takes for granted that the population is not empty.
  `sameRatio_next_iff` assumes `p + 2q + r ≠ 0`, and
  `not_sameRatio_next_of_total_eq_zero` shows on the formal distribution `1 : -2 : 1` that the
  hypothesis cannot be dropped. Nonnegativity of `p`, `q`, `r` is not needed for the algebraic
  statements and is assumed only in the stability estimate.
- **"Practically" (p. 49).** The two approximations are stated with explicit error bounds:
  the dominant proportion is within `10⁻⁶` of `2 / 10000` and of twice the initial proportion
  `1 / 10001`, and the recessive proportion is within `10⁻¹¹` of `1 / 100000000`.
- **Stability under small deviations (p. 50).** Hardy's last mathematical paragraph is
  qualitative. `Distribution.abs_next_sub_le` makes it quantitative for normalized
  distributions (`p + 2q + r = 1`): if a distribution of nonnegative numbers deviates from a
  stable one by at most `δ` in each of `p`, `q`, `r`, then its next generation, which is stable
  by `isStable_next`, deviates from the original by at most `4δ`. The constant `4` is what the
  proof gives; the letter states no constant.
- **The recessive case (p. 49).** Hardy keeps the same population `1 : 0 : 10,000` and the
  same letter `A` for brachydactyly in both of his cases. If brachydactyly "were recessive" it
  shows only in the pure variety `AA`, whose proportion in the second generation is
  `p₁ / (p₁ + 2q₁ + r₁) = 1 / 100,020,001`. `Distribution.pureFraction` is therefore
  `p / (p + 2q + r)`, the proportion of `AA`, and not the proportion `r / (p + 2q + r)` of the
  variety `aa`; in particular `dominantFraction + pureFraction` is not `1`. The proportion of
  `aa`, the recessive character when `A` is dominant, is `Distribution.recessiveFraction`; it
  is likewise constant in a stable population (`Distribution.IsStable.recessiveFraction_next`)
  and `dominantFraction + recessiveFraction = 1`.
- **Not formalized.** The closing remarks on non-random mating, sex-linked characters and
  differential fertility, which Hardy sets aside as "irrelevant to the simple issue".
