# Huntington's simplified definition of a group (1902)

The [formalization metadata](formalization.yaml) identifies the original April 1902 journal version.

## Source & Attribution

This is a Lean formalization of Edward V. Huntington, [*Simplified definition of
a group*](https://doi.org/10.1090/S0002-9904-1902-00898-7), *Bulletin of the
American Mathematical Society* **8** (1902), 296–300. The [original issue,
pp. 296–300](https://archive.org/details/sim_american-mathematical-society-bulletin_1902-04_8/page/n25/mode/2up)
is available as a scan. The article was published in the United States in 1902
and is in the [US public domain](https://guides.library.cornell.edu/copyright/publicdomain).
No manuscript or scans are included. The original Lean code and its documentation
are distributed under the repository's Apache-2.0 license.

## What is proved

The rule is an operation in an ambient type with a distinguished **nonempty
subset**. Its output on two members is initially allowed to fall outside the
subset. In the associativity postulate the two inner products must belong, but
only **one** of the nested products needs to belong. Neither closure nor globally
valid associativity is built into the input. Both are derived on the carrier.

| Source | Lean declarations, in `Papers.huntington_simplified_group` |
| --- | --- |
| pp. 296–297, postulates 1–3 and lemmas 4–5 | [`Postulates`, `rightIdentity_of_at`, `leftIdentity_of_at`](Papers/huntington_simplified_group/Postulates.lean) |
| pp. 297–298, statements 6–10 and the equivalent group definition | [`Postulates.cancellation`, `unique_solutions`, `closed`, `postulates_iff_weber`, `postulates_iff_group`](Papers/huntington_simplified_group/Postulates.lean) |
| p. 298, integer addition and positive rational multiplication | [`additive_postulates`, `positive_rational_mul`](Papers/huntington_simplified_group/Models.lean) |
| p. 299, independence of the three unrestricted postulates, even with closure | [`positive_integer_projections`, `positive_rational_div`](Papers/huntington_simplified_group/Models.lean) |
| pp. 299–300, postulate 11, order-`n` cyclic example, finite closure argument and equivalence to Weber's five conditions | [`HasSize`, `cyclic_example`, `leftSolvable_closed_of_finite`, `finite_definitions_iff`](Papers/huntington_simplified_group/Finite.lean) |
| pp. 299–300, independence of the four- and five-postulate finite definitions for **every** `n > 2` | [`finite_projection_models`, `swappedSum_model`, `unclosed_model`, `infinite_countermodel`](Papers/huntington_simplified_group/Finite.lean) |

## Formalization Notes

The group on the subtype has exactly the specified multiplication, not simply
an abstract isomorphic copy. The proof first constructs the two-sided identity
and inverses, then deduces closure: for a right-division witness
`c ∘ b⁻¹ = a`, the two nestings force `a ∘ b = c`. This gives a different
proof order for Huntington's statements 6–10. Extending the rule arbitrarily
on inputs outside the subset does not strengthen the hypotheses: associativity only
tests an outer multiplication when both of its arguments are known to belong.

The finite countermodels use the paper's rules: the two projections, ordinary
unclosed addition on the first `n` positive integers, integer addition for
failure of the order condition, and cyclic addition with **output labels 1 and
2 swapped** for failure of associativity. `Fin n` labels the cyclic residue
of the printed `n` by zero. A simpler distinguishing triple (residues
`0,0,1`) works in the very same swapped table for all `n > 2`. A bijection
with `Fin n`, rather than a bare equality of natural-valued cardinalities,
expresses finite order even when testing an infinite countermodel.

## Build and independent checks

The package pins Lean and PaperLib to `v4.37.0`. Run `lake build` in this
directory to check all three modules, then use the [upstream verification
workflow](https://github.com/google-deepmind/formal-papers/blob/v4.37.0/CONTRIBUTING.md)
for the module, linter, and axiom audits. The [machine-readable metadata](formalization.yaml)
records the source, theorem names, and AI assistance.
