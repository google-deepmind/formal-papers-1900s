# König's equivalence theorem via alternating strings (1906)

Jules König (also known as Gyula or Julius Kőnig), *Sur la théorie des ensembles*, in *Comptes rendus hebdomadaires des séances de l’Académie des sciences*, vol. 143 (1906), session of 9 July, pp. 110–112. Henri Poincaré presented the note; he is not a coauthor. [Original pp. 110–112](https://archive.org/details/comptesrendusheb143acad/page/n115/mode/1up) · [Public-domain volume record](https://commons.wikimedia.org/wiki/File:Comptes_rendus_hebdomadaires_des_s%C3%A9ances_de_l%27Acad%C3%A9mie_des_sciences_(IA_comptesrendusheb143acad).pdf). No scan or transcription is redistributed. The original Lean formalization is Apache-2.0; see `formalization.yaml` for AI assistance.

## The construction

Given injections `f : X → Y` and `g : Y → X`, follow the alternating successor on the disjoint union. On a string beginning in `Y`, match an `X` vertex to its predecessor. On a string beginning in `X` or admitting indefinite continuation to the left, use its successor. This gives an actual equivalence `X ≃ Y`. Mathlib already has an [independent fixed-point proof of Schröder–Bernstein](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/SetTheory/Cardinal/SchroederBernstein.lean); this package neither imports nor calls that theorem. The subject here is König’s specific string construction, not a new mathematical result.

| Source passage | Lean declaration in `Papers.konig_equivalence_strings.Main` |
| --- | --- |
| p. 111, equivalences onto subsets and the two alternating laws | `equivalent_of_parts`, `step`, `step_injective`, `root_inl_iff`, `root_inr_iff` |
| pp. 111–112, directed continuation, common points determining the same whole string | `follows_iff_path`, `sameString_iff_generated`, `intersecting_strings`, `rooted_string`, `root_unique` |
| pp. 111–112, a string begins in either side or extends indefinitely to the left, including periodic ones | `string_classification`, `periodic_string`, `periodic_left_endless` |
| p. 112, matching by the previous or next element; equivalence of the two original sets | `Matches`, `partner_right`, `partner_left`, `equivalence`, `equivalence_spec`, `matching_rule` |

A string is the least undirected equivalence relation containing the successor edges, not just a forward orbit. A rootless string has a predecessor at every vertex, which is unique because the successor is injective; this includes cycles. The directed closure is defined as membership in every successor-closed predicate containing the start. A *nonempty* return is expressed by reachability of the original vertex from its successor; reflexive reachability alone would declare every vertex cyclic.

König asks whether the proof can be understood without the concept of number or complete induction. The matching and its construction do not enumerate vertices by natural numbers. Two independent cross-checks identify the predicate closures with the usual directed finite paths and undirected generated equivalence. They use induction on derivations of these relations and are not used to construct the matching. The matching uses ordinary classical logic and selection of uniquely characterized partners. The explanatory passages about mathematical intuition at the beginning and end are not additional theorems; this is not a metatheorem about logic, independence or choice.

Run `lake build` in this directory with the pinned toolchain.
