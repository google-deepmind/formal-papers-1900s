# Zermelo's fixed-choice proof of well-ordering (1904)

Given a choice of one point from each nonempty subset of a set, there is exactly one well-order such that each point is the chosen member of the complement of its predecessors. This package constructs the order from the union of all compatible initial segments; it does not obtain it by invoking the library's existence of an arbitrary well-order.

## Source & Attribution

Ernst Zermelo, *Beweis, daß jede Menge wohlgeordnet werden kann (Aus einem an Herrn Hilbert gerichteten Briefe)*, **Mathematische Annalen 59** (1904), 514–516. [DOI](https://doi.org/10.1007/BF01445300) · [Original printing, Göttingen State and University Library](https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0059/LOG_0040.pdf). Zermelo credits Erhard Schmidt with suggesting the use of a fixed choice assignment. This is the 1904 argument, not his different 1908 proof.

The original 1904 text is public domain; [the University of Freiburg records Zermelo's death in 1953](https://uni-freiburg.de/math-en/history-of-the-institute/). Neither the library's scan nor a translation is redistributed. The Lean formalization is new Apache-2.0 code. Formalization by Yuanhongde Wang with OpenAI GPT-6.2 Astra (Ultra); no endorsement by the original author is claimed.

## Formalization Notes

| Source | Content | Lean declarations |
| --- | --- | --- |
| p. 514, §§1–3 | Choice on nonempty subsets; number of assignments; a labeled well-order obeying the residual-set rule | `Selector`, `assignment_count`, `prior`, `Segment` |
| p. 514, §4 | Single selected point, then the selected point of the complement | `Segment.singleton`, `Segment.append`, `first_two` |
| pp. 514–515, §§5–6 | A comparison of two compatible well-orders is literally label-preserving; common labels have the same predecessors | `Segment.label_initial`, `Segment.principal_comparison`, `Segment.prior_agreement`, `Segment.order_agreement` |
| p. 515, §7(I–IV) | The union carries a coherent, transitive well-order with exactly the local predecessors; it is itself a compatible segment | `covered`, `precedes`, `precedes_iff`, `union_well_order`, `unionSegment` |
| pp. 515–516, §7(V) | A nonempty remainder would extend the union; hence every point occurs, and the chosen order is unique | `covered_eq_univ`, `fixed_assignment`, `well_ordering` |
| p. 516, closing examples | Different assignments can induce one order. Infinite cardinals are alephs, with the printed double/product/square identities. Any two sets are comparable. Choice supplies a point in a product, and representatives bound the size of a partition. | `distinct_assignments_same_order`, `transfinite_corollaries`, `comparable`, `choice_product`, `number_of_parts` |

Each segment is indexed by a type with an injective labeling. Equality of predecessors is equality of *sets in the original carrier*. The global relation is the union of local comparisons, not an arbitrary extension. Accessibility of every point follows by induction in any segment containing it. Transitivity follows from the well-order instance. Two different indexing types for the same labeled order do not count as two different orders on the ambient set.

Mathlib supplies comparison of well-orders by initial-segment embeddings (`InitialSeg.total`) and the standard cardinal arithmetic used in the closing paragraph. We do not reprove those independent background theorems. Existence of an assignment uses classical choice; the paper's philosophical remarks about the foundational status of that principle are not formal assertions about independence. All type-theoretic statements are universe-relative. The empty carrier is allowed, and no point is selected from an empty residual set.

For an independent Coq treatment, see [José Grimm, *Implementation of Bourbaki’s Elements of Mathematics in Coq: Part One, Theory of Sets* (2010)](https://doi.org/10.6092/issn.1972-5787/1899). No Coq source or proof script is incorporated here; this is not a first-formalization claim.

Build with `lake build` from this directory.
