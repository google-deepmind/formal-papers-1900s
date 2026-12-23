# One Vote, One Value

This package formalizes Francis Galton's letter in *Nature* **75** (1907), p. 414.
The [source metadata](formalization.yaml) fixes the version. All ranks in Lean
are zero-based, while the paper numbers slips from one.

## Source & Attribution

Francis Galton, [*One Vote, One Value*](https://doi.org/10.1038/075414a0),
28 February 1907. An [institutional scan of the original page](https://web.mit.edu/curhan/www/docs/Articles/15341_Readings/Collective_Intelligence/Galton_1907_One_Vote_One_Value.pdf)
shows the complete letter in the left column, ending at the author's signature.
The adjacent letters are different works. The 1907 text is in the public domain:
its U.S. term has expired, and [Galton died in 1911](https://doi.org/10.1038/086092a0).
The independently written Lean and documentation are under Apache-2.0.
No scan, transcription or endorsement by the author is included.

## Source map

All declarations below are in `Papers.galton_one_vote_one_value`
([source](Papers/galton_one_vote_one_value/Main.lean)).

| Source, p. 414 | Formal counterpart |
| --- | --- |
| Each voter has equal authority; voting slips are sorted | `below`, `above`, `Unopposed`, `unopposed_perm`, `rank`, `rank_mono`, `rank_cut` |
| One extreme vote gives greater influence on the arithmetic mean | `mean_change` gives the exact response; `any_mean_displacement` treats unrestricted rational estimates |
| An odd ballot has one middle value; every other proposal has a strict majority on one side | `unopposed_iff_interval`, `odd_unique` |
| The even-ballot central positions; average them for the proposed jury/council rule | `even_interval`, `midpoint_unopposed` |
| The examples with 11, 99, 12 and 100 voters | `printed_ranks` (respectively 6/6, 50/50, 6/7 and 50/51 in one-based numbering) |
| Equal numbers of objections on opposite sides | `distinct_rank_counts`, `balanced_between`; `tied_ballots` illustrates the qualification |
| Uniqueness versus selection on an even ballot | `even_nonunique` |

## Formalization Notes

* A vote is one entry in an unsorted list, not a distinct monetary amount. Above and
  below are strict. An estimate equal to the proposed award counts on neither side.
  The rank theorems require a nonempty electorate. No assumption of independent
  random votes is needed: the subsequent deliberation and approval are procedural
  recommendations, not probability assertions.
* With an even number of votes the neutrality criterion gives the **whole closed
  interval** between the central entries; averaging them selects a representative
  rather than following from strict-majority neutrality alone. Distinct adjacent
  central entries put exactly half the voters on each side of every interior point.
* The statement about exactly balanced objections holds at the middle of an odd
  list of distinct estimates. With repeated values uniqueness still holds for an
  odd number of votes, but exact equality of strict counts can fail: for 0, 0, 1
  the central amount 0 has zero slips below and one above. With two votes 0 and 2,
  0, 1, and 2 all pass the majority test. None of this requires a tie-breaking vote.
* `rank` reads an entry of Lean's `List.mergeSort`; the rank/count equivalences
  are the list formulation of the familiar finite order-statistic identities.
  The corresponding finite-tuple API is [`TauCeti.orderStatistic_lt_iff` and
  `orderStatistic_le_iff`](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/Data/Fin/Tuple/OrderStatistic.lean).
  Here lists let the sorted-slips procedure and the exact examples with repeated
  votes be evaluated directly, with no probability measure or sampler.
* The ordered-statistic characterization is general over a linearly ordered type.
  To interpret Galton's monetary means we use exact rational amounts; unbounded
  displacement assumes the replacing estimate is itself unrestricted. This is
  distinct from any claim about the legal rules governing a jury.
