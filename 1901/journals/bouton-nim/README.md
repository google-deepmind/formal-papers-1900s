# Nim, A Game with a Complete Mathematical Theory

> This formalization is of the published five-page article by C. L. Bouton, [DOI 10.2307/1967631](https://doi.org/10.2307/1967631). Version and source rights are recorded in [formalization.yaml](formalization.yaml).

One move reduces exactly one heap, possibly to zero. Bouton's binary-column rule is proved against optimal play defined independently by well-founded recursion on the total number of counters. Both last-counter-wins and last-counter-loses play are covered for every finite list of heaps.

## Source & Attribution

Charles L. Bouton, *Nim, A Game with a Complete Mathematical Theory*, **Annals of Mathematics**, second series, vol. 3 (1901–1902), 35–39. [Journal record and rights information](https://www.jstor.org/stable/1967631); [page images](https://sites.ualberta.ca/~hayward/cgt/asn/bouton1901.pdf). A [contemporary account](https://doi.org/10.1038/065262a0) identifies the article with the October 1901 issue; the journal's digitized volume spans two years.

The original article is in the public domain (first published in 1901; JSTOR identifies the issue as public domain). The Lean code is an independently written Apache-2.0 adaptation by Yuanhongde Wang with autonomous OpenAI GPT-6.2 Astra (Max) assistance. No facsimile, manuscript, or third-party proof-assistant code is included; no endorsement is represented. The package uses Mathlib's highest-differing-bit lemma and symmetric-power counts rather than copying an existing Nim proof.

## Source-to-Lean map

All listed declarations belong to `Papers.bouton_nim`. The entry point is `Papers.bouton_nim.Main`.

| Source | Source content | Lean declarations |
| --- | --- | --- |
| §1, p. 35 | Legal moves and normal terminal convention | `StepAt`, `Move`, `StepAt.sum_lt`, `losing` |
| §2, pp. 35–37 | Even column sums, unique third heap, prohibition of a safe-to-safe move (Theorem I), and safe reply on a different heap (Theorem II) | `columnOnes`, `normal_iff_even_columns`, `three_safe_iff`, `StepAt.nim_ne`, `different_heap_reply`, `losing_normal_iff` |
| §2, p. 36 | Nine, five, twelve and the two displayed moves | `source_play` |
| §3, pp. 37–38 | Number of initial and safe combinations, the second player's probability, and the first player's odds | `samples`, `safeSamples`, `mem_safeSamples`, `pair_fiber`, `six_mul_safe`, `six_mul_samples`, `source_counts`, `source_probability`, `source_odds` |
| §4, p. 38 | The 35 unordered positive safe triples with all entries below 16; the 15 additional nonterminal triples with a zero | `historicalTable`, `historicalTable_length`, `historicalTable_complete`, `zero_heap_iff` |
| §5, pp. 38–39 | Normal play on any finite number of piles | `move_to_smaller`, `different_heap_reply`, `losing_normal_iff`, `normal_iff_even_columns` |
| §6, p. 39 | Last-counter-loses play; the two explicit responses; odd versus even singleton endgames for any pile count | `crossing`, `losing_misere_iff`, `terminal_exception`, `small_misere_iff`, `source_misere_replies` |

## Formalization Notes

- “Safe” means the player **about to move** loses with optimal play. A move is indexed by its heap; different indices remain distinguishable even if their values coincide. Theorem II refers to a different index, not merely to a different list of values. The always-decreasing total excludes draws.
- The original chance formula counts **unordered** multisets of three **positive** pile sizes, each strictly below `2^n`, with **repetitions allowed**. Uniformity on those combinations reproduces the printed formula. It is not the uniform ordered model obtained by independently drawing three sizes; one cannot simply divide all ordered triples by six because some have repeats. Safe positive triples, specifically, have no repetition, and each is counted six times by ordered pairs of unequal piles.
- The formal counts use `n = k+1`. With `h = 2^k` and `N = 2h`, the second player's probability is `(h-1)/(h*(N+1))`. For `n ≥ 2`, first-player odds against the second are `N+2+3/(h-1)` to one. The `n=1` sample has no normal safe position and hence no finite such odds. For `n=4` the normal count is 35 out of 680, not 35 out of the number of possible ordered draws.
- Positions with a zero pile are allowed during play but excluded from §3's initial sample. The additional 15 nonterminal positions in §4 are precisely `(0,j,j)` for `1 ≤ j ≤ 15`. The empty position is losing for the next player in normal play and winning for that player in misère play; it is not an additional positive starting position.
- The optional comparison `misere_count_eq_safe_succ` follows by combining the §3 sample with the §6 classification. Bouton does not give a separate probability formula for the modified game. Of the positive starts, only `(1,1,1)` changes status; the other exceptions contain a zero.
- Historical and bibliographic comments and elementary prose about writing decimal 9 as binary 1001 do not introduce additional game-theoretic assumptions.

## Verification

Use the pinned Lean 4.37.0 toolchain, fetch the ordinary dependency cache, then run the repository entry points:

```sh
lake exe cache get
lake build --no-ansi -q
lake exe runLinter --no-build "Papers.bouton_nim"
lake exe module-system "Papers.bouton_nim"
lake exe axioms --root Papers
python3 .lake/packages/PaperLib/scripts/period_ci.py check-static --paper-dir .
```
