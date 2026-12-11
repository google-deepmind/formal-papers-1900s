/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic

/-!
# Mendelian Proportions in a Mixed Population (Hardy 1908)

Formalization of G. H. Hardy, *Mendelian Proportions in a Mixed Population*, Science, N. S.
vol. 28, no. 706 (10 July 1908), pp. 49–50 (DOI: `10.1126/science.28.706.49`), over an arbitrary
linearly ordered field `K` under the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). This letter is the source of the Hardy–Weinberg law.

## Main definitions

- `Genotype`, `Distribution`: the three varieties `AA`, `Aa`, `aa` and a distribution `p : 2q : r`
  of a population among them (p. 49).
- `Distribution.weight`, `offspring`: the number of individuals of each variety and Mendel's law
  for the offspring of a pair of parents, the entries of Hardy's "multiplication table" (p. 49).
- `Distribution.next`: the next generation `(p + q)² : 2(p + q)(q + r) : (q + r)²` (p. 49).
- `Distribution.SameRatio`: two distributions are "as" one another, that is, proportional (p. 49).
- `Distribution.IsStable`: Hardy's stability condition `q² = pr` (pp. 49–50).

## Main results

- `sum_weight_mul_weight_mul_offspring`: under random mating with equal fertility the offspring
  are distributed as `next` (the "mathematics of the multiplication-table type", p. 49).
- `sameRatio_next_iff`: the distribution is unchanged in the next generation exactly when
  `q² = pr` (p. 49).
- `isStable_next`, `sameRatio_next_next`: `q₁² = p₁r₁` whatever `p`, `q`, `r` are, so the
  distribution continues unchanged after the second generation (p. 49).
- `brachydactyly_next`, `brachydactyly_dominant`, `brachydactyly_recessive`: Hardy's numerical
  instance `1 : 0 : 10000` (p. 49).
- `dominantFraction_next`, `pureFraction_next`: in a stable distribution neither a dominant
  character nor a recessive one, which shows only in the pure variety `AA`, changes its
  proportion (p. 49).
- `recessiveFraction_next`: nor does the recessive character `a`, which shows in the variety
  `aa`, when `A` is dominant (p. 49).
- `abs_next_sub_le`: a small deviation from a stable distribution gives, at the next generation,
  a stable distribution differing but slightly from the original (p. 50).
- `isStable_one_two_one`: the ratio `1 : 2 : 1` is stable (postscript, p. 50).
-/

public section

namespace Papers.hardy_mendelian_proportions_1908

open Finset

/-- The three varieties of a pair `Aa` of Mendelian characters: pure dominants `AA`,
heterozygotes `Aa` and pure recessives `aa` (Hardy 1908, p. 49). -/
inductive Genotype
  /-- Pure dominants `AA`. -/
  | AA
  /-- Heterozygotes `Aa`. -/
  | Aa
  /-- Pure recessives `aa`. -/
  | aa
  deriving DecidableEq

instance : Fintype Genotype :=
  ⟨{.AA, .Aa, .aa}, fun g ↦ by cases g <;> simp⟩

/-- A sum over the three varieties, written out. -/
theorem sum_genotype {M : Type*} [AddCommMonoid M] (f : Genotype → M) :
    ∑ g, f g = f .AA + f .Aa + f .aa := by
  rw [show (univ : Finset Genotype) = {.AA, .Aa, .aa} from rfl]
  simp [add_assoc]

variable {K : Type*} [Field K]

/-- A distribution of a population among the three varieties: the numbers of pure dominants,
heterozygotes and pure recessives are as `p : 2q : r` (Hardy 1908, p. 49). -/
@[ext]
structure Distribution (K : Type*) where
  /-- The number of pure dominants `AA`. -/
  p : K
  /-- Half the number of heterozygotes `Aa`. -/
  q : K
  /-- The number of pure recessives `aa`. -/
  r : K

namespace Distribution

/-- The number of individuals of each variety in the distribution `p : 2q : r`. -/
@[expose] def weight (d : Distribution K) : Genotype → K
  | .AA => d.p
  | .Aa => 2 * d.q
  | .aa => d.r

/-- The size `p + 2q + r` of the population. -/
@[expose] def total (d : Distribution K) : K := d.p + 2 * d.q + d.r

/-- The distribution of the next generation,
`(p + q)² : 2(p + q)(q + r) : (q + r)²` (Hardy 1908, p. 49). -/
@[expose] def next (d : Distribution K) : Distribution K where
  p := (d.p + d.q) ^ 2
  q := (d.p + d.q) * (d.q + d.r)
  r := (d.q + d.r) ^ 2

/-- Two distributions are "as" one another: their numbers are in the same ratio, that is, the
second is a nonzero multiple of the first (Hardy 1908, p. 49). -/
@[expose] def SameRatio (d e : Distribution K) : Prop :=
  ∃ c : K, c ≠ 0 ∧ e.p = c * d.p ∧ e.q = c * d.q ∧ e.r = c * d.r

/-- Hardy's condition `q² = pr` for a distribution to be "stable" (Hardy 1908, pp. 49–50). -/
@[expose] def IsStable (d : Distribution K) : Prop := d.q ^ 2 = d.p * d.r

/-- The proportion of the population showing the character `A` when `A` is dominant: pure
dominants and heterozygotes together. -/
@[expose] def dominantFraction (d : Distribution K) : K := (d.p + 2 * d.q) / d.total

/-- The proportion of pure `AA` individuals. This is the proportion of the population showing
the character `A` in Hardy's second case, where `A` "were recessive" and so shows only in the
pure variety; the distribution `p : 2q : r` is the same in both of his cases (Hardy 1908,
p. 49). It is not the proportion of the variety `aa`, which is `r / (p + 2q + r)`. -/
@[expose] def pureFraction (d : Distribution K) : K := d.p / d.total

/-- The proportion of pure recessives `aa`: the proportion of the population showing the
recessive character `a` when `A` is dominant. -/
@[expose] def recessiveFraction (d : Distribution K) : K := d.r / d.total

/-- When `A` is dominant, every individual shows either `A` or the recessive character `a`. -/
theorem dominantFraction_add_recessiveFraction {d : Distribution K} (hd : d.total ≠ 0) :
    d.dominantFraction + d.recessiveFraction = 1 := by
  rw [dominantFraction, recessiveFraction, ← add_div]
  exact div_self hd

end Distribution

/-- Mendel's law: the proportion of offspring of each variety from a pair of parents of given
varieties. These are the entries of the "multiplication table" (Hardy 1908, p. 49). -/
@[expose] def offspring : Genotype → Genotype → Genotype → K
  | .AA, .AA, .AA => 1
  | .AA, .Aa, .AA => 1 / 2
  | .AA, .Aa, .Aa => 1 / 2
  | .Aa, .AA, .AA => 1 / 2
  | .Aa, .AA, .Aa => 1 / 2
  | .AA, .aa, .Aa => 1
  | .aa, .AA, .Aa => 1
  | .Aa, .Aa, .AA => 1 / 4
  | .Aa, .Aa, .Aa => 1 / 2
  | .Aa, .Aa, .aa => 1 / 4
  | .Aa, .aa, .Aa => 1 / 2
  | .Aa, .aa, .aa => 1 / 2
  | .aa, .Aa, .Aa => 1 / 2
  | .aa, .Aa, .aa => 1 / 2
  | .aa, .aa, .aa => 1
  | _, _, _ => 0

/-! ### 1. The next generation (p. 49) -/

section NextGeneration

variable [NeZero (2 : K)]

/-- Every pair of parents produces offspring whose proportions sum to one. -/
theorem sum_offspring (g₁ g₂ : Genotype) : ∑ g, offspring (K := K) g₁ g₂ g = 1 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  cases g₁ <;> cases g₂ <;> simp only [sum_genotype, offspring] <;> field_simp <;> norm_num

/-- **The multiplication table** (Hardy 1908, p. 49). When mating is random, the sexes are evenly
distributed among the three varieties and all are equally fertile, the pairs of parents of
varieties `g₁`, `g₂` are as `weight g₁ * weight g₂`, and summing their offspring by Mendel's law
gives the next generation `(p + q)² : 2(p + q)(q + r) : (q + r)²`. -/
theorem sum_weight_mul_weight_mul_offspring (d : Distribution K) (g : Genotype) :
    ∑ g₁, ∑ g₂, d.weight g₁ * d.weight g₂ * offspring g₁ g₂ g = d.next.weight g := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  cases g <;>
    simp only [sum_genotype, offspring, Distribution.weight, Distribution.next] <;>
    field_simp <;> ring

end NextGeneration

namespace Distribution

/-- The next generation has size `(p + 2q + r)²` in the units in which the pairs of parents are
counted. -/
theorem total_next (d : Distribution K) : d.next.total = d.total ^ 2 := by
  simp only [total, next]
  ring

/-! ### 2. The condition `q² = pr` (p. 49) -/

/-- "The condition for this is `q² = pr`" (Hardy 1908, p. 49): a population of nonzero size has
the same distribution in the next generation exactly when `q² = pr`. -/
theorem sameRatio_next_iff {d : Distribution K} (hd : d.total ≠ 0) :
    d.SameRatio d.next ↔ d.IsStable := by
  constructor
  · rintro ⟨c, -, hp, hq, hr⟩
    have hc : d.total ^ 2 = c * d.total := by
      rw [← total_next]
      simp only [total, hp, hq, hr]
      ring
    have hc' : c = d.total := by
      have : d.total * (d.total - c) = 0 := by linear_combination hc
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hd
      · exact (sub_eq_zero.mp h).symm
    simp only [next, hc', total] at hp
    simp only [IsStable]
    linear_combination hp
  · intro h
    simp only [IsStable] at h
    refine ⟨d.total, hd, ?_, ?_, ?_⟩ <;> simp only [next, total]
    · linear_combination h
    · linear_combination -h
    · linear_combination h

/-- "`q₁² = p₁r₁`, whatever the values of `p`, `q`, and `r` may be" (Hardy 1908, p. 49). -/
theorem isStable_next (d : Distribution K) : d.next.IsStable := by
  simp only [IsStable, next]
  ring

/-- A stable distribution reproduces itself up to the factor `p + 2q + r`. -/
theorem IsStable.next_eq {d : Distribution K} (h : d.IsStable) :
    d.next = ⟨d.total * d.p, d.total * d.q, d.total * d.r⟩ := by
  simp only [IsStable] at h
  ext <;> simp only [next, total]
  · linear_combination h
  · linear_combination -h
  · linear_combination h

/-- A stable distribution normalized to `p + 2q + r = 1` is reproduced exactly. -/
theorem IsStable.next_eq_self {d : Distribution K} (h : d.IsStable) (h1 : d.total = 1) :
    d.next = d := by
  rw [h.next_eq, h1]
  ext <;> simp

/-- "The distribution will in any case continue unchanged after the second generation"
(Hardy 1908, p. 49): for a population of nonzero size, the third generation is distributed as the
second, whatever the first was. -/
theorem sameRatio_next_next {d : Distribution K} (hd : d.total ≠ 0) :
    d.next.SameRatio d.next.next :=
  (sameRatio_next_iff (by rw [total_next]; exact pow_ne_zero 2 hd)).mpr d.isStable_next

/-! ### 3. Dominant and recessive characters do not spread or die out (p. 49) -/

/-- In a stable distribution of nonzero size a dominant character keeps its proportion: it shows
no "tendency to spread over a whole population" (Hardy 1908, p. 49). -/
theorem IsStable.dominantFraction_next {d : Distribution K} (h : d.IsStable) (hd : d.total ≠ 0) :
    d.next.dominantFraction = d.dominantFraction := by
  rw [dominantFraction, dominantFraction, total_next, h.next_eq]
  field_simp

/-- In a stable distribution of nonzero size the pure variety `AA`, and so a character `A` that
is recessive, keeps its proportion: it does not "tend to die out" (Hardy 1908, p. 49). -/
theorem IsStable.pureFraction_next {d : Distribution K} (h : d.IsStable) (hd : d.total ≠ 0) :
    d.next.pureFraction = d.pureFraction := by
  rw [pureFraction, pureFraction, total_next, h.next_eq]
  field_simp

/-- In a stable distribution of nonzero size the recessive character `a`, shown by the pure
recessives `aa`, keeps its proportion: "a recessive" does not "tend to die out" (Hardy 1908,
p. 49). -/
theorem IsStable.recessiveFraction_next {d : Distribution K} (h : d.IsStable) (hd : d.total ≠ 0) :
    d.next.recessiveFraction = d.recessiveFraction := by
  rw [recessiveFraction, recessiveFraction, total_next, h.next_eq]
  field_simp

/-- From the second generation on, the proportion of a dominant character is constant. -/
theorem dominantFraction_next_next {d : Distribution K} (hd : d.total ≠ 0) :
    d.next.next.dominantFraction = d.next.dominantFraction :=
  d.isStable_next.dominantFraction_next (by rw [total_next]; exact pow_ne_zero 2 hd)

/-- From the second generation on, the proportion of the pure variety `AA`, and so of a
character `A` that is recessive, is constant. -/
theorem pureFraction_next_next {d : Distribution K} (hd : d.total ≠ 0) :
    d.next.next.pureFraction = d.next.pureFraction :=
  d.isStable_next.pureFraction_next (by rw [total_next]; exact pow_ne_zero 2 hd)

/-- From the second generation on, the proportion of the pure recessives `aa` is constant. -/
theorem recessiveFraction_next_next {d : Distribution K} (hd : d.total ≠ 0) :
    d.next.next.recessiveFraction = d.next.recessiveFraction :=
  d.isStable_next.recessiveFraction_next (by rw [total_next]; exact pow_ne_zero 2 hd)

end Distribution

/-! ### 4. Hardy's numerical instance (p. 49) -/

section Brachydactyly

/-- Hardy's instance: pure brachydactylous and pure normal persons in the ratio `1 : 10000`, so
`p = 1`, `q = 0`, `r = 10000` (Hardy 1908, p. 49). -/
@[expose] def brachydactyly : Distribution ℚ := ⟨1, 0, 10000⟩

/-- "`p₁ = 1`, `q₁ = 10,000`, `r₁ = 100,000,000`" (Hardy 1908, p. 49). -/
theorem brachydactyly_next : brachydactyly.next = ⟨1, 10000, 100000000⟩ := by
  ext <;> norm_num [brachydactyly, Distribution.next]

/-- The initial population is not stable, so the hypothesis of stability is not vacuous and the
first generation really does change. -/
theorem brachydactyly_not_isStable : ¬ brachydactyly.IsStable := by
  norm_num [brachydactyly, Distribution.IsStable]

/-- "If brachydactyly is dominant, the proportion of brachydactylous persons in the second
generation is `20,001 : 100,020,001`" (Hardy 1908, p. 49). -/
theorem brachydactyly_dominant :
    brachydactyly.next.dominantFraction = 20001 / 100020001 := by
  norm_num [brachydactyly_next, Distribution.dominantFraction, Distribution.total]

/-- "... or practically `2 : 10,000`, twice that in the first generation" (Hardy 1908, p. 49):
the proportion is within one part in a million of `2 / 10000`, and of twice the initial
proportion `1 / 10001`. -/
theorem brachydactyly_dominant_approx :
    |brachydactyly.next.dominantFraction - 2 / 10000| < 1 / 1000000 ∧
      |brachydactyly.next.dominantFraction - 2 * brachydactyly.dominantFraction| <
        1 / 1000000 := by
  have h0 : brachydactyly.dominantFraction = 1 / 10001 := by
    norm_num [brachydactyly, Distribution.dominantFraction, Distribution.total]
  rw [brachydactyly_dominant, h0]
  constructor <;> rw [abs_lt] <;> constructor <;> norm_num

/-- "If, on the other hand, brachydactyly were recessive, the proportion in the second generation
would be `1 : 100,020,001`" (Hardy 1908, p. 49). -/
theorem brachydactyly_recessive :
    brachydactyly.next.pureFraction = 1 / 100020001 := by
  norm_num [brachydactyly_next, Distribution.pureFraction, Distribution.total]

/-- "... or practically `1 : 100,000,000`" (Hardy 1908, p. 49). -/
theorem brachydactyly_recessive_approx :
    |brachydactyly.next.pureFraction - 1 / 100000000| < 1 / 100000000000 := by
  rw [brachydactyly_recessive]
  norm_num [abs_lt]

/-- "This proportion will afterwards have no tendency whatever to increase" (Hardy 1908, p. 49):
in the third generation the dominant proportion is still `20,001 : 100,020,001`. -/
theorem brachydactyly_dominant_next :
    brachydactyly.next.next.dominantFraction = 20001 / 100020001 := by
  rw [Distribution.dominantFraction_next_next (by norm_num [brachydactyly, Distribution.total]),
    brachydactyly_dominant]

/-- "This proportion would afterwards have no tendency to decrease" (Hardy 1908, p. 49): in the
third generation the recessive proportion is still `1 : 100,020,001`. -/
theorem brachydactyly_recessive_next :
    brachydactyly.next.next.pureFraction = 1 / 100020001 := by
  rw [Distribution.pureFraction_next_next (by norm_num [brachydactyly, Distribution.total]),
    brachydactyly_recessive]

/-- Mr. Yule's expectation of "three brachydactylous persons to one normal" fails: the stable
proportion of the dominant character in Hardy's instance is not `3 / 4`. -/
theorem brachydactyly_dominant_ne_three_quarters :
    brachydactyly.next.dominantFraction ≠ 3 / 4 := by
  rw [brachydactyly_dominant]
  norm_num

end Brachydactyly

/-! ### 5. Stability under small deviations (p. 50) -/

namespace Distribution

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- Products of nearby factors in `[0, 1]` are nearby. -/
private theorem abs_mul_sub_mul_le {x₁ y₁ x₂ y₂ ε : K} (hx : |x₁ - x₂| ≤ ε) (hy : |y₁ - y₂| ≤ ε)
    (hy0 : 0 ≤ y₁) (hy1 : y₁ ≤ 1) (hx0 : 0 ≤ x₂) (hx1 : x₂ ≤ 1) :
    |x₁ * y₁ - x₂ * y₂| ≤ 2 * ε := by
  have h : x₁ * y₁ - x₂ * y₂ = (x₁ - x₂) * y₁ + (y₁ - y₂) * x₂ := by ring
  have hε : 0 ≤ ε := (abs_nonneg _).trans hx
  rw [h]
  calc |(x₁ - x₂) * y₁ + (y₁ - y₂) * x₂| ≤ |(x₁ - x₂) * y₁| + |(y₁ - y₂) * x₂| := abs_add_le _ _
    _ = |x₁ - x₂| * y₁ + |y₁ - y₂| * x₂ := by
      rw [abs_mul, abs_mul, abs_of_nonneg hy0, abs_of_nonneg hx0]
    _ ≤ ε * 1 + ε * 1 := add_le_add (mul_le_mul hx hy1 hy0 hε) (mul_le_mul hy hx1 hx0 hε)
    _ = 2 * ε := by ring

/-- **Stability** (Hardy 1908, p. 50). Let `d` be a stable distribution, normalized so that
`p + 2q + r = 1`, and let `e` be a normalized distribution of nonnegative numbers that deviates
from it by at most `δ` in each of `p`, `q`, `r`. Then the next generation `e.next`, which is
again stable by `isStable_next`, differs from the original `d` by at most `4δ` in each of
`p`, `q`, `r`: it "differ[s] but slightly from the original distribution". -/
theorem abs_next_sub_le {d e : Distribution K} {δ : K} (hd : d.IsStable) (hd1 : d.total = 1)
    (hdp : 0 ≤ d.p) (hdq : 0 ≤ d.q) (hdr : 0 ≤ d.r)
    (he1 : e.total = 1) (hep : 0 ≤ e.p) (heq : 0 ≤ e.q) (her : 0 ≤ e.r)
    (hp : |e.p - d.p| ≤ δ) (hq : |e.q - d.q| ≤ δ) (hr : |e.r - d.r| ≤ δ) :
    |e.next.p - d.p| ≤ 4 * δ ∧ |e.next.q - d.q| ≤ 4 * δ ∧ |e.next.r - d.r| ≤ 4 * δ := by
  have hself := hd.next_eq_self hd1
  simp only [total] at hd1 he1
  -- Write `a = p + q` and `b = q + r` for the two gamete frequencies; `a + b = 1`.
  have ha : |(e.p + e.q) - (d.p + d.q)| ≤ 2 * δ := by
    have h : (e.p + e.q) - (d.p + d.q) = (e.p - d.p) + (e.q - d.q) := by ring
    rw [h]
    exact (abs_add_le _ _).trans (by linarith)
  have hb : |(e.q + e.r) - (d.q + d.r)| ≤ 2 * δ := by
    have h : (e.q + e.r) - (d.q + d.r) = (e.q - d.q) + (e.r - d.r) := by ring
    rw [h]
    exact (abs_add_le _ _).trans (by linarith)
  have key (x₁ y₁ x₂ y₂ : K) (hx : |x₁ - x₂| ≤ 2 * δ) (hy : |y₁ - y₂| ≤ 2 * δ)
      (hy0 : 0 ≤ y₁) (hy1 : y₁ ≤ 1) (hx0 : 0 ≤ x₂) (hx1 : x₂ ≤ 1) :
      |x₁ * y₁ - x₂ * y₂| ≤ 4 * δ :=
    (abs_mul_sub_mul_le hx hy hy0 hy1 hx0 hx1).trans_eq (by ring)
  rw [← hself]
  simp only [next, pow_two]
  exact ⟨key _ _ _ _ ha ha (by linarith) (by linarith) (by linarith) (by linarith),
    key _ _ _ _ ha hb (by linarith) (by linarith) (by linarith) (by linarith),
    key _ _ _ _ hb hb (by linarith) (by linarith) (by linarith) (by linarith)⟩

end Distribution

/-! ### 6. The ratio `1 : 2 : 1` and non-vacuity (postscript, p. 50) -/

/-- "The 'stability' of the particular ratio `1 : 2 : 1`" (Hardy 1908, postscript, p. 50): here
`p = 1`, `q = 1`, `r = 1`. -/
theorem isStable_one_two_one : (⟨1, 1, 1⟩ : Distribution ℚ).IsStable := by
  norm_num [Distribution.IsStable]

/-- A stable distribution other than `1 : 2 : 1`: stability does not single out Yule's ratio. -/
theorem isStable_one_four_four : (⟨1, 2, 4⟩ : Distribution ℚ).IsStable := by
  norm_num [Distribution.IsStable]

/-- The hypothesis of nonzero size in `sameRatio_next_iff` cannot be dropped: the formal
distribution `1 : -2 : 1` satisfies `q² = pr` but its next generation is `0 : 0 : 0`, which is
not in the same ratio. -/
theorem not_sameRatio_next_of_total_eq_zero :
    (⟨1, -1, 1⟩ : Distribution ℚ).IsStable ∧
      ¬ (⟨1, -1, 1⟩ : Distribution ℚ).SameRatio (⟨1, -1, 1⟩ : Distribution ℚ).next := by
  refine ⟨by norm_num [Distribution.IsStable], ?_⟩
  rintro ⟨c, hc, hp, -, -⟩
  norm_num [Distribution.next] at hp
  exact hc hp.symm

end Papers.hardy_mendelian_proportions_1908
