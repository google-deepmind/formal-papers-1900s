/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

/- Source: Francis Galton, "One Vote, One Value", Nature 75 (1907), p. 414,
doi:10.1038/075414a0. The original letter is in the public domain.
This is an independent formalization, not an endorsement by the author.
-/

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.List.Sort
public import Mathlib.Tactic.Linarith

/-!
# One vote, one value

A ballot is a list of equally weighted estimates, not assumed to be sorted or distinct.
A proposed estimate is rejected if strictly more than half the voters lie on one
side. Galton's jury rule uses rational amounts and the midpoint of the central pair.
All ranks in this file are zero-based.
-/

@[expose] public section

namespace Papers.galton_one_vote_one_value

variable {α : Type*} [LinearOrder α]

/-- Number of voters whose estimate is strictly below a proposed award. -/
def below (v : List α) (x : α) : ℕ := (v.filter (· < x)).length

/-- Number of voters whose estimate is strictly above a proposed award. -/
def above (v : List α) (x : α) : ℕ := (v.filter (x < ·)).length

/-- Neither direction of objection commands a strict majority. -/
def Unopposed (v : List α) (x : α) : Prop :=
  2 * below v x ≤ v.length ∧ 2 * above v x ≤ v.length

/-- One equal vote per entry: permuting the submitted slips changes no decision. -/
theorem unopposed_perm {v w : List α} (h : v.Perm w) (x : α) :
    Unopposed v x ↔ Unopposed w x := by
  unfold Unopposed below above
  rw [(h.filter (fun a => decide (a < x))).length_eq,
    (h.filter (fun a => decide (x < a))).length_eq, h.length_eq]

/-- The value of the slip at zero-based rank `i` after arranging all the estimates. -/
def rank (v : List α) (i : Fin v.length) : α :=
  (v.mergeSort (· ≤ ·))[i.val]'(by simp)

/-- Reading ranks in order can never decrease the reported monetary amount. -/
theorem rank_mono (v : List α) : Monotone (rank v) := by
  intro i j hij
  exact (v.sortedLE_mergeSort).getElem_le_getElem_of_le hij

private theorem sorted_filter_cut (s : List α) (hs : s.Pairwise (· ≤ ·))
    (p : α → Bool) (down : ∀ {a b : α}, a ≤ b → p b = true → p a = true)
    (i : ℕ) (hi : i < s.length) : i < (s.filter p).length ↔ p s[i] = true := by
  induction s generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    obtain ⟨hd, ht⟩ := List.pairwise_cons.mp hs
    by_cases ha : p a = true
    · cases i with
      | zero => simp [ha]
      | succ i =>
        have hj : i < t.length := by simpa using hi
        simpa [ha] using ih ht i hj
    · have hnone : ∀ b ∈ t, ¬ p b = true :=
        fun b hb hp => ha (down (hd b hb) hp)
      have hempty := List.filter_eq_nil_iff.mpr hnone
      cases i with
      | zero => simp [ha, hempty]
      | succ i =>
        have hj : i < t.length := by simpa using hi
        have hh := hnone (t[i]) (List.getElem_mem hj)
        simp [ha, hempty, hh]

/-- A downward-closed test on the sorted `i`th vote is passed precisely when at
least `i+1` of the original, unsorted slips pass the test. -/
private theorem ballot_filter_cut (v : List α) (i : Fin v.length)
    (p : α → Bool) (down : ∀ {a b : α}, a ≤ b → p b = true → p a = true) :
    i.val < (v.filter p).length ↔ p (rank v i) = true := by
  have h := sorted_filter_cut (v.mergeSort (· ≤ ·)) v.sortedLE_mergeSort.pairwise p
    down i.val (by simp)
  rwa [((List.mergeSort_perm v (· ≤ ·)).filter p).length_eq] at h

/-- Rank semantics for the two distinct strict objections, including ties. -/
theorem rank_cut (v : List α) (x : α) (i : Fin v.length) :
    (i.val < below v x ↔ rank v i < x) ∧
    (i.val < v.length - above v x ↔ rank v i ≤ x) := by
  have hl := ballot_filter_cut v i (fun y => decide (y < x)) (by
    intro a b h hp; simpa using lt_of_le_of_lt h (of_decide_eq_true hp))
  have he := ballot_filter_cut v i (fun y => decide (y ≤ x)) (by
    intro a b h hp; simpa using h.trans (of_decide_eq_true hp))
  have hsum : v.length = (v.filter (· ≤ x)).length + above v x := by
    have hcomp : (fun y => !(decide (y ≤ x))) = (fun y => decide (x < y)) := by
      funext y
      by_cases h : y ≤ x
      · simp [h, not_lt_of_ge h]
      · simp [h, lt_of_not_ge h]
    unfold above
    rw [← hcomp]
    exact List.length_eq_length_filter_add _
  have hsub : v.length - above v x = (v.filter (· ≤ x)).length := by omega
  exact ⟨by simpa [below] using hl, by simpa [hsub] using he⟩

/-- The lower and upper middle zero-based ranks, including the even case. -/
def centralRanks (n : ℕ) : ℕ × ℕ := ((n - 1) / 2, n / 2)

/-- Sorting a nonempty ballot gives exactly the closed interval of awards with no
strict-majority objection. This statement does not assume that estimates are distinct. -/
theorem unopposed_iff_interval (v : List α) (h : 0 < v.length) (x : α) :
    Unopposed v x ↔
    rank v ⟨(centralRanks v.length).1, by dsimp [centralRanks]; omega⟩ ≤ x ∧
    x ≤ rank v ⟨(centralRanks v.length).2, by dsimp [centralRanks]; omega⟩ := by
  let lo : Fin v.length := ⟨(v.length - 1) / 2, by omega⟩
  let hi : Fin v.length := ⟨v.length / 2, by omega⟩
  change Unopposed v x ↔ rank v lo ≤ x ∧ x ≤ rank v hi
  have hhi : x ≤ rank v hi ↔ below v x ≤ hi.val := by
    rw [← not_lt, ← (rank_cut v x hi).1, not_lt]
  rw [← (rank_cut v x lo).2, hhi]
  dsimp [Unopposed, lo, hi]
  omega

/-- For `2k + 1` voters the middle (one-based `k + 1`st) vote is uniquely unopposed. -/
theorem odd_unique (v : List α) (k : ℕ) (h : v.length = 2 * k + 1) (x : α) :
    Unopposed v x ↔ x = rank v ⟨k, by omega⟩ := by
  rw [unopposed_iff_interval v (by omega) x]
  have hl : (centralRanks v.length).1 = k := by dsimp [centralRanks]; omega
  have hr : (centralRanks v.length).2 = k := by dsimp [centralRanks]; omega
  simpa only [hl, hr] using
    (show rank v ⟨k, by omega⟩ ≤ x ∧ x ≤ rank v ⟨k, by omega⟩ ↔
      x = rank v ⟨k, by omega⟩ from ⟨fun p => le_antisymm p.2 p.1, fun e => ⟨e.ge, e.le⟩⟩)

/-- For `2k+2` voters the midpoint is a convention: the principle alone
characterizes every value between the two middle slips, including both ends. -/
theorem even_interval (v : List α) (k : ℕ) (h : v.length = 2 * k + 2) (x : α) :
    Unopposed v x ↔ rank v ⟨k, by omega⟩ ≤ x ∧ x ≤ rank v ⟨k + 1, by omega⟩ := by
  have hl : (centralRanks v.length).1 = k := by dsimp [centralRanks]; omega
  have hr : (centralRanks v.length).2 = k + 1 := by dsimp [centralRanks]; omega
  simpa only [hl, hr] using unopposed_iff_interval v (by omega) x

/-- The examples of 11, 99, 12 and 100 voters in the printed order.
Add one to each coordinate to obtain the ranks as stated in the source. -/
theorem printed_ranks :
    centralRanks 11 = (5, 5) ∧ centralRanks 99 = (49, 49) ∧
    centralRanks 12 = (5, 6) ∧ centralRanks 100 = (49, 50) := by decide +kernel

/-- Averaging the two middle slips always makes Galton's midpoint verdict admissible. -/
theorem midpoint_unopposed (v : List ℚ) (k : ℕ) (h : v.length = 2 * k + 2) :
    Unopposed v ((rank v ⟨k, by omega⟩ + rank v ⟨k + 1, by omega⟩) / 2) := by
  have hr : rank v ⟨k, by omega⟩ ≤ rank v ⟨k + 1, by omega⟩ :=
    rank_mono v (by change k ≤ k + 1; omega)
  rw [even_interval v k h]
  constructor <;> linarith only [hr]

/-- In the strict interior of the central gap, precisely half of all slips lie
strictly on each side of an even-ballot verdict. -/
theorem balanced_between (v : List α) (k : ℕ) (h : v.length = 2 * k + 2) (x : α)
    (hl : rank v ⟨k, by omega⟩ < x) (hr : x < rank v ⟨k + 1, by omega⟩) :
    below v x = k + 1 ∧ above v x = k + 1 := by
  obtain ⟨la, lb⟩ := rank_cut v x ⟨k, by omega⟩
  obtain ⟨ra, rb⟩ := rank_cut v x ⟨k + 1, by omega⟩
  have ha : k < below v x := la.mpr hl
  have hb : k < v.length - above v x := lb.mpr hl.le
  have hc : ¬ (k + 1 < below v x) := ra.not.mpr (not_lt_of_ge hr.le)
  have hd : ¬ (k + 1 < v.length - above v x) := rb.not.mpr (not_le_of_gt hr)
  omega

/-- With no repeated slip, the exact numbers strictly below and strictly above the
`i`th ordered vote are its zero-based index and the remaining number of voters. -/
theorem distinct_rank_counts (v : List α) (hn : v.Nodup) (i : Fin v.length) :
    below v (rank v i) = i.val ∧ above v (rank v i) = v.length - (i.val + 1) := by
  have hm : StrictMono (rank v) := by
    intro j k hjk
    have hs := v.sortedLE_mergeSort.sortedLT_of_nodup ((List.mergeSort_perm v _).nodup_iff.mpr hn)
    exact hs.getElem_lt_getElem_of_lt hjk
  let x := rank v i
  obtain ⟨hl, he⟩ := rank_cut v x i
  have bmax : below v x ≤ i.val := Nat.le_of_not_gt (hl.not.mpr (lt_irrefl x))
  have bmin : i.val ≤ below v x := by
    by_contra! hlow
    let j : Fin v.length := ⟨below v x, lt_trans hlow i.isLt⟩
    have hb := (rank_cut v x j).1.mpr (hm (show j < i from hlow))
    exact (Nat.lt_irrefl _ hb)
  have cmin := he.mpr (le_rfl : rank v i ≤ x)
  have cmax : v.length - above v x ≤ i.val + 1 := by
    by_contra! hhigh
    let j : Fin v.length := ⟨i.val + 1, by omega⟩
    have hy := (rank_cut v x j).2.mp (show j.val < v.length - above v x from hhigh)
    exact (not_lt_of_ge hy) (hm (show i < j from Nat.lt_succ_self _))
  change below v x = i.val ∧ above v x = v.length - (i.val + 1)
  omega

/-- Equal estimates need not supply equal numbers of strict objections on both sides,
even though the selected odd-ballot verdict is uniquely admissible. -/
theorem tied_ballots : below ([0, 0, 1] : List ℕ) 0 = 0 ∧
    above ([0, 0, 1] : List ℕ) 0 = 1 ∧ Unopposed ([0, 0, 1] : List ℕ) 0 := by
  unfold Unopposed below above
  decide +kernel

/-- Distinct even-ballot endpoints (and their midpoint) can all be admissible. -/
theorem even_nonunique :
    Unopposed ([0, 2] : List ℕ) 0 ∧ Unopposed ([0, 2] : List ℕ) 1 ∧
    Unopposed ([0, 2] : List ℕ) 2 := by
  unfold Unopposed below above
  decide +kernel

/-- Arithmetic mean of a nonempty ballot, written using the first slip and the rest. -/
def ballotMean (a : ℚ) (rest : List ℚ) : ℚ :=
  (a :: rest).sum / (a :: rest).length

/-- Replacing a single estimate moves the mean by its change divided by the
total number of voters. The remaining equal-weight submissions are arbitrary. -/
theorem mean_change (rest : List ℚ) (a b : ℚ) :
    ballotMean b rest - ballotMean a rest =
      (b - a) / ((rest.length : ℚ) + 1) := by
  simp only [ballotMean, List.sum_cons, List.length_cons, Nat.cast_succ]
  rw [← sub_div]
  congr 1
  linarith

/-- No bound on an individual estimate means no bound on that estimate's effect
on the arithmetic mean, even when each other vote is held fixed. -/
theorem any_mean_displacement (rest : List ℚ) (a delta : ℚ) :
    ∃ b, ballotMean b rest - ballotMean a rest = delta := by
  have hd : (rest.length : ℚ) + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℚ) rest.length]
  refine ⟨a + delta * ((rest.length : ℚ) + 1), ?_⟩
  rw [mean_change, add_sub_cancel_left, mul_div_cancel_right₀ _ hd]

end Papers.galton_one_vote_one_value
