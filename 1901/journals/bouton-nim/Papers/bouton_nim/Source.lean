/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
Based on C. L. Bouton, "Nim, A Game with a Complete Mathematical Theory",
Annals of Mathematics 3 (1901–1902), 35–39, https://doi.org/10.2307/1967631 (public domain).
-/
module

public import Papers.bouton_nim.Game

/-! # Binary columns and the table on page 38 -/

@[expose] public section

namespace Papers.bouton_nim

/-- The number of entries equal to one in binary column `j`. -/
def columnOnes (j : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: s => (a.testBit j).toNat + columnOnes j s

theorem nim_testBit (s : List ℕ) (j : ℕ) :
    (nim s).testBit j = decide (columnOnes j s % 2 = 1) := by
  induction s with
  | nil => simp [columnOnes]
  | cons a s ih =>
    rw [nim_cons, Nat.testBit_xor, ih]
    cases ha : a.testBit j <;>
      simp only [columnOnes, ha, Bool.toNat_false, Bool.toNat_true, Nat.zero_add,
        Bool.false_xor, Bool.true_xor]
    by_cases hs : columnOnes j s % 2 = 1
    · have ht : (1 + columnOnes j s) % 2 ≠ 1 := by omega
      simp [hs, ht]
    · have ht : (1 + columnOnes j s) % 2 = 1 := by omega
      simp [hs, ht]

/-- Bouton's even-column rule, including columns above the largest heap. -/
theorem normal_iff_even_columns (s : List ℕ) :
    losing false s ↔ ∀ j, columnOnes j s % 2 = 0 := by
  rw [losing_normal_iff]
  constructor
  · intro hs j
    have h := nim_testBit s j
    simp [hs] at h
    omega
  · intro hs
    apply Nat.eq_of_testBit_eq
    intro j
    simp [nim_testBit, hs]

/-- Two specified heaps determine the third heap of a normal losing triple uniquely. -/
theorem three_safe_iff (a b c : ℕ) : losing false [a,b,c] ↔ c = a ^^^ b := by
  rw [losing_normal_iff]
  simp only [nim_cons, nim_nil, Nat.xor_zero, ← Nat.xor_assoc, Nat.xor_eq_zero_iff ]
  exact eq_comm

/-- The actual sequence used to illustrate Theorems I and II on page 36. -/
theorem source_play :
    losing false [9,5,12] ∧ StepAt 0 [9,5,12] [7,5,12] ∧
      ¬ losing false [7,5,12] ∧ StepAt 2 [7,5,12] [7,5,2] ∧ losing false [7,5,2] := by
  refine ⟨(three_safe_iff ..).2 (by decide), .here _ (by decide), ?_,
    .there _ (.there _ (.here _ (by decide))), (three_safe_iff ..).2 (by decide)⟩
  rw [three_safe_iff]
  decide

/-- Page 38, transcribed by rows and printed column, in lexicographic order. -/
def historicalTable : List (ℕ × ℕ × ℕ) :=
  [(1,2,3), (1,4,5), (1,6,7), (1,8,9), (1,10,11), (1,12,13), (1,14,15),
   (2,4,6), (2,5,7), (2,8,10), (2,9,11), (2,12,14), (2,13,15),
   (3,4,7), (3,5,6), (3,8,11), (3,9,10), (3,12,15), (3,13,14),
   (4,8,12), (4,9,13), (4,10,14), (4,11,15),
   (5,8,13), (5,9,12), (5,10,15), (5,11,14),
   (6,8,14), (6,9,15), (6,10,12), (6,11,13),
   (7,8,15), (7,9,14), (7,10,13), (7,11,12)]

theorem historicalTable_length : historicalTable.length = 35 := rfl

/-- The table is complete, not just a list of 35 valid examples. To avoid asking the
kernel to compare lists for every possible third heap, test the unique xor completion. -/
theorem historicalTable_complete {a b c : ℕ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c < 16) : (a,b,c) ∈ historicalTable ↔ losing false [a,b,c] := by
  have allValid : ∀ x ∈ historicalTable, x.2.2 = x.1 ^^^ x.2.1 := by decide
  have allFound : ∀ x y : Fin 16, 0 < x.val → x.val ≤ y.val →
      y.val ≤ (x.val ^^^ y.val) → (x.val,y.val,x.val ^^^ y.val) ∈ historicalTable := by decide
  rw [three_safe_iff]
  constructor
  · exact allValid (a,b,c)
  · rintro rfl
    exact allFound ⟨a, by omega⟩ ⟨b, by omega⟩ ha hab hbc

/-- The 15 further nonterminal positions on page 38 with one zero heap. -/
theorem zero_heap_iff (a b : ℕ) : losing false [0,a,b] ↔ b = a := by simp [three_safe_iff]

/-- The §6 exceptional three-heap endgames, stated using the recursive game. -/
theorem terminal_exception :
    losing true [1,1,1] ∧ losing true [0,0,1] ∧ ¬ losing true [1,1,0] ∧
    ¬ losing true [] := by
  simp [losing_misere_iff, misereSafe, Small, nim]

/-- The singleton count is its own binary units column. -/
theorem column_zero_small {s : List ℕ} (h : Small s) :
    columnOnes 0 s = s.count 1 := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    obtain ⟨ha, ht⟩ := small_cons.mp h
    have H : a = 0 ∨ a = 1 := by omega
    rcases H with rfl | rfl <;> simp [columnOnes, ih ht, Nat.add_comm]

/-- In §6 the exceptional endgame rule is precisely an odd number of one-heaps. -/
theorem small_misere_iff {s : List ℕ} (h : Small s) :
    losing true s ↔ s.count 1 % 2 = 1 := by
  rw [losing_misere_iff]
  simp only [misereSafe, h, true_and, not_true_eq_false, false_and, or_false]
  have hv := h.nim_le_one
  have bit := nim_testBit s 0
  rw [column_zero_small h] at bit
  by_cases hz : nim s = 0
  · simpa [hz] using bit
  · have ho : nim s = 1 := by omega
    simpa [ho] using bit

end Papers.bouton_nim
