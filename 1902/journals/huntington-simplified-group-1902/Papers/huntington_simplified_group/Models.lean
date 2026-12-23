/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang

Source: Edward V. Huntington, "Simplified definition of a group", Bull. Amer. Math. Soc.
8 (1902), 296–300, https://doi.org/10.1090/S0002-9904-1902-00898-7 (public domain).
-/
module

public import Papers.huntington_simplified_group.Postulates
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.NormNum

/-!
# The infinite examples and three independent postulates

Huntington (1902), pp. 298–299. The third countermodel really uses positive rationals with
division; it is not obtained by violating closure or omitting solutions to division equations.
-/

namespace Papers.huntington_simplified_group

@[expose] public section

variable {A : Type*} {s : Set A}

/-- Integer addition, and the cyclic addition example on p. 299, are both instances. -/
theorem additive_postulates (G : Type*) [AddGroup G] : Postulates (Set.univ : Set G) (· + ·) where
  left a _ b _ := ⟨-a + b, Set.mem_univ _, add_neg_cancel_left a b⟩
  right a _ b _ := ⟨b + -a, Set.mem_univ _, neg_add_cancel_right b a⟩
  assoc a _ b _ c _ _ _ _ := add_assoc a b c

private theorem div_mem_pos {a b : ℚ} (ha : a ∈ {x : ℚ | 0 < x})
    (hb : b ∈ {x : ℚ | 0 < x}) : a / b ∈ {x : ℚ | 0 < x} := by
  change 0 < a at ha
  change 0 < b at hb
  change 0 < a / b
  exact div_pos ha hb

private theorem mul_mem_pos {a b : ℚ} (ha : a ∈ {x : ℚ | 0 < x})
    (hb : b ∈ {x : ℚ | 0 < x}) : a * b ∈ {x : ℚ | 0 < x} := by
  change 0 < a at ha
  change 0 < b at hb
  change 0 < a * b
  exact mul_pos ha hb

/-- Huntington's second consistent model on p. 298. -/
theorem positive_rational_mul : Postulates {x : ℚ | 0 < x} (· * ·) where
  left a ha b hb := ⟨b / a, div_mem_pos hb ha, mul_div_cancel₀ b (ne_of_gt (show 0 < a from ha))⟩
  right a ha b hb := ⟨b / a, div_mem_pos hb ha, div_mul_cancel₀ b (ne_of_gt (show 0 < a from ha))⟩
  assoc a _ b _ c _ _ _ _ := mul_assoc a b c

/-- Any two distinct points give Huntington's first projection countermodel. -/
theorem leftProjection (u v : A) (hu : u ∈ s) (hv : v ∈ s) (hne : u ≠ v) :
    ¬ LeftSolvable s (fun a _ ↦ a) ∧ RightSolvable s (fun a _ ↦ a) ∧
      PartialAssoc s (fun a _ ↦ a) ∧ Closed s (fun a _ ↦ a) ∧
      ¬ LeftCancel s (fun a _ ↦ a) ∧ RightCancel s (fun a _ ↦ a) := by
  refine ⟨?_, fun _ _ b hb ↦ ⟨b, hb, rfl⟩, fun _ _ _ _ _ _ _ _ _ ↦ rfl,
    fun _ ha _ _ ↦ ha, ?_, fun _ _ _ _ _ _ h ↦ h⟩
  · intro h
    obtain ⟨_, _, huv⟩ := h u hu v hv
    exact hne huv
  · intro h
    exact hne (h u hu u hu v hv rfl)

/-- Dually, the right projection fails only the other solvability/cancellation conditions. -/
theorem rightProjection (u v : A) (hu : u ∈ s) (hv : v ∈ s) (hne : u ≠ v) :
    LeftSolvable s (fun _ b ↦ b) ∧ ¬ RightSolvable s (fun _ b ↦ b) ∧
      PartialAssoc s (fun _ b ↦ b) ∧ Closed s (fun _ b ↦ b) ∧
      LeftCancel s (fun _ b ↦ b) ∧ ¬ RightCancel s (fun _ b ↦ b) := by
  refine ⟨(fun _ _ b hb ↦ ⟨b, hb, rfl⟩), ?_, fun _ _ _ _ _ _ _ _ _ ↦ rfl,
    fun _ _ _ hb ↦ hb, fun _ _ _ _ _ _ h ↦ h, ?_⟩
  · intro h
    obtain ⟨_, _, huv⟩ := h u hu v hv
    exact hne huv
  · intro h
    exact hne (h u hu u hu v hv rfl)

/-- Independence of postulates 1 and 2 on the paper's positive integer assemblage. -/
theorem positive_integer_projections :
    let s := {n : ℕ | 0 < n}
    (¬ LeftSolvable s (fun a _ ↦ a) ∧ RightSolvable s (fun a _ ↦ a) ∧
        PartialAssoc s (fun a _ ↦ a) ∧ Closed s (fun a _ ↦ a)) ∧
    (LeftSolvable s (fun _ b ↦ b) ∧ ¬ RightSolvable s (fun _ b ↦ b) ∧
        PartialAssoc s (fun _ b ↦ b) ∧ Closed s (fun _ b ↦ b)) := by
  dsimp only
  have h1 : 0 < (1 : ℕ) := by decide
  have h2 : 0 < (2 : ℕ) := by decide
  have l := leftProjection (s := {n : ℕ | 0 < n}) 1 2 h1 h2 (by decide)
  have r := rightProjection (s := {n : ℕ | 0 < n}) 1 2 h1 h2 (by decide)
  exact ⟨⟨l.1, l.2.1, l.2.2.1, l.2.2.2.1⟩, ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1⟩⟩

/-- Independence of postulate 3, even with closure (p. 299): test the two nestings at (1,1,2). -/
theorem positive_rational_div :
    let s := {x : ℚ | 0 < x}
    LeftSolvable s (· / ·) ∧ RightSolvable s (· / ·) ∧ ¬ PartialAssoc s (· / ·) ∧
      Closed s (· / ·) := by
  refine ⟨fun a ha b hb ↦ ⟨a / b, div_mem_pos ha hb,
      div_div_cancel₀ (ne_of_gt (show 0 < a from ha))⟩,
    fun a ha b hb ↦ ⟨b * a, mul_mem_pos hb ha,
      mul_div_cancel_right₀ _ (ne_of_gt (show 0 < a from ha))⟩, ?_,
    fun _ ha _ hb ↦ div_mem_pos ha hb⟩
  intro h
  have h1 : (1 : ℚ) ∈ {x : ℚ | 0 < x} := by change (0 : ℚ) < 1; decide
  have h2 : (2 : ℚ) ∈ {x : ℚ | 0 < x} := by change (0 : ℚ) < 2; decide
  have hh := h 1 h1 1 h1 2 h2 (div_mem_pos h1 h1) (div_mem_pos h1 h2)
    (Or.inl <| div_mem_pos (div_mem_pos h1 h1) h2)
  norm_num at hh

end
end Papers.huntington_simplified_group
