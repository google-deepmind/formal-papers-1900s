/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
Based on C. L. Bouton, "Nim, A Game with a Complete Mathematical Theory",
Annals of Mathematics 3 (1901–1902), 35–39, https://doi.org/10.2307/1967631 (public domain).
-/
module

public import Mathlib.Data.Nat.Bitwise
public import Batteries.Data.Nat.Bitwise.Lemmas
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! # Legal Nim moves, normal and misère play

Heap labels are retained even when their sizes agree. The terminal convention belongs
to the independent recursive game semantics, not to the proposed xor characterization.
-/

@[expose] public section

namespace Papers.bouton_nim

/-- A move lowers precisely the heap at the indicated zero-based index. -/
inductive StepAt : ℕ → List ℕ → List ℕ → Prop
  | here {a b : ℕ} (l : List ℕ) (h : b < a) : StepAt 0 (a :: l) (b :: l)
  | there {i : ℕ} {s t : List ℕ} (a : ℕ) (h : StepAt i s t) :
      StepAt (i + 1) (a :: s) (a :: t)

/-- The players may choose any heap. -/
def Move (s t : List ℕ) : Prop := ∃ i, StepAt i s t

theorem StepAt.sum_lt {i : ℕ} {s t : List ℕ} (h : StepAt i s t) : t.sum < s.sum := by
  induction h with
  | here l h => simpa using Nat.add_lt_add_right h l.sum
  | there a h ih => simpa using Nat.add_lt_add_left ih a

theorem Move.sum_lt {s t : List ℕ} (h : Move s t) : t.sum < s.sum :=
  h.choose_spec.sum_lt

theorem StepAt.trans_same {i : ℕ} {s t u : List ℕ} (h : StepAt i s t)
    (k : StepAt i t u) : StepAt i s u := by
  induction h generalizing u with
  | here l hab => cases k with | here _ hbc => exact .here _ (lt_trans hbc hab)
  | there a h ih => cases k with | there _ k => exact .there a (ih k)

theorem StepAt.context {i : ℕ} {s t : List ℕ} (h : StepAt i s t) :
    ∃ (pre post : List ℕ) (a b : ℕ),
      s = pre ++ a :: post ∧ t = pre ++ b :: post ∧ b < a := by
  induction h with
  | here l h => exact ⟨[], l, _, _, rfl, rfl, h⟩
  | there a h ih =>
    obtain ⟨p, r, x, y, rfl, rfl, hxy⟩ := ih
    exact ⟨a :: p, r, x, y, rfl, rfl, hxy⟩

theorem StepAt.in_context (pre post : List ℕ) {a b : ℕ} (h : b < a) :
    StepAt pre.length (pre ++ a :: post) (pre ++ b :: post) := by
  induction pre with
  | nil => exact .here post h
  | cons x xs ih => exact .there x ih

/-- A position is losing if every move leaves a non-losing position. At a terminal
position the next player loses under normal play and wins under last-counter-loses play. -/
def losing (lastLoses : Bool) (s : List ℕ) : Prop :=
  (lastLoses = false ∨ ∃ t, Move s t) ∧
    ∀ t, (h : Move s t) → ¬ losing lastLoses t
termination_by s.sum
decreasing_by exact h.sum_lt

/-- Bitwise sum of all heaps. -/
def nim : List ℕ → ℕ
  | [] => 0
  | a :: l => a ^^^ nim l

@[simp] theorem nim_nil : nim [] = 0 := rfl
@[simp] theorem nim_cons (a : ℕ) (l : List ℕ) : nim (a :: l) = a ^^^ nim l := rfl

theorem nim_append (p r : List ℕ) : nim (p ++ r) = nim p ^^^ nim r := by
  induction p with
  | nil => simp
  | cons a p ih => simp only [List.cons_append, nim_cons, ih, Nat.xor_assoc]

theorem nim_context (p r : List ℕ) (a : ℕ) :
    nim (p ++ a :: r) = a ^^^ nim (p ++ r) := by
  rw [nim_append, nim_append, nim_cons, ← Nat.xor_assoc, Nat.xor_comm (nim p) a, Nat.xor_assoc]

/-- Theorem I (§2), in its stronger form: a legal move changes the xor. -/
theorem StepAt.nim_ne {i : ℕ} {s t : List ℕ} (h : StepAt i s t) : nim t ≠ nim s := by
  obtain ⟨p, r, a, b, rfl, rfl, hab⟩ := h.context
  simp only [nim_context]
  intro eq
  have eq' := congrArg (fun x => x ^^^ nim (p ++ r)) eq
  simp only [Nat.xor_xor_cancel_right] at eq'
  exact hab.ne eq'

/-- Any smaller target xor is achieved by a move. `Nat.lt_xor_cases` is the
highest-differing-bit step in Bouton's proof and makes the induction work for any
finite number of heaps (§§2, 5). -/
theorem move_to_smaller {s : List ℕ} {z : ℕ} (hz : z < nim s) :
    ∃ t, Move s t ∧ nim t = z := by
  induction s generalizing z with
  | nil => simp at hz
  | cons a s ih =>
    rcases Nat.lt_xor_cases hz with ha | hs
    · exact ⟨(z ^^^ nim s) :: s, ⟨0, .here _ ha⟩, Nat.xor_xor_cancel_right ..⟩
    · obtain ⟨t, ⟨i, hi⟩, ht⟩ := ih hs
      refine ⟨a :: t, ⟨i + 1, .there _ hi⟩, ?_⟩
      rw [nim_cons, ht, Nat.xor_comm z a, Nat.xor_xor_cancel_left]

/-- Theorem II (§2): a reply restores safety and necessarily uses a *different* heap. -/
theorem different_heap_reply {s t : List ℕ} {i : ℕ} (hs : nim s = 0) (h : StepAt i s t) :
    ∃ j u, j ≠ i ∧ StepAt j t u ∧ nim u = 0 := by
  have hp : 0 < nim t := Nat.pos_of_ne_zero (hs ▸ h.nim_ne)
  obtain ⟨u, ⟨j, hj⟩, hu⟩ := move_to_smaller hp
  refine ⟨j, u, ?_, hj, hu⟩
  rintro rfl
  exact (h.trans_same hj).nim_ne (hu.trans hs.symm)

/-- The recursive game, not a definition in terms of xor, characterizes normal play. -/
theorem losing_normal_iff (s : List ℕ) : losing false s ↔ nim s = 0 := by
  rw [losing]
  constructor
  · rintro ⟨_, hall⟩
    by_contra h
    obtain ⟨t, hm, ht⟩ := move_to_smaller (Nat.pos_of_ne_zero h)
    exact hall t hm ((losing_normal_iff t).2 ht)
  · exact fun hs => ⟨Or.inl rfl, fun t hm ht =>
      hm.choose_spec.nim_ne (((losing_normal_iff t).1 ht).trans hs.symm)⟩
termination_by s.sum
decreasing_by all_goals exact hm.sum_lt

/-- The exceptional positions in §6 have only zero or singleton heaps. -/
def Small (s : List ℕ) : Prop := ∀ a ∈ s, a ≤ 1

@[simp] theorem small_nil : Small [] := by simp [Small]

@[simp] theorem small_cons {a : ℕ} {s : List ℕ} :
    Small (a :: s) ↔ a ≤ 1 ∧ Small s := by simp [Small]

@[simp] theorem small_append {a b : List ℕ} : Small (a ++ b) ↔ Small a ∧ Small b := by
  constructor
  · intro h
    exact ⟨fun x hx => h x (List.mem_append_left b hx),
      fun x hx => h x (List.mem_append_right a hx)⟩
  · rintro ⟨ha, hb⟩ x hx
    exact (List.mem_append.mp hx).elim (ha x) (hb x)

theorem Small.nim_le_one {s : List ℕ} (h : Small s) : nim s ≤ 1 := by
  induction s with
  | nil => decide
  | cons a s ih =>
    obtain ⟨ha, hs⟩ := small_cons.mp h
    have hv := ih hs
    have h₁ : a = 0 ∨ a = 1 := by omega
    have h₂ : nim s = 0 ∨ nim s = 1 := by omega
    rcases h₁ with rfl | rfl <;> rcases h₂ with h₂ | h₂ <;> simp [h₂]

theorem Small.of_move {s t : List ℕ} (hs : Small s) (hm : Move s t) : Small t := by
  obtain ⟨p, r, a, b, rfl, rfl, hab⟩ := hm.choose_spec.context
  simp only [small_append, small_cons] at *
  exact ⟨hs.1, le_trans hab.le hs.2.1, hs.2.2⟩

theorem nim_eq_zero_of_no_move {s : List ℕ} (h : ¬ ∃ t, Move s t) : nim s = 0 := by
  by_contra hn
  obtain ⟨t, hm, _⟩ := move_to_smaller (Nat.pos_of_ne_zero hn)
  exact h ⟨t, hm⟩

/-- A non-small position with a move into the all-small region has exactly one large
heap. Its xor is nonzero, and it has a move to all-small xor one. -/
theorem crossing {s t : List ℕ} (hs : ¬ Small s) (hm : Move s t) (ht : Small t) :
    nim s ≠ 0 ∧ ∃ u, Move s u ∧ Small u ∧ nim u = 1 := by
  obtain ⟨p, r, a, b, rfl, rfl, hab⟩ := hm.choose_spec.context
  simp only [small_append, small_cons] at hs ht
  have hbg : Small (p ++ r) := small_append.mpr ⟨ht.1, ht.2.2⟩
  have hbig : 1 < a := by
    by_contra! hn
    exact hs ⟨ht.1, hn, ht.2.2⟩
  have hv := hbg.nim_le_one
  rw [nim_context]
  refine ⟨Nat.xor_ne_zero_iff.mpr (by omega), ?_⟩
  have hx : nim (p ++ r) = 0 ∨ nim (p ++ r) = 1 := by omega
  rcases hx with hx | hx
  · refine ⟨p ++ 1 :: r, ⟨p.length, .in_context p r hbig⟩, ?_, ?_⟩
    · simpa only [small_append, small_cons] using
        (show Small p ∧ (1 : ℕ) ≤ 1 ∧ Small r from ⟨ht.1, le_rfl, ht.2.2⟩)
    · simp [nim_context, hx]
  · refine ⟨p ++ 0 :: r, ⟨p.length, .in_context p r (by omega)⟩, ?_, ?_⟩
    · simpa only [small_append, small_cons] using
        (show Small p ∧ (0 : ℕ) ≤ 1 ∧ Small r from ⟨ht.1, Nat.zero_le _, ht.2.2⟩)
    · simp [nim_context, hx]

/-- Normal safety off the small region, odd xor in the small region. -/
def misereSafe (s : List ℕ) : Prop :=
  (Small s ∧ nim s = 1) ∨ (¬ Small s ∧ nim s = 0)

theorem misereSafe.move_not {s t : List ℕ} (hs : misereSafe s) (hm : Move s t) :
    ¬ misereSafe t := by
  rcases hs with ⟨hsmall, hv⟩ | ⟨hbig, hv⟩
  · have ht := hsmall.of_move hm
    rintro (⟨_, hu⟩ | ⟨hnot, _⟩)
    · exact hm.choose_spec.nim_ne (hu.trans hv.symm)
    · exact hnot ht
  · rintro (⟨hsmall, _⟩ | ⟨_, hu⟩)
    · exact (crossing hbig hm hsmall).1 hv
    · exact hm.choose_spec.nim_ne (hu.trans hv.symm)

theorem exists_move_of_not_small {s : List ℕ} (h : ¬ Small s) : ∃ t, Move s t := by
  induction s with
  | nil => exact (h small_nil).elim
  | cons a s ih =>
    by_cases ha : a ≤ 1
    · have hs : ¬ Small s := fun hs => h (small_cons.mpr ⟨ha, hs⟩)
      obtain ⟨t, i, hi⟩ := ih hs
      exact ⟨a :: t, i + 1, .there _ hi⟩
    · exact ⟨0 :: s, 0, .here _ (by omega)⟩

theorem misereSafe.live {s : List ℕ} (h : misereSafe s) : ∃ t, Move s t := by
  rcases h with ⟨_, hx⟩ | ⟨hbig, _⟩
  · by_contra hn
    exact (by omega : nim s ≠ 0) (nim_eq_zero_of_no_move hn)
  · exact exists_move_of_not_small hbig

theorem misereSafe.move_to {s : List ℕ} (h : ¬ misereSafe s) (live : ∃ t, Move s t) :
    ∃ t, Move s t ∧ misereSafe t := by
  by_cases hs : Small s
  · have hne : nim s ≠ 1 := fun hx => h (.inl ⟨hs, hx⟩)
    have hle := hs.nim_le_one
    have hzero : nim s = 0 := by omega
    obtain ⟨t, hm⟩ := live
    have ht := hs.of_move hm
    have hle' := ht.nim_le_one
    have hne' := hm.choose_spec.nim_ne
    exact ⟨t, hm, .inl ⟨ht, by omega⟩⟩
  · by_cases cross : ∃ t, Move s t ∧ Small t
    · obtain ⟨t, hm, ht⟩ := cross
      obtain ⟨u, hu, hus, hux⟩ := (crossing hs hm ht).2
      exact ⟨u, hu, .inl ⟨hus, hux⟩⟩
    · have hn : nim s ≠ 0 := fun hx => h (.inr ⟨hs, hx⟩)
      obtain ⟨u, hu, hux⟩ := move_to_smaller (Nat.pos_of_ne_zero hn)
      exact ⟨u, hu, .inr ⟨fun hus => cross ⟨u, hu, hus⟩, hux⟩⟩

/-- §6: classification under the last-counter-loses convention, for any number of heaps. -/
theorem losing_misere_iff (s : List ℕ) : losing true s ↔ misereSafe s := by
  rw [losing]
  constructor
  · rintro ⟨h, hall⟩
    have live := h.resolve_left (by decide)
    by_contra hs
    obtain ⟨t, hm, ht⟩ := misereSafe.move_to hs live
    exact hall t hm ((losing_misere_iff t).2 ht)
  · exact fun hs => ⟨.inr hs.live, fun t hm ht =>
      hs.move_not hm ((losing_misere_iff t).1 ht)⟩
termination_by s.sum
decreasing_by all_goals exact hm.sum_lt

end Papers.bouton_nim
