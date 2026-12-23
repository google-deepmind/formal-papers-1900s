/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang

Source: Edward V. Huntington, "Simplified definition of a group", Bull. Amer. Math. Soc.
8 (1902), 296–300, https://doi.org/10.1090/S0002-9904-1902-00898-7 (public domain).
-/
module

public import Papers.huntington_simplified_group.Models
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Set

/-!
# The finite definitions and their independent postulates

Huntington (1902), pp. 299–300. The order is an independently testable condition on an
ambient subset. Thus even the postulate of closure and the postulate of order have their
own countermodels. In the cyclic tables `Fin n` uses the residue 0 for the printed label n.
-/

namespace Papers.huntington_simplified_group

@[expose] public section

variable {A : Type*} {s : Set A} {op : A → A → A}

/-- Postulate 11: a bijection with a finite type excludes infinite sets. -/
def HasSize (s : Set A) (n : ℕ) := Nonempty (s ≃ Fin n)

/-- The finite closure argument on p. 300: the choices of preimages exhaust the finite set. -/
theorem leftSolvable_closed_of_finite [Finite s] (h : LeftSolvable s op) : Closed s op := by
  classical
  intro a ha b hb
  let f (c : s) : s := ⟨(h a ha c c.property).choose, (h a ha c c.property).choose_spec.1⟩
  have hf (c : s) : op a (f c) = c := (h a ha c c.property).choose_spec.2
  have inj : Function.Injective f := fun c d he ↦
    Subtype.ext <| (hf c).symm.trans ((congrArg (fun x : s ↦ op a x) he).trans (hf d))
  obtain ⟨c, hc⟩ := Finite.surjective_of_injective inj (⟨b, hb⟩ : s)
  have eq : op a b = c := by simpa only [hc] using hf c
  simpa only [eq] using c.property

/-- With finite cardinality and closure, both cancellation laws imply solvability. -/
theorem postulates_of_finite_cancellation [Finite s] (closed : Closed s op)
    (left : LeftCancel s op) (right : RightCancel s op) (assoc : PartialAssoc s op) :
    Postulates s op := by
  refine ⟨?_, ?_, assoc⟩
  · intro a ha b hb
    let f (c : s) : s := ⟨op a c, closed _ ha _ c.property⟩
    have inj : Function.Injective f := fun c d h ↦
      Subtype.ext (left _ ha _ c.property _ d.property (congrArg Subtype.val h))
    obtain ⟨c, hc⟩ := Finite.surjective_of_injective inj (⟨b, hb⟩ : s)
    exact ⟨c, c.property, congrArg Subtype.val hc⟩
  · intro a ha b hb
    let f (c : s) : s := ⟨op c a, closed _ c.property _ ha⟩
    have inj : Function.Injective f := fun c d h ↦
      Subtype.ext (right _ ha _ c.property _ d.property (congrArg Subtype.val h))
    obtain ⟨c, hc⟩ := Finite.surjective_of_injective inj (⟨b, hb⟩ : s)
    exact ⟨c, c.property, congrArg Subtype.val hc⟩

/-- For each specified order the four and five postulate definitions are equivalent. -/
theorem finite_definitions_iff (n : ℕ) :
    (Postulates s op ∧ HasSize s n) ↔
      Closed s op ∧ LeftCancel s op ∧ RightCancel s op ∧ PartialAssoc s op ∧ HasSize s n := by
  constructor
  · rintro ⟨h, hs⟩
    exact ⟨h.closed, h.cancellation.1, h.cancellation.2, h.assoc, hs⟩
  · rintro ⟨hc, hl, hr, ha, ⟨e⟩⟩
    let := Finite.of_equiv (Fin n) e.symm
    exact ⟨postulates_of_finite_cancellation hc hl hr ha, ⟨e⟩⟩

/-- The order-n example of p. 299: cyclic addition, with zero representing the printed label n. -/
theorem cyclic_example (n : ℕ) [NeZero n] :
    Postulates (Set.univ : Set (Fin n)) (· + ·) ∧ HasSize (Set.univ : Set (Fin n)) n ∧
      ∀ a b : Fin n, (a + b).val = (a.val + b.val) % n :=
  ⟨additive_postulates _, ⟨Equiv.Set.univ _⟩, fun _ _ ↦ rfl⟩

/-- Huntington's altered addition table: interchange the two *output* labels 1 and 2. -/
def swappedSum {n : ℕ} (hn : 2 < n) (a b : Fin n) : Fin n :=
  Equiv.swap (⟨1, by omega⟩ : Fin n) ⟨2, hn⟩ (a + b)

/-- The printed family is cancellative but nonassociative for every n > 2. -/
theorem swappedSum_model {n : ℕ} (hn : 2 < n) :
    let s : Set (Fin n) := Set.univ
    let op := swappedSum hn
    LeftSolvable s op ∧ RightSolvable s op ∧ ¬ PartialAssoc s op ∧
      Closed s op ∧ LeftCancel s op ∧ RightCancel s op ∧ HasSize s n := by
  let : NeZero n := ⟨by omega⟩
  let u : Fin n := ⟨1, by omega⟩
  let v : Fin n := ⟨2, hn⟩
  let perm := Equiv.swap u v
  refine ⟨?_, ?_, ?_, fun _ _ _ _ ↦ Set.mem_univ _, ?_, ?_, ⟨Equiv.Set.univ (Fin n)⟩⟩
  · intro a _ b _
    refine ⟨-a + perm.symm b, Set.mem_univ _, ?_⟩
    change perm (a + (-a + perm.symm b)) = b
    simp
  · intro a _ b _
    refine ⟨perm.symm b - a, Set.mem_univ _, ?_⟩
    change perm (perm.symm b - a + a) = b
    simp
  · intro h
    have h0u : (0 : Fin n) ≠ u := fun e ↦ by
      have he := congrArg Fin.val e
      change (0 : Fin n).val = 1 at he
      rw [Fin.val_zero] at he
      omega
    have h0v : (0 : Fin n) ≠ v := fun e ↦ by
      have he := congrArg Fin.val e
      change (0 : Fin n).val = 2 at he
      rw [Fin.val_zero] at he
      omega
    have h0 : perm (0 : Fin n) = 0 := Equiv.swap_apply_of_ne_of_ne h0u h0v
    have hu : perm u = v := Equiv.swap_apply_left _ _
    have hv : perm v = u := Equiv.swap_apply_right _ _
    have hh := h 0 (Set.mem_univ _) 0 (Set.mem_univ _) u (Set.mem_univ _)
      (Set.mem_univ _) (Set.mem_univ _) (Or.inl (Set.mem_univ _))
    change perm (perm (0 + 0) + u) = perm (0 + perm (0 + u)) at hh
    simp only [add_zero, zero_add, h0, hu, hv] at hh
    have he := congrArg Fin.val hh
    change 2 = 1 at he
    omega
  · intro a _ b _ c _ h
    exact add_left_cancel (perm.injective h)
  · intro a _ b _ c _ h
    exact add_right_cancel (perm.injective h)

/-- Huntington's labels 1,..,n as a subset of the ordinary natural numbers (not cyclic!). -/
def initial (n : ℕ) : Set ℕ := {x | 1 ≤ x ∧ x ≤ n}

/-- Relabelling avoids assuming a cardinality of an infinite type is its order. -/
def initialEquiv (n : ℕ) : initial n ≃ Fin n where
  toFun x := ⟨x.val - 1, by obtain ⟨hx, hx'⟩ := x.property; omega⟩
  invFun i := ⟨i.val + 1, by constructor <;> omega⟩
  left_inv x := by apply Subtype.ext; obtain ⟨hx, hx'⟩ := x.property; dsimp; omega
  right_inv i := by apply Fin.ext; simp

/-- Ordinary addition on 1,..,n meets the four other Weber axioms but is not closed. -/
theorem unclosed_model {n : ℕ} (hn : 0 < n) :
    ¬ Closed (initial n) (· + ·) ∧ LeftCancel (initial n) (· + ·) ∧
      RightCancel (initial n) (· + ·) ∧ PartialAssoc (initial n) (· + ·) ∧
      HasSize (initial n) n := by
  refine ⟨?_, fun _ _ _ _ _ _ e ↦ Nat.add_left_cancel e,
    fun _ _ _ _ _ _ e ↦ Nat.add_right_cancel e,
    fun a _ b _ c _ _ _ _ ↦ Nat.add_assoc a b c, ⟨initialEquiv n⟩⟩
  intro h
  have hh := h n ⟨hn, le_rfl⟩ 1 ⟨le_rfl, hn⟩
  exact (Nat.not_succ_le_self n) hh.2

/-- The two order-n projection families meet all other laws, with closure, even for n=2. -/
theorem finite_projection_models {n : ℕ} (hn : 1 < n) :
    let s := initial n
    let l : ℕ → ℕ → ℕ := fun a _ ↦ a
    let r : ℕ → ℕ → ℕ := fun _ b ↦ b
    ((¬ LeftSolvable s l ∧ RightSolvable s l ∧ PartialAssoc s l ∧ Closed s l ∧
      ¬ LeftCancel s l ∧ RightCancel s l) ∧
     (LeftSolvable s r ∧ ¬ RightSolvable s r ∧ PartialAssoc s r ∧ Closed s r ∧
      LeftCancel s r ∧ ¬ RightCancel s r)) ∧ HasSize s n := by
  have h1 : 1 ∈ initial n := ⟨le_rfl, by omega⟩
  have h2 : 2 ∈ initial n := ⟨by decide, hn⟩
  exact ⟨⟨leftProjection _ _ h1 h2 (by decide), rightProjection _ _ h1 h2 (by decide)⟩,
    ⟨initialEquiv n⟩⟩

/-- Integer addition has all the algebraic laws but not the prescribed finite order. -/
theorem infinite_countermodel (n : ℕ) :
    let s : Set ℤ := Set.univ
    Postulates s (· + ·) ∧ Closed s (· + ·) ∧
      LeftCancel s (· + ·) ∧ RightCancel s (· + ·) ∧ ¬ HasSize s n := by
  have h := additive_postulates ℤ
  refine ⟨h, h.closed, h.cancellation.1, h.cancellation.2, ?_⟩
  rintro ⟨e⟩
  let := Finite.of_equiv (Fin n) (e.symm.trans (Equiv.Set.univ ℤ))
  exact not_finite ℤ

end
end Papers.huntington_simplified_group
