/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang

Source: Edward V. Huntington, "Simplified definition of a group", Bull. Amer. Math. Soc.
8 (1902), 296–300, https://doi.org/10.1090/S0002-9904-1902-00898-7 (public domain).
-/
module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Set.Basic

/-!
# Huntington's simplified definition of a group

In E. V. Huntington, *Simplified definition of a group* (1902), pp. 296–298, a
product of two elements of the assemblage can initially lie outside it. We work with
a subset of an ambient type, on which a binary operation is specified. Its values
on pairs with entries outside the subset play no role. In particular, neither
closure nor a globally associative operation on the ambient type is assumed.
-/

@[expose] public section

namespace Papers.huntington_simplified_group

variable {A : Type*} (s : Set A) (op : A → A → A)

/-- Postulate 1: every equation `a ∘ x = b` is solvable in the assemblage. -/
def LeftSolvable : Prop := ∀ a ∈ s, ∀ b ∈ s, ∃ x ∈ s, op a x = b

/-- Postulate 2: every equation `y ∘ a = b` is solvable in the assemblage. -/
def RightSolvable : Prop := ∀ a ∈ s, ∀ b ∈ s, ∃ y ∈ s, op y a = b

/-- Postulate 3: if either iterated product belongs, both nestings agree. -/
def PartialAssoc : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, op a b ∈ s → op b c ∈ s →
    (op (op a b) c ∈ s ∨ op a (op b c) ∈ s) → op (op a b) c = op a (op b c)

/-- The three postulates of p. 297. Nonemptiness is a separate standing convention on p. 296. -/
structure Postulates : Prop where
  left : LeftSolvable s op
  right : RightSolvable s op
  assoc : PartialAssoc s op

/-- Conclusion 10 is a genuine closure condition, not a typing convention. -/
def Closed : Prop := ∀ a ∈ s, ∀ b ∈ s, op a b ∈ s

/-- Conclusion 6, left cancellation within the assemblage. -/
def LeftCancel : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, op a b = op a c → b = c

/-- Conclusion 7, right cancellation within the assemblage. -/
def RightCancel : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, op b a = op c a → b = c

variable {s op}

/-- Huntington 4: a right identity at one element is a right identity everywhere. -/
theorem Postulates.rightIdentity_of_at (h : Postulates s op) {a x : A}
    (ha : a ∈ s) (hx : x ∈ s) (he : op a x = a) (b : A) (hb : b ∈ s) : op b x = b := by
  obtain ⟨y, hy, hya⟩ := h.right a ha b hb
  have hh := h.assoc y hy a ha x hx (by simpa only [hya] using hb) (by simpa only [he] using ha)
    (Or.inr <| by simpa only [he, hya] using hb)
  simpa only [he, hya] using hh

/-- Huntington 5: a left identity at one element is a left identity everywhere. -/
theorem Postulates.leftIdentity_of_at (h : Postulates s op) {a y : A}
    (ha : a ∈ s) (hy : y ∈ s) (he : op y a = a) (b : A) (hb : b ∈ s) : op y b = b := by
  obtain ⟨x, hx, hax⟩ := h.left a ha b hb
  have hh := h.assoc y hy a ha x hx (by simpa only [he] using ha) (by simpa only [hax] using hb)
    (Or.inl <| by simpa only [he, hax] using hb)
  simpa only [he, hax] using hh.symm

/-- The local left and right identity witnesses coincide. -/
theorem Postulates.exists_identity (h : Postulates s op) (hs : s.Nonempty) :
    ∃ e ∈ s, ∀ a ∈ s, op e a = a ∧ op a e = a := by
  obtain ⟨a, ha⟩ := hs
  obtain ⟨r, hr, har⟩ := h.left a ha a ha
  obtain ⟨l, hl, hla⟩ := h.right a ha a ha
  have rightId := h.rightIdentity_of_at ha hr har
  have leftId := h.leftIdentity_of_at ha hl hla
  have hlr : l = r := (rightId l hl).symm.trans (leftId r hr)
  subst r
  exact ⟨l, hl, fun b hb ↦ ⟨leftId b hb, rightId b hb⟩⟩

/-- Even before closure is known, left and right inverse witnesses agree. -/
theorem Postulates.exists_inverse (h : Postulates s op) {e : A} (he : e ∈ s)
    (hid : ∀ a ∈ s, op e a = a ∧ op a e = a) {a : A} (ha : a ∈ s) :
    ∃ x ∈ s, op x a = e ∧ op a x = e := by
  obtain ⟨x, hx, hax⟩ := h.left a ha e he
  obtain ⟨y, hy, hya⟩ := h.right a ha e he
  have hh := h.assoc y hy a ha x hx (by simpa only [hya] using he) (by simpa only [hax] using he)
    (Or.inl <| by simpa only [hya, (hid x hx).1] using hx)
  have hxy : x = y := by
    simpa only [hya, hax, (hid x hx).1, (hid y hy).2] using hh
  exact ⟨x, hx, (by simpa only [hxy] using hya), hax⟩

/-- Huntington 10. Choose c with c ∘ b⁻¹ = a; the other nesting equals c and is in the set. -/
theorem Postulates.closed (h : Postulates s op) : Closed s op := by
  intro a ha b hb
  obtain ⟨e, he, hid⟩ := h.exists_identity ⟨a, ha⟩
  obtain ⟨v, hv, hvb, _⟩ := h.exists_inverse he hid hb
  obtain ⟨c, hc, hcv⟩ := h.right v hv a ha
  have hh := h.assoc c hc v hv b hb (by simpa only [hcv] using ha) (by simpa only [hvb] using he)
    (Or.inr <| by simpa only [hvb, (hid c hc).2] using hc)
  have hab : op a b = c := by simpa only [hcv, hvb, (hid c hc).2] using hh
  simpa only [hab] using hc

/-- The group obtained from the three postulates uses the original ambient multiplication. -/
@[instance_reducible]
noncomputable def Postulates.group (h : Postulates s op) (hs : s.Nonempty) : Group s := by
  classical
  let e := (h.exists_identity hs).choose
  have he : e ∈ s := (h.exists_identity hs).choose_spec.1
  have hid : ∀ a ∈ s, op e a = a ∧ op a e = a := (h.exists_identity hs).choose_spec.2
  let inv (x : s) := (h.exists_inverse he hid x.property).choose
  exact {
    mul := fun x y ↦ ⟨op x y, h.closed x x.property y y.property⟩
    one := ⟨e, he⟩
    inv := fun x ↦ ⟨inv x, (h.exists_inverse he hid x.property).choose_spec.1⟩
    mul_assoc := fun a b c ↦ Subtype.ext <| h.assoc a a.property b b.property c c.property
      (h.closed _ a.property _ b.property) (h.closed _ b.property _ c.property)
      (Or.inl (h.closed _ (h.closed _ a.property _ b.property) _ c.property))
    one_mul := fun x ↦ Subtype.ext (hid x x.property).1
    mul_one := fun x ↦ Subtype.ext (hid x x.property).2
    inv_mul_cancel := fun x ↦ Subtype.ext (h.exists_inverse he hid x.property).choose_spec.2.1 }

/-- Compatibility is definitional, not just an abstract isomorphism of carriers. -/
theorem Postulates.group_mul (h : Postulates s op) (hs : s.Nonempty) (a b : s) :
    ((h.group hs).mul a b : A) = op a b := rfl

/-- Huntington 6 and 7. -/
theorem Postulates.cancellation (h : Postulates s op) : LeftCancel s op ∧ RightCancel s op := by
  constructor
  · intro a ha b hb c hc he
    let := h.group ⟨a, ha⟩
    have hh : (⟨a, ha⟩ : s) * ⟨b, hb⟩ = (⟨a, ha⟩ : s) * ⟨c, hc⟩ := Subtype.ext he
    exact congrArg Subtype.val (mul_left_cancel hh)
  · intro a ha b hb c hc he
    let := h.group ⟨a, ha⟩
    have hh : (⟨b, hb⟩ : s) * ⟨a, ha⟩ = (⟨c, hc⟩ : s) * ⟨a, ha⟩ := Subtype.ext he
    exact congrArg Subtype.val (mul_right_cancel hh)

/-- Huntington 8 and 9: each division equation has exactly one solution in the assemblage. -/
theorem Postulates.unique_solutions (h : Postulates s op) {a b : A} (ha : a ∈ s) (hb : b ∈ s) :
    (∃! x : s, op a x = b) ∧ (∃! x : s, op x a = b) := by
  obtain ⟨x, hx, hax⟩ := h.left a ha b hb
  obtain ⟨y, hy, hya⟩ := h.right a ha b hb
  exact ⟨⟨⟨x, hx⟩, hax, fun z hz ↦ Subtype.ext <| h.cancellation.1 a ha z z.property x hx
      (hz.trans hax.symm)⟩,
    ⟨⟨y, hy⟩, hya, fun z hz ↦ Subtype.ext <| h.cancellation.2 a ha z z.property y hy
      (hz.trans hya.symm)⟩⟩

/-- The comparison on p. 298 in Weber's own terms: total multiplication, associativity,
both cancellation laws, and unique solvability of both division equations. -/
theorem postulates_iff_weber :
    Postulates s op ↔ Closed s op ∧
      (∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, op (op a b) c = op a (op b c)) ∧
      LeftCancel s op ∧ RightCancel s op ∧
      ∀ a ∈ s, ∀ b ∈ s, (∃! x : s, op a x = b) ∧ (∃! y : s, op y a = b) := by
  constructor
  · intro h
    refine ⟨h.closed, ?_, h.cancellation.1, h.cancellation.2, fun _ ha _ hb ↦
      h.unique_solutions ha hb⟩
    intro a ha b hb c hc
    exact h.assoc _ ha _ hb _ hc (h.closed _ ha _ hb) (h.closed _ hb _ hc)
      (Or.inl <| h.closed _ (h.closed _ ha _ hb) _ hc)
  · rintro ⟨_, hassoc, _, _, hdiv⟩
    refine ⟨?_, ?_, fun a ha b hb c hc _ _ _ ↦ hassoc a ha b hb c hc⟩
    · intro a ha b hb
      obtain ⟨x, hx, _⟩ := (hdiv a ha b hb).1
      exact ⟨x, x.property, hx⟩
    · intro a ha b hb
      obtain ⟨y, hy, _⟩ := (hdiv a ha b hb).2
      exact ⟨y, y.property, hy⟩

/-- A group structure whose multiplication is the ambient rule implies the three postulates. -/
theorem postulates_of_group (g : Group s) (hm : ∀ a b : s, (g.mul a b : A) = op a b) :
    Postulates s op := by
  let := g
  have mul_rule (a b : s) : ((a * b : s) : A) = op a b := hm a b
  constructor
  · intro a ha b hb
    let a' : s := ⟨a, ha⟩
    let b' : s := ⟨b, hb⟩
    exact ⟨↑(a'⁻¹ * b'), (a'⁻¹ * b').property,
      (mul_rule a' (a'⁻¹ * b')).symm.trans <| congrArg Subtype.val (mul_inv_cancel_left a' b')⟩
  · intro a ha b hb
    let a' : s := ⟨a, ha⟩
    let b' : s := ⟨b, hb⟩
    exact ⟨↑(b' * a'⁻¹), (b' * a'⁻¹).property,
      (mul_rule (b' * a'⁻¹) a').symm.trans <| congrArg Subtype.val (inv_mul_cancel_right b' a')⟩
  · intro a ha b hb c hc _ _ _
    let a' : s := ⟨a, ha⟩
    let b' : s := ⟨b, hb⟩
    let c' : s := ⟨c, hc⟩
    calc op (op a b) c = op (a' * b' : s) c' := by rw [mul_rule]
         _ = ((a' * b' * c' : s) : A) := (mul_rule _ _).symm
         _ = ((a' * (b' * c') : s) : A) := congrArg Subtype.val (mul_assoc a' b' c')
         _ = op a' (b' * c' : s) := mul_rule _ _
         _ = op a (op b c) := by rw [mul_rule]

/-- Equivalence to the ordinary group definition, with the exact carrier and law, pp. 297–298. -/
theorem postulates_iff_group (hs : s.Nonempty) :
    Postulates s op ↔ ∃ g : Group s, ∀ a b : s, (g.mul a b : A) = op a b :=
  ⟨fun h ↦ ⟨h.group hs, h.group_mul hs⟩, fun ⟨g, hm⟩ ↦ postulates_of_group g hm⟩

end Papers.huntington_simplified_group
