/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Ernst Zermelo, "Beweis, daß jede Menge wohlgeordnet werden kann",
Mathematische Annalen 59 (1904), pp. 514–516. Public domain. https://doi.org/10.1007/BF01445300
-/
module

public import Mathlib.Order.InitialSeg

/-! # Zermelo's construction from one fixed assignment -/

@[expose] public section

namespace Papers.zermelo_wohlordnung

universe u
open Set Function
open scoped InitialSeg

/-- An assignment selects a point of each nonempty subset of the ambient set. -/
abbrev Selector (α : Type u) := (s : {t : Set α // t.Nonempty}) → s.val

/-- Saying that the distinguished member of a set is a particular point, without
including a dummy default for the empty set. -/
def Picks {α : Type u} (γ : Selector α) (s : Set α) (x : α) : Prop :=
  ∃ h : s.Nonempty, (γ ⟨s, h⟩ : α) = x

private theorem picks_unique {α : Type u} {γ : Selector α} {s : Set α} {x y : α}
    (hx : Picks γ s x) (hy : Picks γ s y) : x = y := by
  obtain ⟨_, hx⟩ := hx
  obtain ⟨_, hy⟩ := hy
  exact hx.symm.trans hy

/-- The preceding labels at a stage of a labeled strict order. -/
def prior {α ι : Type u} (r : ι → ι → Prop) (label : ι → α) (i : ι) : Set α :=
  {x | ∃ j, r j i ∧ label j = x}

/-- A γ-set in §3: a well-order with distinct labels in the given ambient set,
each equal to the choice from the complement of the preceding labels. -/
structure Segment {α : Type u} (γ : Selector α) where
  /-- A type of positions. -/
  Index : Type u
  /-- A strict relation together with its well-order certificate. -/
  order : {r : Index → Index → Prop // IsWellOrder Index r}
  /-- Distinct positions carry distinct ambient elements. -/
  label : Index ↪ α
  /-- The choice rule for a position. -/
  step : ∀ i, Picks γ (prior order.val label i)ᶜ (label i)

variable {α : Type u} {γ : Selector α}

namespace Segment

/-- The underlying strict relation of the certified order on positions. -/
abbrev rel (s : Segment γ) : s.Index → s.Index → Prop := s.order.val

instance wellOrder (s : Segment γ) : IsWellOrder s.Index s.rel := s.order.property

private theorem prior_image (s t : Segment γ) (e : s.rel ≼i t.rel) (i : s.Index)
    (h : ∀ j, s.rel j i → s.label j = t.label (e j)) :
    prior s.rel s.label i = prior t.rel t.label (e i) := by
  ext x
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨e j, e.map_rel_iff.mpr hj, (h j hj).symm⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨j, rfl⟩ := e.mem_range_of_rel hk
    have hj := e.map_rel_iff.mp hk
    exact ⟨j, hj, h j hj⟩

/-- The key rigidity in §5: an initial embedding of two γ-sets for the *same*
choice function preserves actual labels, not merely their order types. -/
theorem label_initial (s t : Segment γ) (e : s.rel ≼i t.rel) (i : s.Index) :
    s.label i = t.label (e i) := by
  induction i using s.wellOrder.wf.induction with
  | h i ih =>
    have hi := s.step i
    rw [prior_image s t e i ih] at hi
    exact picks_unique hi (t.step _)

/-- One γ-set is literally an initial part of the other, under the labeling
in the ambient set. A non-surjective initial embedding into a well-order has
principal range. -/
theorem initial_comparison (s t : Segment γ) :
    (∃ e : s.rel ≼i t.rel, ∀ i, s.label i = t.label (e i)) ∨
    (∃ e : t.rel ≼i s.rel, ∀ i, t.label i = s.label (e i)) := by
  cases InitialSeg.total s.rel t.rel with
  | inl e => exact Or.inl ⟨e, label_initial s t e⟩
  | inr e => exact Or.inr ⟨e, label_initial t s e⟩

/-- The sharp form of §5: either the labeled orders are identical up to
reindexing, or one is exactly the segment below a *point* of the other. -/
theorem principal_comparison (s t : Segment γ) :
    (∃ e : s.rel ≺i t.rel, ∀ i, s.label i = t.label (e i)) ∨
    (∃ e : s.rel ≃r t.rel, ∀ i, s.label i = t.label (e i)) ∨
    (∃ e : t.rel ≺i s.rel, ∀ i, t.label i = s.label (e i)) := by
  rcases PrincipalSeg.trichotomy s.rel t.rel with e | e | e
  · exact Or.inl ⟨e, label_initial s t e⟩
  · exact Or.inr (Or.inl ⟨e, label_initial s t e.toInitialSeg⟩)
  · exact Or.inr (Or.inr ⟨e, label_initial t s e⟩)

/-- §6: every occurrence of a label has the very same set of predecessors. -/
theorem prior_agreement (s t : Segment γ) {i : s.Index} {j : t.Index}
    (h : s.label i = t.label j) : prior s.rel s.label i = prior t.rel t.label j := by
  rcases initial_comparison s t with ⟨e, he⟩ | ⟨e, he⟩
  · have heq : e i = j := t.label.injective ((he i).symm.trans h)
    subst j
    exact prior_image s t e i fun k _ ↦ he k
  · have heq : e j = i := s.label.injective ((he j).symm.trans h.symm)
    subst i
    exact (prior_image t s e j fun k _ ↦ he k).symm

/-- The second consequence in §6: the order of two shared labels cannot
depend on which segment is used to compare them. -/
theorem order_agreement (s t : Segment γ) {i j : s.Index} {k l : t.Index}
    (hik : s.label i = t.label k) (hjl : s.label j = t.label l) :
    s.rel i j ↔ t.rel k l := by
  have eq := prior_agreement s t hjl
  constructor
  · intro h
    have hx : s.label i ∈ prior s.rel s.label j := ⟨i, h, rfl⟩
    rw [eq, hik] at hx
    obtain ⟨q, hq, e⟩ := hx
    exact t.label.injective e ▸ hq
  · intro h
    have hx : t.label k ∈ prior t.rel t.label l := ⟨k, h, rfl⟩
    rw [← eq, ← hik] at hx
    obtain ⟨q, hq, e⟩ := hx
    exact s.label.injective e ▸ hq

/-- The empty ordering, available even if the ambient set is empty. -/
def empty (γ : Selector α) : Segment γ where
  Index := PEmpty
  order := ⟨emptyRelation, inferInstance⟩
  label := ⟨PEmpty.elim, fun x ↦ x.elim⟩
  step i := i.elim

/-- The successor operation used in §§4 and 7(V). All existing positions
come first and the distinguished point of the remainder is appended last. -/
def append (s : Segment γ) (hn : (range s.label)ᶜ.Nonempty) : Segment γ := by
  let a : α := γ ⟨(range s.label)ᶜ, hn⟩
  have ha : a ∉ range s.label := (γ ⟨_, hn⟩).property
  let f : s.Index ⊕ PUnit.{u+1} → α := Sum.elim s.label fun _ ↦ a
  have hf : Injective f := by
    intro i j
    obtain i | ⟨⟩ := i <;> obtain j | ⟨⟩ := j
    · exact fun h ↦ congrArg Sum.inl (s.label.injective h)
    · exact fun h ↦ (ha ⟨i, h⟩).elim
    · exact fun h ↦ (ha ⟨j, h.symm⟩).elim
    · exact fun _ ↦ rfl
  refine { Index := s.Index ⊕ PUnit.{u+1}, order := ⟨Sum.Lex s.rel emptyRelation, inferInstance⟩,
           label := ⟨f, hf⟩, step := ?_ }
  rintro (i | ⟨⟩)
  · have h : prior (Sum.Lex s.rel emptyRelation) f (.inl i) = prior s.rel s.label i := by
      ext x
      constructor
      · rintro ⟨j | ⟨⟩, hj, hx⟩
        · exact ⟨j, Sum.lex_inl_inl.mp hj, hx⟩
        · cases hj
      · rintro ⟨j, hj, hx⟩
        exact ⟨.inl j, Sum.lex_inl_inl.mpr hj, hx⟩
    change Picks γ (prior _ f _)ᶜ (s.label i)
    rw [h]
    exact s.step i
  · have h : prior (Sum.Lex s.rel emptyRelation) f (.inr PUnit.unit) = range s.label := by
      ext x
      constructor
      · rintro ⟨j | ⟨⟩, hj, hx⟩
        · exact ⟨j, hx⟩
        · exact (Sum.lex_inr_inr.mp hj).elim
      · rintro ⟨j, rfl⟩
        exact ⟨.inl j, Sum.Lex.sep _ _, rfl⟩
    change Picks γ (prior _ f _)ᶜ a
    rw [h]
    exact ⟨hn, rfl⟩

/-- The first one-point example in §4, whenever the ambient set has a point. -/
def singleton (γ : Selector α) (a : α) (ha : Picks γ univ a) : Segment γ where
  Index := PUnit.{u+1}
  order := ⟨emptyRelation, inferInstance⟩
  label := ⟨fun _ ↦ a, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  step i := by
    change Picks γ (prior (@emptyRelation PUnit.{u+1}) (fun _ ↦ a) i)ᶜ a
    simpa [prior, empty_relation_apply] using ha

end Segment

/-- The union of the labels of all γ-sets. Impredicativity of Prop keeps this
a subset of the original ambient set, not a set of all large ordinals. -/
def covered (γ : Selector α) : Set α :=
  {x | ∃ (s : Segment γ) (i : s.Index), s.label i = x}

/-- Precedence in some γ-set, the candidate order on the union. -/
def precedes (γ : Selector α) (x y : α) : Prop :=
  ∃ (s : Segment γ) (i : s.Index), s.label i = y ∧ x ∈ prior s.rel s.label i

/-- §§6–7: precedence on the union can be tested in *any* segment containing
the later point. -/
theorem precedes_iff (s : Segment γ) (i : s.Index) (x : α) :
    precedes γ x (s.label i) ↔ x ∈ prior s.rel s.label i := by
  constructor
  · rintro ⟨t, j, h, hx⟩
    rwa [t.prior_agreement s h] at hx
  · exact fun hx ↦ ⟨s, i, rfl, hx⟩

/-- The two-point example in §4: first choose from the whole set and then
from its complement after deleting the first choice. -/
theorem first_two {a b : α} (ha : Picks γ univ a) (hb : Picks γ {a}ᶜ b) :
    precedes γ a b := by
  let s := Segment.singleton γ a ha
  have eq : range s.label = {a} := by
    ext x
    constructor
    · rintro ⟨_, rfl⟩
      rfl
    · rintro (rfl : x = a)
      exact ⟨PUnit.unit, rfl⟩
  rw [← eq] at hb
  obtain ⟨hn, he⟩ := hb
  exact ⟨s.append hn, .inr PUnit.unit, he, .inl PUnit.unit, Sum.Lex.sep _ _, rfl⟩

private theorem common_segment {x y : α} (hx : x ∈ covered γ) (hy : y ∈ covered γ) :
    ∃ (s : Segment γ) (i j : s.Index), s.label i = x ∧ s.label j = y := by
  obtain ⟨s, i, rfl⟩ := hx
  obtain ⟨t, j, rfl⟩ := hy
  rcases s.initial_comparison t with ⟨e, he⟩ | ⟨e, he⟩
  · exact ⟨t, e i, j, (he i).symm, rfl⟩
  · exact ⟨s, i, e j, rfl, (he j).symm⟩

private theorem union_accessible (s : Segment γ) (i : s.Index) :
    Acc (fun a b : covered γ ↦ precedes γ a.val b.val) ⟨s.label i, s, i, rfl⟩ := by
  induction i using s.wellOrder.wf.induction with
  | h i ih =>
    refine .intro _ fun y hy ↦ ?_
    obtain ⟨j, hj, he⟩ := (precedes_iff s i y.val).mp hy
    have eq : (⟨s.label j, s, j, rfl⟩ : covered γ) = y := Subtype.ext he
    exact eq ▸ ih j hj

/-- §§7(I–III): gluing precedence produces a genuine well-order. -/
theorem union_well_order (γ : Selector α) :
    IsWellOrder (covered γ) (fun x y ↦ precedes γ x.val y.val) where
  trichotomous x y hxy hyx := by
    obtain ⟨s, i, j, hi, hj⟩ := common_segment x.property y.property
    apply Subtype.ext
    rw [← hi, ← hj]
    rcases trichotomous_of s.rel i j with h | rfl | h
    · exact (hxy ⟨s, j, hj, i, h, hi⟩).elim
    · rfl
    · exact (hyx ⟨s, i, hi, j, h, hj⟩).elim
  wf := ⟨fun x ↦ by
    obtain ⟨s, i, he⟩ := x.property
    have eq : (⟨s.label i, s, i, rfl⟩ : covered γ) = x := Subtype.ext he
    exact eq ▸ union_accessible s i⟩

/-- §7(IV): the union with this order is itself a γ-set. -/
def unionSegment (γ : Selector α) : Segment γ where
  Index := covered γ
  order := ⟨fun x y ↦ precedes γ x.val y.val, union_well_order γ⟩
  label := Function.Embedding.subtype _
  step x := by
    obtain ⟨s, i, hi⟩ := x.property
    have eq : prior (fun a b : covered γ ↦ precedes γ a.val b.val) Subtype.val x =
        prior s.rel s.label i := by
      ext y
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact (precedes_iff s i j.val).mp (hi.symm ▸ hj)
      · rintro ⟨j, hj, h⟩
        exact ⟨⟨s.label j, s, j, rfl⟩, ⟨s, i, hi, j, hj, rfl⟩, h⟩
    change Picks γ (prior _ Subtype.val x)ᶜ x.val
    rw [eq, ← hi]
    exact s.step i

/-- §7(V): a missing point would allow the union itself to be extended. -/
theorem covered_eq_univ (γ : Selector α) : covered γ = univ := by
  apply Set.eq_univ_of_forall
  intro x
  by_contra hx
  let s := unionSegment γ
  have hn : (range s.label)ᶜ.Nonempty := ⟨x, fun ⟨i, hi⟩ ↦ hx (hi ▸ i.property)⟩
  let a : α := γ ⟨(range s.label)ᶜ, hn⟩
  have ha : a ∉ range s.label := (γ ⟨_, hn⟩).property
  have hc : a ∈ covered γ := ⟨s.append hn, Sum.inr PUnit.unit, rfl⟩
  exact ha ⟨⟨a, hc⟩, rfl⟩

end Papers.zermelo_wohlordnung
