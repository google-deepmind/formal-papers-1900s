/-
Released under Apache 2.0 license as described in the file LICENSE.
Source: Jules König, "Sur la théorie des ensembles", C. R. Acad. Sci. 143 (1906), 110–112.
-/
module

public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Relation

/-! # König's alternating strings: roots, intersections and periodic strings -/

namespace Papers.konig_equivalence_strings

@[expose] public section

universe u v
variable {V : Type u} {X : Type u} {Y : Type v}

/-- A point of a string occurs to the right of another one if every successor-closed
predicate containing the second point contains the first. Zero movement is allowed. -/
def Follows (s : V → V) (a b : V) : Prop :=
  ∀ P : V → Prop, P a → (∀ x, P x → P (s x)) → P b

private theorem follows_refl (s : V → V) (x : V) : Follows s x x := fun _ h _ ↦ h

private theorem follows_next {s : V → V} {a b : V} (h : Follows s a b) : Follows s a (s b) :=
  fun P ha hs ↦ hs b (h P ha hs)

/-- The directed predicate closure agrees with ordinary (finite, possibly empty)
successor paths. This comparison is not needed to construct the matching. -/
theorem follows_iff_path (s : V → V) (a b : V) :
    Follows s a b ↔ Relation.ReflTransGen (fun x y ↦ s x = y) a b := by
  constructor
  · intro h
    exact h _ .refl (fun _ hx ↦ hx.tail rfl)
  · intro h
    induction h with
    | refl => exact follows_refl s a
    | tail _ e ih => exact e ▸ follows_next ih

private theorem follows_cases {s : V → V} {a b : V} (h : Follows s a b) :
    b = a ∨ ∃ c, Follows s a c ∧ s c = b := by
  refine h (fun b ↦ b = a ∨ ∃ c, Follows s a c ∧ s c = b) (Or.inl rfl) ?_
  rintro x (rfl | ⟨c,hc,rfl⟩)
  · exact Or.inr ⟨_, follows_refl s x, rfl⟩
  · exact Or.inr ⟨_, follows_next hc, rfl⟩

/-- A left endpoint has no predecessor. -/
def Root (s : V → V) (r : V) : Prop := ¬ ∃ x, s x = r

/-- Two vertices lie on the same maximal string iff they agree on every predicate
invariant across each successor edge. -/
def SameString (s : V → V) (a b : V) : Prop :=
  ∀ P : V → Prop, (∀ x, P x ↔ P (s x)) → (P a ↔ P b)

private theorem same_refl (s : V → V) (a : V) : SameString s a a := fun _ _ ↦ Iff.rfl

private theorem same_symm {s : V → V} {a b : V} (h : SameString s a b) : SameString s b a :=
  fun P hp ↦ (h P hp).symm

private theorem same_trans {s : V → V} {a b c : V} (h : SameString s a b)
    (k : SameString s b c) : SameString s a c := fun P hp ↦ (h P hp).trans (k P hp)

private theorem same_next (s : V → V) (a : V) : SameString s a (s a) := fun _ h ↦ h a

/-- The predicate-based string is exactly the undirected connected component of the
successor graph. Thus unrelated components cannot have been merged by the definition. -/
theorem sameString_iff_generated (s : V → V) (a b : V) :
    SameString s a b ↔ Relation.EqvGen (fun x y ↦ s x = y) a b := by
  constructor
  · intro h
    refine (h (Relation.EqvGen (fun x y ↦ s x = y) a) ?_).mp (.refl a)
    intro x
    have e : Relation.EqvGen (fun x y ↦ s x = y) x (s x) := .rel _ _ rfl
    exact ⟨fun hx ↦ .trans _ _ _ hx e, fun hx ↦ .trans _ _ _ hx (.symm _ _ e)⟩
  · intro h
    induction h with
    | rel x y e => subst y; exact same_next s x
    | refl x => exact same_refl s x
    | symm _ _ _ ih => exact same_symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact same_trans ih₁ ih₂

/-- The two maximal strings through a common vertex are the same at every vertex. -/
theorem intersecting_strings {s : V → V} {a b c : V}
    (ha : SameString s a c) (hb : SameString s b c) (z : V) :
    SameString s a z ↔ SameString s b z := by
  have hab := same_trans ha (same_symm hb)
  exact ⟨same_trans (same_symm hab), same_trans hab⟩

private theorem follows_invariant {s : V → V} (hs : Function.Injective s) {r : V}
    (hr : Root s r) (x : V) : Follows s r x ↔ Follows s r (s x) := by
  refine ⟨follows_next, fun h ↦ ?_⟩
  rcases follows_cases h with h | ⟨z,hz,e⟩
  · exact (hr ⟨x,h⟩).elim
  · exact hs e ▸ hz

/-- A string with a left endpoint consists exactly of the vertices reached going right from it. -/
theorem rooted_string {s : V → V} (hs : Function.Injective s) {r x : V} (hr : Root s r) :
    SameString s r x ↔ Follows s r x := by
  refine ⟨fun h ↦ (h _ (follows_invariant hs hr)).mp (follows_refl s r), fun h P hP ↦ ?_⟩
  exact h (fun z ↦ P r ↔ P z) Iff.rfl (fun z hz ↦ hz.trans (hP z))

/-- A string cannot have two different left endpoints. -/
theorem root_unique {s : V → V} (hs : Function.Injective s) {a b : V}
    (ha : Root s a) (hb : Root s b) (h : SameString s a b) : a = b := by
  rcases follows_cases ((rooted_string hs ha).mp h) with e | ⟨z,_,e⟩
  · exact e.symm
  · exact (hb ⟨z,e⟩).elim

/-- A periodic string returns to its starting point after a nonempty forward path. -/
def Cyclic (s : V → V) (a : V) := Follows s (s a) a

/-- Every vertex on the maximal string has a predecessor (which is unique for injective `s`). -/
def LeftEndless (s : V → V) (a : V) := ∀ b, SameString s a b → ∃ c, s c = b

private theorem cyclic_next_iff {s : V → V} (hs : Function.Injective s) (x : V) :
    Cyclic s x ↔ Cyclic s (s x) := by
  constructor
  · intro h
    exact h (fun z ↦ Follows s (s (s x)) (s z)) (follows_refl s (s (s x)))
      (fun _ hz ↦ follows_next hz)
  · intro h
    have h' := h (fun z ↦ ∃ w, Follows s (s x) w ∧ s w = z)
      ⟨s x, follows_refl s (s x), rfl⟩ (by
        rintro _ ⟨w, hw, rfl⟩
        exact ⟨_, follows_next hw, rfl⟩)
    obtain ⟨w,hw,e⟩ := h'
    exact hs e ▸ hw

/-- Returning by a nonempty path is an invariant of the entire string. -/
theorem periodic_string {s : V → V} (hs : Function.Injective s) {a b : V}
    (h : SameString s a b) : Cyclic s a ↔ Cyclic s b :=
  h _ (cyclic_next_iff hs)

/-- Even in the periodic case singled out on p. 112 the string can be continued to the left. -/
theorem periodic_left_endless {s : V → V} (hs : Function.Injective s) {a : V}
    (hc : Cyclic s a) : LeftEndless s a := by
  intro b hb
  have h := (periodic_string hs hb).mp hc
  rcases follows_cases h with e | ⟨w,_,e⟩
  · exact ⟨b,e.symm⟩
  · exact ⟨w,e⟩

/-- The alternating successor obtained from the two laws (I) and (II). -/
def step (f : X → Y) (g : Y → X) : Sum X Y → Sum X Y
  | .inl x => .inr (f x)
  | .inr y => .inl (g y)

/-- The hypotheses in König's theorem make each predecessor unique when it exists. -/
theorem step_injective {f : X → Y} {g : Y → X} (hf : Function.Injective f)
    (hg : Function.Injective g) : Function.Injective (step f g) := by
  rintro (x | y) (x' | y') h
  · exact congrArg Sum.inl (hf (Sum.inr.inj h))
  · contradiction
  · contradiction
  · exact congrArg Sum.inr (hg (Sum.inl.inj h))

/-- The string has a left endpoint belonging to `X`. -/
def FromX (f : X → Y) (g : Y → X) (v : Sum X Y) := ∃ x, Root (step f g) (.inl x) ∧
  SameString (step f g) (.inl x) v

/-- The string has a left endpoint belonging to `Y`. -/
def FromY (f : X → Y) (g : Y → X) (v : Sum X Y) := ∃ y, Root (step f g) (.inr y) ∧
  SameString (step f g) (.inr y) v

/-- Exact three-way split in the paper. The second conjunct makes the first two
alternatives exclusive; the first equivalence excludes the third from both of them. -/
theorem string_classification {f : X → Y} {g : Y → X} (hf : Function.Injective f)
    (hg : Function.Injective g) (v : Sum X Y) :
    (LeftEndless (step f g) v ↔ ¬ FromX f g v ∧ ¬ FromY f g v) ∧
      ¬ (FromX f g v ∧ FromY f g v) := by
  classical
  constructor
  · constructor
    · intro h
      exact ⟨fun ⟨x, hr, hx⟩ ↦ hr (h _ (same_symm hx)),
        fun ⟨y, hr, hy⟩ ↦ hr (h _ (same_symm hy))⟩
    · rintro ⟨hx,hy⟩ (x | y) hv
      · by_contra hr; exact hx ⟨x,hr,same_symm hv⟩
      · by_contra hr; exact hy ⟨y,hr,same_symm hv⟩
  · rintro ⟨⟨x,hr,hx⟩, ⟨y,ht,hy⟩⟩
    have e := root_unique (step_injective hf hg) hr ht (same_trans hx (same_symm hy))
    contradiction

/-- Moving one place in either direction does not change which side contains the origin. -/
theorem fromY_step {f : X → Y} {g : Y → X} (v : Sum X Y) :
    FromY f g v ↔ FromY f g (step f g v) := by
  constructor
  · rintro ⟨y,hy,h⟩; exact ⟨y,hy,same_trans h (same_next _ _)⟩
  · rintro ⟨y,hy,h⟩; exact ⟨y,hy,same_trans h (same_symm (same_next _ _))⟩

/-- A left vertex has no predecessor exactly when it lies outside the image of the second law. -/
theorem root_inl_iff {f : X → Y} {g : Y → X} {x : X} :
    Root (step f g) (.inl x) ↔ ¬ ∃ y, g y = x := by
  constructor
  · rintro h ⟨y,hy⟩; exact h ⟨.inr y,congrArg Sum.inl hy⟩
  · rintro h ⟨y | y,hy⟩
    · contradiction
    · exact h ⟨y,Sum.inl.inj hy⟩

/-- A right vertex has no predecessor exactly when it lies outside the image of the first law. -/
theorem root_inr_iff {f : X → Y} {g : Y → X} {y : Y} :
    Root (step f g) (.inr y) ↔ ¬ ∃ x, f x = y := by
  constructor
  · rintro h ⟨x,hx⟩; exact h ⟨.inl x,congrArg Sum.inr hx⟩
  · rintro h ⟨x | x,hx⟩
    · exact h ⟨x,Sum.inr.inj hx⟩
    · contradiction

/-- König's matching relation: choose the immediate predecessor precisely on
strings that start in `Y`, and the immediate successor on the others. -/
def Matches (f : X → Y) (g : Y → X) (x : X) (y : Y) : Prop :=
  (¬ FromY f g (.inl x) ∧ f x = y) ∨ (FromY f g (.inl x) ∧ g y = x)

private theorem origin_f (f : X → Y) (g : Y → X) (x : X) :
    FromY f g (.inl x) ↔ FromY f g (.inr (f x)) := fromY_step (.inl x)

private theorem origin_g (f : X → Y) (g : Y → X) (y : Y) :
    FromY f g (.inr y) ↔ FromY f g (.inl (g y)) := fromY_step (.inr y)

/-- Exactly one right-hand partner is assigned at every vertex of `X`. -/
theorem partner_right {f : X → Y} {g : Y → X} (hf : Function.Injective f)
    (hg : Function.Injective g) (x : X) : ∃! y, Matches f g x y := by
  classical
  by_cases h : FromY f g (.inl x)
  · have pre : ∃ y, g y = x := by
      by_contra hn
      have hx : FromX f g (.inl x) := ⟨x,root_inl_iff.mpr hn,same_refl (step f g) (.inl x)⟩
      exact (string_classification hf hg _).2 ⟨hx,h⟩
    obtain ⟨y,hy⟩ := pre
    refine ⟨y, Or.inr ⟨h,hy⟩,?_⟩
    rintro w (⟨hw,_⟩ | ⟨_,hw⟩)
    · exact (hw h).elim
    · exact hg (hw.trans hy.symm)
  · refine ⟨f x, Or.inl ⟨h,rfl⟩,?_⟩
    rintro w (⟨_,hw⟩ | ⟨hw,_⟩)
    · exact hw.symm
    · exact (h hw).elim

/-- Exactly one left-hand partner exists at every vertex of `Y`. -/
theorem partner_left {f : X → Y} {g : Y → X} (hf : Function.Injective f)
    (y : Y) : ∃! x, Matches f g x y := by
  classical
  by_cases h : FromY f g (.inr y)
  · refine ⟨g y, Or.inr ⟨(origin_g f g y).mp h,rfl⟩,?_⟩
    rintro x (⟨hx,e⟩ | ⟨_,e⟩)
    · exact (hx ((origin_f f g x).mpr (e.symm ▸ h))).elim
    · exact e.symm
  · have pre : ∃ x, f x = y := by
      by_contra hn
      exact h ⟨y,root_inr_iff.mpr hn,same_refl (step f g) (.inr y)⟩
    obtain ⟨x,rfl⟩ := pre
    refine ⟨x, Or.inl ⟨fun hx ↦ h ((origin_f f g x).mp hx),rfl⟩,?_⟩
    rintro w (⟨_,e⟩ | ⟨hw,e⟩)
    · exact hf e
    · exact (h ((origin_g f g (f x)).mpr (e.symm ▸ hw))).elim

/-- The actual equivalence determined by König's rule on the three classes of
strings. No independently supplied cardinal-comparison or bijection theorem is used. -/
noncomputable def equivalence {f : X → Y} {g : Y → X} (hf : Function.Injective f)
    (hg : Function.Injective g) : X ≃ Y where
  toFun x := Classical.choose (partner_right hf hg x)
  invFun y := Classical.choose (partner_left (g := g) hf y)
  left_inv x := ((Classical.choose_spec
    (partner_left (g := g) hf (Classical.choose (partner_right hf hg x)))).2
    x (Classical.choose_spec (partner_right hf hg x)).1).symm
  right_inv y := ((Classical.choose_spec
    (partner_right hf hg (Classical.choose (partner_left (g := g) hf y)))).2
    y (Classical.choose_spec (partner_left (g := g) hf y)).1).symm

/-- The graph of the equivalence is exactly the rule printed on p. 112. -/
theorem equivalence_spec {f : X → Y} {g : Y → X} (hf : Function.Injective f)
    (hg : Function.Injective g) (x : X) (y : Y) :
    equivalence hf hg x = y ↔ Matches f g x y := by
  have h := Classical.choose_spec (partner_right hf hg x)
  exact ⟨fun e ↦ e ▸ h.1, fun hxy ↦ (h.2 y hxy).symm⟩

/-- A string beginning in `X` or extending indefinitely left uses its successor;
a string beginning in `Y` uses its predecessor. -/
theorem matching_rule {f : X → Y} {g : Y → X} (hf : Function.Injective f)
    (hg : Function.Injective g) (x : X) :
    ((FromX f g (.inl x) ∨ LeftEndless (step f g) (.inl x)) →
      equivalence hf hg x = f x) ∧
    (FromY f g (.inl x) → g (equivalence hf hg x) = x) := by
  have split := string_classification hf hg (.inl x)
  constructor
  · intro h
    apply (equivalence_spec hf hg _ _).mpr
    apply Or.inl
    refine ⟨?_,rfl⟩
    rcases h with h | h
    · exact fun hy ↦ split.2 ⟨h,hy⟩
    · exact (split.1.mp h).2
  · intro h
    rcases (equivalence_spec hf hg _ _).mp rfl with ⟨h',_⟩ | ⟨_,e⟩
    · exact (h' h).elim
    · exact e

/-- The note's original formulation with equivalences onto subsets `Y₁` and `X₁`.
It also covers a subset equal to the whole set, the immediate surjective case. -/
theorem equivalent_of_parts (X₁ : X → Prop) (Y₁ : Y → Prop)
    (i : X ≃ Subtype Y₁) (j : Y ≃ Subtype X₁) : Nonempty (X ≃ Y) :=
  ⟨equivalence (Subtype.val_injective.comp i.injective)
    (Subtype.val_injective.comp j.injective)⟩

end

end Papers.konig_equivalence_strings
