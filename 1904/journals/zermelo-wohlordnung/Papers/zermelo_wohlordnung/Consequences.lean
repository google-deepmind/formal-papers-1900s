/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Ernst Zermelo, "Beweis, daß jede Menge wohlgeordnet werden kann",
Mathematische Annalen 59 (1904), pp. 514–516. Public domain. https://doi.org/10.1007/BF01445300
-/
module

public import Papers.zermelo_wohlordnung.Construction
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-! # The fixed-choice well-order and the cardinal consequences on p. 516 -/

@[expose] public section

namespace Papers.zermelo_wohlordnung

open Set Function Cardinal
open scoped Cardinal
universe u
variable {α : Type u}

/-- The choice rule on the *whole* ambient type, using the actual labels. -/
def Compatible (γ : Selector α) (r : α → α → Prop) : Prop :=
  ∀ x, Picks γ {y | ¬r y x} x

/-- Every fixed assignment determines exactly one compatible well-order. -/
theorem fixed_assignment (γ : Selector α) :
    ∃! r : α → α → Prop, IsWellOrder α r ∧ Compatible γ r := by
  have allCovered (x : α) : x ∈ covered γ := by rw [covered_eq_univ]; trivial
  let f (x : α) : covered γ := ⟨x, allCovered x⟩
  have hw := union_well_order γ
  have hwo : IsWellOrder α (precedes γ) := {
    trichotomous := fun x y hxy hyx ↦ congrArg Subtype.val
      (hw.trichotomous (f x) (f y) hxy hyx)
    wf := InvImage.wf f hw.wf }
  refine ⟨precedes γ, ⟨hwo, ?_⟩, ?_⟩
  · intro x
    obtain ⟨s, i, hi⟩ := allCovered x
    subst x
    have eq : {y | ¬precedes γ y (s.label i)} = (prior s.rel s.label i)ᶜ :=
      Set.ext fun y ↦ not_congr (precedes_iff s i y)
    rw [eq]
    exact s.step i
  · rintro r ⟨hr, hc⟩
    let s : Segment γ := {
      Index := α, order := ⟨r, hr⟩, label := Function.Embedding.refl α,
      step := fun i ↦ by
        have e : prior r (Function.Embedding.refl α) i = {y | r y i} := by
          ext y
          simp [prior]
        rw [e]
        exact hc i }
    funext x y
    apply propext
    simpa [s, prior] using (precedes_iff s y x).symm

/-- Taking a member from each nonempty subset produces an assignment by choice. -/
noncomputable def chooseAssignment (α : Type u) : Selector α :=
  fun s ↦ ⟨s.property.choose, s.property.choose_spec⟩

/-- The paper's title conclusion, following from the preceding construction. -/
theorem well_ordering (α : Type u) : ∃ r : α → α → Prop, IsWellOrder α r := by
  obtain ⟨r, hr, _⟩ := fixed_assignment (chooseAssignment α)
  exact ⟨r, hr.1⟩

/-- §2: count assignments as a product, including the empty ambient type. -/
theorem assignment_count (α : Type u) :
    #(Selector α) = Cardinal.prod (fun s : {t : Set α // t.Nonempty} ↦ #s.val) ∧
    #(Selector α) ≠ 0 :=
  ⟨Cardinal.mk_pi _, Cardinal.mk_ne_zero_iff.mpr ⟨chooseAssignment α⟩⟩

/-- An explicit form of the axiom of choice cited on p. 516. -/
theorem choice_product {ι : Type*} (A : ι → Type*) (h : ∀ i, Nonempty (A i)) :
    Nonempty (∀ i, A i) := ⟨fun i ↦ (h i).some⟩

/-- All infinite cardinals are alephs, with the three printed arithmetic identities. -/
theorem transfinite_corollaries (c : Cardinal.{u}) (hc : ℵ₀ ≤ c) :
    (∃ o, ℵ_ o = c) ∧ 2 * c = c ∧ ℵ₀ * c = c ∧ c ^ 2 = c :=
  ⟨Cardinal.mem_range_aleph_iff.mpr hc,
    Cardinal.mul_eq_right hc ((Cardinal.ofNat_le_aleph0 (n := 2)).trans hc) two_ne_zero,
    Cardinal.aleph0_mul_eq hc, by rw [pow_two, Cardinal.mul_eq_self hc]⟩

/-- The comparison of any two sets; an embedding is a bijection onto its image. -/
theorem comparable (α β : Type u) : Nonempty (α ↪ β) ∨ Nonempty (β ↪ α) :=
  Function.Embedding.total α β

/-- For a partition indexed by its nonempty parts, the index map is a
surjection; choosing a representative gives the cardinal upper bound. -/
theorem number_of_parts {ι : Type u} (part : α → ι) (h : Surjective part) :
    #ι ≤ #α := Cardinal.mk_le_of_surjective h

private noncomputable def leastNat : Selector ℕ :=
  fun s ↦ ⟨wellFounded_lt.min s.val s.property, wellFounded_lt.min_mem _ _⟩

private noncomputable def modifiedNat : Selector ℕ := by
  classical
  exact fun s ↦ if h : s.val = {0, 2} then ⟨2, by simp [h]⟩ else leastNat s

/-- Distinct assignments need not give different orders (p. 516). The two
selectors differ on {0,2}, which is not a tail of the usual order on ℕ. -/
theorem distinct_assignments_same_order :
    ∃ γ δ : Selector ℕ, γ ≠ δ ∧ Compatible γ (· < ·) ∧ Compatible δ (· < ·) := by
  classical
  have least (x : ℕ) : Picks leastNat {y | ¬y < x} x :=
    ⟨⟨x, lt_irrefl _⟩, wellFounded_lt.min_eq_of_forall_not_lt
      (m := x) (lt_irrefl _) (fun y hy ↦ hy)⟩
  have hzero : (0 : ℕ) ∈ ({0, 2} : Set ℕ) := by simp
  let special : {s : Set ℕ // s.Nonempty} := ⟨{0, 2}, 0, hzero⟩
  refine ⟨leastNat, modifiedNat, ?_, least, ?_⟩
  · intro h
    have hz : (leastNat special : ℕ) = 0 :=
      wellFounded_lt.min_eq_of_forall_not_lt hzero (fun y _ ↦ Nat.not_lt_zero y)
    have ht : (modifiedNat special : ℕ) = 2 := by simp [modifiedNat, special]
    have he := congrArg Subtype.val (congrFun h special)
    exact (by decide : (0 : ℕ) ≠ 2) (hz.symm.trans (he.trans ht))
  · intro x
    have hne : {y : ℕ | ¬y < x} ≠ {0, 2} := by
      intro h
      have h0 : ¬0 < x := by change 0 ∈ {y : ℕ | ¬y < x}; rw [h]; exact hzero
      have hx : x = 0 := Nat.eq_zero_of_not_pos h0
      subst x
      have h1 : (1 : ℕ) ∈ ({0, 2} : Set ℕ) := by rw [← h]; exact Nat.not_lt_zero 1
      simp at h1
    obtain ⟨hn, hx⟩ := least x
    exact ⟨hn, by simpa only [modifiedNat, dite_eq_right hne] using hx⟩

end Papers.zermelo_wohlordnung
