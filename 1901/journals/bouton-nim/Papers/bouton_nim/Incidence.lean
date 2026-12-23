/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
Based on C. L. Bouton, "Nim, A Game with a Complete Mathematical Theory",
Annals of Mathematics 3 (1901–1902), 35–39, https://doi.org/10.2307/1967631 (public domain).
-/
module

public import Papers.bouton_nim.Game
public import Mathlib.Data.Sym.Card
public import Mathlib.Order.Interval.Finset.Nat

/-! # The incidence count for positive unordered three-heap positions

A sample is a multiset of cardinality three. Distinct ordered pairs of positive
heaps complete uniquely to normal-safe samples. Each such sample arises six times.
-/

@[expose] public section

namespace Papers.bouton_nim

/-- Allowed positive heap sizes on page 37. -/
def points (n : ℕ) : Finset ℕ := Finset.Ioo 0 (2^n)

/-- Actual sample space, with all permutations identified and repetitions allowed. -/
def samples (n : ℕ) : Finset (Sym ℕ 3) := (points n).sym 3

/-- An unordered triple; repeats have their full multiplicities. -/
def tri (a b c : ℕ) : Sym ℕ 3 := ⟨{a,b,c}, by simp⟩

theorem mem_tri {a b c x : ℕ} : x ∈ tri a b c ↔ x = a ∨ x = b ∨ x = c := by
  change x ∈ ({a,b,c} : Multiset ℕ) ↔ _
  simp [Multiset.insert_eq_cons]

theorem mem_samples_tri {n a b c : ℕ} :
    tri a b c ∈ samples n ↔ a ∈ points n ∧ b ∈ points n ∧ c ∈ points n := by
  rw [samples, Finset.mem_sym_iff]
  constructor
  · intro h
    exact ⟨h _ (mem_tri.mpr (.inl rfl)), h _ (mem_tri.mpr (.inr (.inl rfl))),
      h _ (mem_tri.mpr (.inr (.inr rfl)))⟩
  · rintro ⟨ha,hb,hc⟩ x hx
    rcases mem_tri.mp hx with rfl | rfl | rfl <;> assumption

theorem nim_perm {s t : List ℕ} (h : s.Perm t) : nim s = nim t := by
  induction h with
  | nil => rfl
  | cons a h ih => simp [ih]
  | swap a b s => simp [Nat.xor_left_comm]
  | trans h k ih ik => exact ih.trans ik

/-- The order of the representative list does not affect the nim sum. -/
noncomputable def sampleXor (s : Sym ℕ 3) : ℕ := nim s.val.toList

theorem sampleXor_tri (a b c : ℕ) : sampleXor (tri a b c) = (a ^^^ b) ^^^ c := by
  have hp : ((tri a b c).val.toList).Perm [a,b,c] :=
    Multiset.coe_eq_coe.mp (Multiset.coe_toList _)
  rw [sampleXor, nim_perm hp]
  simp [Nat.xor_assoc]

/-- §3 normal safety, computed on precisely the same unlabelled sample space. -/
noncomputable def safeSamples (n : ℕ) : Finset (Sym ℕ 3) :=
  (samples n).filter (fun s => sampleXor s = 0)

theorem mem_safeSamples {n : ℕ} {s : Sym ℕ 3} :
    s ∈ safeSamples n ↔ s ∈ samples n ∧ losing false s.val.toList := by
  rw [safeSamples, Finset.mem_filter, losing_normal_iff]
  rfl

/-- The unique completion of an ordered pair. -/
def line (p : ℕ × ℕ) : Sym ℕ 3 := tri p.1 p.2 (p.1 ^^^ p.2)

/-- Its support as a finset (repetition is not lost in the actual sample). -/
def supp (p : ℕ × ℕ) : Finset ℕ := {p.1, p.2, p.1 ^^^ p.2}

theorem mem_line {x : ℕ} {p : ℕ × ℕ} : x ∈ line p ↔ x ∈ supp p := by
  simp [line, supp, mem_tri]

theorem line_swap (x y : ℕ) : line (y,x) = line (x,y) := by
  apply Subtype.ext
  change ({y,x,y ^^^ x} : Multiset ℕ) = {x,y,x ^^^ y}
  rw [Nat.xor_comm y x]
  exact Multiset.cons_swap _ _ _

theorem line_flip (x y : ℕ) : line (x,x ^^^ y) = line (x,y) := by
  apply Subtype.ext
  change ({x,x ^^^ y,x ^^^ (x ^^^ y)} : Multiset ℕ) = {x,y,x ^^^ y}
  rw [Nat.xor_xor_cancel_left]
  exact congrArg (Multiset.cons x) (Multiset.pair_comm ..)

private theorem xor_sizes {p : ℕ × ℕ} {n : ℕ} (hp : p ∈ (points n).offDiag) :
    p.1 ^^^ p.2 ∈ points n := by
  obtain ⟨hx,hy,hne⟩ := Finset.mem_offDiag.mp hp
  obtain ⟨_,hx'⟩ := Finset.mem_Ioo.mp hx
  obtain ⟨_,hy'⟩ := Finset.mem_Ioo.mp hy
  exact Finset.mem_Ioo.mpr ⟨Nat.pos_of_ne_zero (Nat.xor_ne_zero_iff.mpr hne),
    Nat.xor_lt_two_pow hx' hy'⟩

theorem safeSamples_image (n : ℕ) : safeSamples n = (points n).offDiag.image line := by
  ext s
  constructor
  · intro h
    obtain ⟨a,b,c,hm⟩ := Multiset.card_eq_three.mp s.property
    have eq : s = tri a b c := Subtype.ext hm
    subst s
    obtain ⟨he,hx⟩ := Finset.mem_filter.mp h
    obtain ⟨ha,hb,hc⟩ := mem_samples_tri.mp he
    have hxy : a ^^^ b = c := Nat.xor_eq_zero_iff.mp ((sampleXor_tri ..).symm.trans hx)
    have hab : a ≠ b := by
      rintro rfl
      have : 0 < c := (Finset.mem_Ioo.mp hc).1
      simp [Nat.xor_self] at hxy
      omega
    exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_offDiag.mpr ⟨ha,hb,hab⟩,
      by simp [line, hxy]⟩
  · intro h
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨ha,hb,_⟩ := Finset.mem_offDiag.mp hp
    exact Finset.mem_filter.mpr ⟨mem_samples_tri.mpr ⟨ha,hb,xor_sizes hp⟩,
      by simp [line, sampleXor_tri]⟩

private theorem line_of_pair {x y a b : ℕ} (h : a ≠ b) (ha : a ∈ supp (x, y))
    (hb : b ∈ supp (x, y)) : line (a,b) = line (x,y) := by
  simp only [supp, Finset.mem_insert, Finset.mem_singleton] at ha hb
  have hy : line (y,x ^^^ y) = line (x,y) := by
    rw [Nat.xor_comm x y]
    exact (line_flip y x).trans (line_swap x y)
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact (h rfl).elim
  · rfl
  · exact line_flip _ _
  · exact line_swap _ _
  · exact (h rfl).elim
  · exact hy
  · exact (line_swap _ _).trans (line_flip _ _)
  · exact (line_swap _ _).trans hy
  · exact (h rfl).elim

private theorem supp_subset {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ (points n).offDiag) :
    supp p ⊆ points n := by
  obtain ⟨ha,hb,_⟩ := Finset.mem_offDiag.mp hp
  intro x hx
  simp only [supp, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact xor_sizes hp

theorem pair_fiber {n : ℕ} (p : ℕ × ℕ) (hp : p ∈ (points n).offDiag) :
    ((points n).offDiag.filter (fun q => line q = line p)) = (supp p).offDiag := by
  ext q
  constructor
  · intro h
    obtain ⟨hq,he⟩ := Finset.mem_filter.mp h
    obtain ⟨_,_,hne⟩ := Finset.mem_offDiag.mp hq
    have ha : q.1 ∈ line q := mem_tri.mpr (.inl rfl)
    have hb : q.2 ∈ line q := mem_tri.mpr (.inr (.inl rfl))
    rw [he] at ha hb
    exact Finset.mem_offDiag.mpr ⟨mem_line.mp ha, mem_line.mp hb, hne⟩
  · intro h
    obtain ⟨ha,hb,hne⟩ := Finset.mem_offDiag.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨supp_subset hp ha, supp_subset hp hb, hne⟩,
      line_of_pair hne ha hb⟩

private theorem supp_card {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ (points n).offDiag) :
    (supp p).card = 3 := by
  obtain ⟨ha,hb,hab⟩ := Finset.mem_offDiag.mp hp
  have ha' := (Finset.mem_Ioo.mp ha).1
  have hb' := (Finset.mem_Ioo.mp hb).1
  have h₁ : p.1 ≠ p.1 ^^^ p.2 := by
    intro hh
    have z := congrArg (fun x => p.1 ^^^ x) hh
    simp only [Nat.xor_self, Nat.xor_xor_cancel_left] at z
    omega
  have h₂ : p.2 ≠ p.1 ^^^ p.2 := by
    intro hh
    have z := congrArg (fun x => x ^^^ p.2) hh
    simp only [Nat.xor_self, Nat.xor_xor_cancel_right] at z
    omega
  simp [supp, hab, h₁, h₂]

/-- Each safe unordered initial position corresponds to precisely 6 ordered
pairs of unequal positive piles. -/
theorem six_mul_safe (n : ℕ) :
    6 * (safeSamples n).card = (points n).card * ((points n).card - 1) := by
  have h := Finset.card_eq_sum_card_image line (points n).offDiag
  have hf : ∀ s ∈ (points n).offDiag.image line,
      ((points n).offDiag.filter (fun q => line q = s)).card = 6 := by
    intro s hs
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hs
    rw [pair_fiber p hp, Finset.offDiag_card, supp_card hp]
  rw [Finset.sum_congr rfl hf] at h
  simpa [safeSamples_image, Finset.offDiag_card, Nat.mul_sub_one, Nat.mul_comm] using h.symm

/-- Stars and bars, with repetition genuinely retained. -/
theorem samples_choose (n : ℕ) :
    (samples n).card = ((points n).card + 3 - 1).choose 3 := by
  have he : Finset.univ = (points n).attach := rfl
  have hm := Finset.sym_map (n := 3) (Function.Embedding.subtype (· ∈ points n))
    (points n).attach
  rw [Finset.attach_map_val, ← he, Finset.sym_univ] at hm
  rw [samples, hm, Finset.card_map, Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_coe]

/-- Equivalent denominator formula with no division conventions. -/
theorem six_mul_samples (n : ℕ) :
    6 * (samples n).card = (points n).card * ((points n).card + 1) * ((points n).card + 2) := by
  rw [samples_choose]
  have h := Nat.ascFactorial_eq_factorial_mul_choose' (points n).card 3
  have hf : Nat.factorial 3 = 6 := by decide
  simpa [hf, Nat.ascFactorial_succ, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using h.symm

end Papers.bouton_nim
