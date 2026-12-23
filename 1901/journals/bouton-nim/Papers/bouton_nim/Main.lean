/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
Based on C. L. Bouton, "Nim, A Game with a Complete Mathematical Theory",
Annals of Mathematics 3 (1901–1902), 35–39, https://doi.org/10.2307/1967631 (public domain).
-/
module

public import Papers.bouton_nim.Incidence
public import Papers.bouton_nim.Source
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bouton's exact counts, probability, odds and misère correction -/

@[expose] public section

namespace Papers.bouton_nim

theorem point_card (n : ℕ) : (points n).card = 2^n - 1 := by simp [points]

private theorem normalized_counts {k r : ℕ} (hr : 2 ^ k = r + 1) :
    3 * (safeSamples (k+1)).card = r*(2*r+1) ∧
    3 * (samples (k+1)).card = (r+1)*(2*r+1)*(2*r+3) := by
  have hp : 2^(k+1) = 2*r+2 := by rw [Nat.pow_succ, hr]; omega
  have hc : (points (k+1)).card = 2*r+1 := by rw [point_card, hp]; omega
  have H := six_mul_safe (k+1)
  have K := six_mul_samples (k+1)
  rw [hc, show 2*r+1-1 = 2*r by omega] at H
  rw [hc] at K
  have h₁ : (2*r+1)*(2*r) = 2*(r*(2*r+1)) := by ring
  have h₂ : (2*r+1)*(2*r+1+1)*(2*r+1+2) = 2*((r+1)*(2*r+1)*(2*r+3)) := by ring
  rw [h₁] at H
  rw [h₂] at K
  constructor <;> omega

/-- §§3–4: total and safe counts for positive heaps strictly below `2^(k+1)`,
stated after clearing Bouton's common denominator three. -/
theorem source_counts (k : ℕ) :
    3 * (samples (k+1)).card = 2^k * ((2^(k+1))^2-1) ∧
    3 * (safeSamples (k+1)).card = (2^k-1)*(2^(k+1)-1) := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.two_pow_pos k).ne'
  have hp : 2^(k+1) = 2*r+2 := by rw [Nat.pow_succ, hr]; omega
  obtain ⟨hs,ht⟩ := normalized_counts hr
  have sq : (2*r+2)^2 = (2*r+1)*(2*r+3)+1 := by ring
  constructor
  · rw [hr, hp, sq, Nat.add_sub_cancel]
    simpa only [Nat.succ_eq_add_one, Nat.mul_assoc] using ht
  · rw [hr, hp]
    simpa only [Nat.succ_sub_one, show 2*r+2-1=2*r+1 by omega] using hs

/-- Uniform over unordered positive triples with repetitions, not independent ordered draws. -/
noncomputable def secondChance (n : ℕ) : ℚ :=
  ((safeSamples n).card : ℚ) / (samples n).card

/-- The first player's winning odds relative to the second player. -/
noncomputable def firstOdds (n : ℕ) : ℚ :=
  ((samples n).card - (safeSamples n).card : ℚ) / (safeSamples n).card

private theorem rational_counts {k r : ℕ} (hr : 2 ^ k = r + 1) :
    ((safeSamples (k+1)).card : ℚ) = r*(2*(r : ℚ)+1)/3 ∧
    ((samples (k+1)).card : ℚ) = (r+1)*(2*(r : ℚ)+1)*(2*r+3)/3 := by
  obtain ⟨hs,ht⟩ := normalized_counts hr
  have hs' : (3 : ℚ)*(safeSamples (k+1)).card = r*(2*(r : ℚ)+1) := by exact_mod_cast hs
  have ht' : (3 : ℚ)*(samples (k+1)).card = (r+1)*(2*(r : ℚ)+1)*(2*r+3) := by
    exact_mod_cast ht
  constructor
  · apply (eq_div_iff (by decide : (3 : ℚ) ≠ 0)).mpr
    rwa [mul_comm]
  · apply (eq_div_iff (by decide : (3 : ℚ) ≠ 0)).mpr
    rwa [mul_comm]

/-- §3 second-player probability, including `k=0`, when there is no safe opening. -/
theorem source_probability (k : ℕ) : secondChance (k+1) =
    ((2 : ℚ)^k-1)/((2 : ℚ)^k*(2^(k+1)+1)) := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.two_pow_pos k).ne'
  obtain ⟨hs,ht⟩ := rational_counts hr
  have hr' : (2 : ℚ)^k = (r : ℚ)+1 := by exact_mod_cast hr
  rw [secondChance, hs, ht, pow_succ, hr']
  have h₁ : (r : ℚ)+1 ≠ 0 := by positivity
  have h₂ : 2*(r : ℚ)+1 ≠ 0 := by positivity
  have h₃ : 2*(r : ℚ)+3 ≠ 0 := by positivity
  have h₄ : ((r : ℚ)+1)*2+1 ≠ 0 := by positivity
  field_simp
  ring

/-- §3 first-player odds. The denominator is zero for one-bit heaps, so the paper's
finite odds expression properly starts with two-bit heaps. -/
theorem source_odds (k : ℕ) (hk : 0 < k) : firstOdds (k+1) =
    2^(k+1)+2+3/((2 : ℚ)^k-1) := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.two_pow_pos k).ne'
  obtain ⟨hs,ht⟩ := rational_counts hr
  have hp : 1 < (2 : ℕ)^k := one_lt_pow₀ (by decide) hk.ne'
  have rpos : 0 < r := by omega
  have hr' : (2 : ℚ)^k = (r : ℚ)+1 := by exact_mod_cast hr
  rw [firstOdds, hs, ht, pow_succ, hr', show (r : ℚ) + 1 - 1 = r by ring]
  have hn : (r : ℚ) ≠ 0 := by positivity
  have h₁ : 2*(r : ℚ)+1 ≠ 0 := by positivity
  field_simp
  ring

/-- No use of a computably supplied order on a multiset: the representative has
the same heap-membership predicate as the written triple. -/
private theorem small_tri (a b c : ℕ) :
    Small (tri a b c).val.toList ↔ a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 := by
  have hp : ((tri a b c).val.toList).Perm [a,b,c] :=
    Multiset.coe_eq_coe.mp (Multiset.coe_toList _)
  have h : Small (tri a b c).val.toList ↔ Small [a,b,c] :=
    ⟨fun h x hx => h x (hp.mem_iff.mpr hx), fun h x hx => h x (hp.mem_iff.mp hx)⟩
  simpa only [small_cons, small_nil, and_true] using h

private theorem tri_eq_ones {a b c : ℕ} :
    tri a b c = tri 1 1 1 ↔ a = 1 ∧ b = 1 ∧ c = 1 := by
  constructor
  · intro eq
    have f : ∀ {x}, x ∈ tri a b c → x = 1 := by
      intro x hx
      rw [eq, mem_tri] at hx
      simpa only [or_self] using hx
    exact ⟨f (mem_tri.mpr (.inl rfl)), f (mem_tri.mpr (.inr (.inl rfl))),
      f (mem_tri.mpr (.inr (.inr rfl)))⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

private theorem misere_positive_tri {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    losing true (tri a b c).val.toList ↔
      tri a b c = tri 1 1 1 ∨ sampleXor (tri a b c) = 0 := by
  have hsmall : Small (tri a b c).val.toList ↔ a = 1 ∧ b = 1 ∧ c = 1 := by
    rw [small_tri]
    omega
  rw [losing_misere_iff, misereSafe, hsmall, tri_eq_ones]
  change ((_ ∧ sampleXor (tri a b c) = 1) ∨ (¬ _ ∧ sampleXor (tri a b c) = 0)) ↔ _
  by_cases hone : a=1 ∧ b=1 ∧ c=1
  · obtain ⟨rfl,rfl,rfl⟩ := hone
    simp [sampleXor_tri]
  · simp [hone]

/-- Misère-safe unordered starting triples. -/
noncomputable def misereSamples (n : ℕ) : Finset (Sym ℕ 3) := by
  classical exact (samples n).filter (fun s => losing true s.val.toList)

theorem ones_in_samples (k : ℕ) : tri 1 1 1 ∈ samples (k+1) := by
  have hp : 1 < 2^(k+1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega
  have h : 1 ∈ points (k+1) := Finset.mem_Ioo.mpr ⟨by decide,hp⟩
  exact mem_samples_tri.mpr ⟨h,h,h⟩

/-- §6 adds the single opening (1,1,1), not any position with an empty heap. -/
theorem misereSamples_eq (k : ℕ) :
    misereSamples (k+1) = insert (tri 1 1 1) (safeSamples (k+1)) := by
  classical
  ext s
  obtain ⟨a,b,c,hm⟩ := Multiset.card_eq_three.mp s.property
  have e : s = tri a b c := Subtype.ext hm
  subst s
  simp only [misereSamples, Finset.mem_filter, Finset.mem_insert, safeSamples]
  by_cases h : tri a b c ∈ samples (k+1)
  · obtain ⟨ha,hb,hc⟩ := mem_samples_tri.mp h
    have H := misere_positive_tri (Finset.mem_Ioo.mp ha).1 (Finset.mem_Ioo.mp hb).1
      (Finset.mem_Ioo.mp hc).1
    simp only [h, true_and, H]
  · have hne : tri a b c ≠ tri 1 1 1 := fun he => h (he ▸ ones_in_samples k)
    simp [h, hne]

/-- Additional corollary of §§3 and 6; Bouton only states the probability in normal play. -/
theorem misere_count_eq_safe_succ (k : ℕ) :
    (misereSamples (k+1)).card = (safeSamples (k+1)).card + 1 := by
  rw [misereSamples_eq, Finset.card_insert_of_notMem]
  intro h
  have hx := (Finset.mem_filter.mp h).2
  simp [sampleXor_tri] at hx

/-- The two explicit last-large-heap moves from the bottom of page 39. -/
theorem source_misere_replies (n : ℕ) (hn : 1 < n) :
    StepAt 2 [1,1,n] [1,1,1] ∧ losing true [1,1,1] ∧
      StepAt 1 [1,n,0] [1,0,0] ∧ losing true [1,0,0] := by
  refine ⟨.there _ (.there _ (.here _ hn)), terminal_exception.1,
    .there _ (.here _ (by omega)), ?_⟩
  simp [losing_misere_iff, misereSafe, Small, nim]

end Papers.bouton_nim
