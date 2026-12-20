/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

/-!
# Ist die Trägheit eines Körpers von seinem Energieinhalt abhängig? (Einstein 1905)

Formalization of A. Einstein, *Ist die Trägheit eines Körpers von seinem Energieinhalt
abhängig?*, Annalen der Physik (4) 18 (1905), pp. 639–641 (DOI: `10.1002/andp.19053231314`),
over the real numbers under the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). This note is the source of the equivalence of mass and energy: a body that gives
off the energy `L` as radiation loses the mass `L / V²`, where `V` is the velocity of light.

Einstein's letters are kept: `V` is the velocity of light, `v` the velocity of the system
`(ξ, η, ζ)` relative to `(x, y, z)`, `φ` the angle of the ray with the `x`-axis, `L` the energy
given off, `E` and `H` the energies of the body relative to the two systems and `K` its kinetic
energy relative to `(ξ, η, ζ)`.

## Main definitions

- `transformedEnergy`: the energy `l* = l (1 - (v/V) cos φ) / √(1 - (v/V)²)` of a system of plane
  light waves in the moving system (p. 639, quoted from § 8 of the earlier paper).
- `kineticEnergyLoss`: the amount `L {1 / √(1 - (v/V)²) - 1}` (p. 640–641).
- `electronKineticEnergy`: the kinetic energy `μ V² {1 / √(1 - (v/V)²) - 1}` of the electron
  (§ 10 of the earlier paper, referred to on p. 641).

## Main results

- `transformedEnergy_add_opposite`: the two light waves sent in opposite directions have total
  energy `L / √(1 - (v/V)²)` in the moving system (p. 640).
- `energy_sub_energy`: `(H₀ - E₀) - (H₁ - E₁) = L {1 / √(1 - (v/V)²) - 1}` (p. 640).
- `kineticEnergy_sub`: `K₀ - K₁ = L {1 / √(1 - (v/V)²) - 1}` (p. 641).
- `kineticEnergyLoss_pos`: the kinetic energy diminishes (p. 641).
- `kineticEnergyLoss_eq_electronKineticEnergy`: the difference depends on the velocity as the
  kinetic energy of the electron does, with the mass `L / V²` (p. 641).
- `le_kineticEnergyLoss_sub`, `kineticEnergyLoss_sub_le`, `tendsto_kineticEnergyLoss_div`:
  neglecting magnitudes of fourth and higher order, `K₀ - K₁ = (L / V²) (v² / 2)` (p. 641).
- `mass_sub_of_kineticEnergy_sub`: the mass diminishes by `L / V²` (p. 641).
- `div_sq_velocityOfLight_cgs`: `L / V² = L / (9 · 10²⁰)` in ergs and grams (p. 641).
-/

public section

namespace Papers.einstein_traegheit_energieinhalt_1905

open Filter Topology

/-! ### 1. The energy of light in the moving system (p. 639) -/

/-- The energy `l* = l (1 - (v/V) cos φ) / √(1 - (v/V)²)`, measured in the system `(ξ, η, ζ)`, of a
system of plane light waves that has the energy `l` in the system `(x, y, z)` and whose ray makes
the angle `φ` with the `x`-axis (Einstein 1905, p. 639). Einstein quotes this result from § 8 of
*Zur Elektrodynamik bewegter Körper*; it is taken over here as a definition and not derived. -/
@[expose] noncomputable def transformedEnergy (V v φ l : ℝ) : ℝ :=
  l * ((1 - v / V * Real.cos φ) / √(1 - (v / V) ^ 2))

/-- The bracket in Einstein's second equation (p. 640): light of energy `L / 2` sent in the
direction `φ` and an equal quantity sent in the opposite direction `φ + π` have together the
energy `L / √(1 - (v/V)²)` in the moving system. The angle drops out. -/
theorem transformedEnergy_add_opposite (V v φ L : ℝ) :
    transformedEnergy V v φ (L / 2) + transformedEnergy V v (φ + Real.pi) (L / 2) =
      L / √(1 - (v / V) ^ 2) := by
  simp only [transformedEnergy, Real.cos_add_pi]
  ring

/-! ### 2. The emission of light and the kinetic energy (pp. 640–641) -/

/-- "Durch Subtraktion erhält man aus diesen Gleichungen" (Einstein 1905, p. 640): if the
principle of energy holds for the emission in both systems, `E₀ = E₁ + [L/2 + L/2]` and
`H₀ = H₁ + [...]`, then `(H₀ - E₀) - (H₁ - E₁) = L {1 / √(1 - (v/V)²) - 1}`. -/
theorem energy_sub_energy {V v φ L E₀ E₁ H₀ H₁ : ℝ} (hE : E₀ = E₁ + (L / 2 + L / 2))
    (hH : H₀ = H₁ + (transformedEnergy V v φ (L / 2) +
      transformedEnergy V v (φ + Real.pi) (L / 2))) :
    (H₀ - E₀) - (H₁ - E₁) = L * (1 / √(1 - (v / V) ^ 2) - 1) := by
  rw [transformedEnergy_add_opposite] at hH
  linear_combination hH - hE

/-- The amount `L {1 / √(1 - (v/V)²) - 1}` by which the kinetic energy of the body with respect
to `(ξ, η, ζ)` diminishes when it gives off the energy `L` (Einstein 1905, pp. 640–641). -/
@[expose] noncomputable def kineticEnergyLoss (V v L : ℝ) : ℝ :=
  L * (1 / √(1 - (v / V) ^ 2) - 1)

/-- "`K₀ - K₁ = L {1 / √(1 - (v/V)²) - 1}`" (Einstein 1905, p. 641). The body has the energies
`E₀`, `H₀` before and `E₁`, `H₁` after the emission, relative to `(x, y, z)` and `(ξ, η, ζ)`; the
principle of energy holds in both systems; and `H - E` differs from the kinetic energy `K` only
by an additive constant `C` that does not change during the emission. -/
theorem kineticEnergy_sub {V v φ L E₀ E₁ H₀ H₁ K₀ K₁ C : ℝ} (hE : E₀ = E₁ + (L / 2 + L / 2))
    (hH : H₀ = H₁ + (transformedEnergy V v φ (L / 2) +
      transformedEnergy V v (φ + Real.pi) (L / 2)))
    (h₀ : H₀ - E₀ = K₀ + C) (h₁ : H₁ - E₁ = K₁ + C) :
    K₀ - K₁ = kineticEnergyLoss V v L := by
  have h := energy_sub_energy hE hH
  rw [kineticEnergyLoss]
  linear_combination h - h₀ + h₁

/-- For a velocity below that of light the root `√(1 - (v/V)²)` is positive and its square is
`1 - (v/V)²`. -/
private theorem sqrt_pos_and_sq {V v : ℝ} (hV : 0 < V) (hv : |v| < V) :
    0 < √(1 - (v / V) ^ 2) ∧ √(1 - (v / V) ^ 2) ≤ 1 ∧
      √(1 - (v / V) ^ 2) ^ 2 = 1 - (v / V) ^ 2 := by
  have hx : (v / V) ^ 2 < 1 := by
    rw [sq_lt_one_iff_abs_lt_one, abs_div, abs_of_pos hV, div_lt_one hV]
    exact hv
  have hpos : 0 < 1 - (v / V) ^ 2 := by linarith
  refine ⟨Real.sqrt_pos.mpr hpos, ?_, Real.sq_sqrt hpos.le⟩
  calc √(1 - (v / V) ^ 2) ≤ √1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (v / V)])
    _ = 1 := Real.sqrt_one

/-- The loss of kinetic energy in closed form: `(L / V²) v² / (s (1 + s))` with
`s = √(1 - (v/V)²)`. For small `v` the denominator is nearly `2`. -/
theorem kineticEnergyLoss_eq {V v : ℝ} (hV : 0 < V) (hv : |v| < V) (L : ℝ) :
    kineticEnergyLoss V v L =
      L / V ^ 2 * v ^ 2 / (√(1 - (v / V) ^ 2) * (1 + √(1 - (v / V) ^ 2))) := by
  obtain ⟨hs, -, hsq⟩ := sqrt_pos_and_sq hV hv
  rw [kineticEnergyLoss]
  generalize √(1 - (v / V) ^ 2) = s at hs hsq
  have h : 1 / s - 1 = (v / V) ^ 2 / (s * (1 + s)) := by
    rw [div_sub_one hs.ne', div_eq_div_iff hs.ne' (by positivity)]
    linear_combination (-s) * hsq
  rw [h]
  ring

/-- "Die kinetische Energie des Körpers in bezug auf `(ξ, η, ζ)` nimmt infolge der
Lichtaussendung ab" (Einstein 1905, p. 641): if the body gives off a positive energy and the
system `(ξ, η, ζ)` really moves, the loss is positive. The amount does not involve the body. -/
theorem kineticEnergyLoss_pos {V v L : ℝ} (hV : 0 < V) (hv : |v| < V) (hv0 : v ≠ 0)
    (hL : 0 < L) : 0 < kineticEnergyLoss V v L := by
  obtain ⟨hs, -, -⟩ := sqrt_pos_and_sq hV hv
  rw [kineticEnergyLoss_eq hV hv]
  have hv2 : 0 < v ^ 2 := by positivity
  exact div_pos (mul_pos (div_pos hL (pow_pos hV 2)) hv2) (mul_pos hs (by linarith))

/-- The kinetic energy `μ V² {1 / √(1 - (v/V)²) - 1}` of an electron of mass `μ` moving with the
velocity `v` (§ 10 of *Zur Elektrodynamik bewegter Körper*, referred to by Einstein 1905,
p. 641). -/
@[expose] noncomputable def electronKineticEnergy (μ V v : ℝ) : ℝ :=
  μ * V ^ 2 * (1 / √(1 - (v / V) ^ 2) - 1)

/-- "Die Differenz `K₀ - K₁` hängt ferner von der Geschwindigkeit ebenso ab wie die kinetische
Energie des Elektrons" (Einstein 1905, p. 641): it is exactly the kinetic energy of an electron
of mass `L / V²`. -/
theorem kineticEnergyLoss_eq_electronKineticEnergy {V : ℝ} (hV : V ≠ 0) (v L : ℝ) :
    kineticEnergyLoss V v L = electronKineticEnergy (L / V ^ 2) V v := by
  rw [kineticEnergyLoss, electronKineticEnergy, div_mul_cancel₀ _ (pow_ne_zero 2 hV)]

/-! ### 3. Neglecting magnitudes of fourth and higher order (p. 641) -/

/-- The remainder of `1 / s - 1` after its second-order part, for `s = √(1 - x)` in `(0, 1]`. -/
private theorem remainder_bounds {L s : ℝ} (hL : 0 ≤ L) (hs : 0 < s) (hs1 : s ≤ 1) :
    3 / 8 * L * (1 - s ^ 2) ^ 2 ≤ L * (1 / s - 1) - L * ((1 - s ^ 2) / 2) ∧
      L * (1 / s - 1) - L * ((1 - s ^ 2) / 2) ≤ L * (1 - s ^ 2) ^ 2 / s := by
  have h : L * (1 / s - 1) - L * ((1 - s ^ 2) / 2) = L * ((1 - s) ^ 2 * (2 + s)) / (2 * s) := by
    field_simp
    ring
  have h1 : 0 ≤ L * ((1 - s) ^ 3 * (3 * s ^ 2 + 9 * s + 8)) :=
    mul_nonneg hL (mul_nonneg (pow_nonneg (sub_nonneg.mpr hs1) 3) (by positivity))
  have h2 : 0 ≤ L * (s * ((1 - s) ^ 2 * (2 * s ^ 2 + 3 * s))) :=
    mul_nonneg hL (mul_nonneg hs.le (mul_nonneg (sq_nonneg _) (by positivity)))
  rw [h]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [h1]
  · rw [div_le_div_iff₀ (by positivity) hs]
    nlinarith [h2]

/-- "Unter Vernachlässigung von Größen vierter und höherer Ordnung können wir setzen
`K₀ - K₁ = (L / V²) (v² / 2)`" (Einstein 1905, p. 641), lower bound: what is neglected is at
least `(3/8) L (v/V)⁴`, so it really is of the fourth order and no smaller. -/
theorem le_kineticEnergyLoss_sub {V v L : ℝ} (hV : 0 < V) (hv : |v| < V) (hL : 0 ≤ L) :
    3 / 8 * L * (v / V) ^ 4 ≤ kineticEnergyLoss V v L - L / V ^ 2 * (v ^ 2 / 2) := by
  obtain ⟨hs, hs1, hsq⟩ := sqrt_pos_and_sq hV hv
  rw [kineticEnergyLoss]
  generalize √(1 - (v / V) ^ 2) = s at hs hs1 hsq
  have hx : (v / V) ^ 2 = 1 - s ^ 2 := by linear_combination hsq
  have e1 : L / V ^ 2 * (v ^ 2 / 2) = L * ((1 - s ^ 2) / 2) := by rw [← hx]; ring
  have e2 : (v / V) ^ 4 = (1 - s ^ 2) ^ 2 := by rw [← hx]; ring
  rw [e1, e2]
  exact (remainder_bounds hL hs hs1).1

/-- "Unter Vernachlässigung von Größen vierter und höherer Ordnung können wir setzen
`K₀ - K₁ = (L / V²) (v² / 2)`" (Einstein 1905, p. 641), upper bound: what is neglected is at
most `L (v/V)⁴ / √(1 - (v/V)²)`. -/
theorem kineticEnergyLoss_sub_le {V v L : ℝ} (hV : 0 < V) (hv : |v| < V) (hL : 0 ≤ L) :
    kineticEnergyLoss V v L - L / V ^ 2 * (v ^ 2 / 2) ≤
      L * (v / V) ^ 4 / √(1 - (v / V) ^ 2) := by
  obtain ⟨hs, hs1, hsq⟩ := sqrt_pos_and_sq hV hv
  rw [kineticEnergyLoss]
  generalize √(1 - (v / V) ^ 2) = s at hs hs1 hsq
  have hx : (v / V) ^ 2 = 1 - s ^ 2 := by linear_combination hsq
  have e1 : L / V ^ 2 * (v ^ 2 / 2) = L * ((1 - s ^ 2) / 2) := by rw [← hx]; ring
  have e2 : (v / V) ^ 4 = (1 - s ^ 2) ^ 2 := by rw [← hx]; ring
  rw [e1, e2]
  exact (remainder_bounds hL hs hs1).2

/-- The same statement as a limit: as `v → 0` the loss of kinetic energy divided by `v² / 2`
tends to `L / V²`. Since the kinetic energy of a slowly moving body of mass `m` is `m v² / 2`,
this is the sense in which the mass diminishes by `L / V²`. -/
theorem tendsto_kineticEnergyLoss_div {V : ℝ} (hV : 0 < V) (L : ℝ) :
    Tendsto (fun v ↦ kineticEnergyLoss V v L / (v ^ 2 / 2)) (𝓝[≠] 0) (𝓝 (L / V ^ 2)) := by
  set g : ℝ → ℝ := fun v ↦
    L / V ^ 2 * (2 / (√(1 - (v / V) ^ 2) * (1 + √(1 - (v / V) ^ 2)))) with hg
  have hc : Continuous fun v : ℝ ↦ √(1 - (v / V) ^ 2) := by fun_prop
  have hcont : ContinuousAt g 0 := by
    refine continuousAt_const.mul (continuousAt_const.div
      (hc.continuousAt.mul (continuousAt_const.add hc.continuousAt)) ?_)
    norm_num
  have h0 : g 0 = L / V ^ 2 := by
    simp only [hg]
    norm_num
  have ht : Tendsto g (𝓝[≠] 0) (𝓝 (L / V ^ 2)) := by
    have := hcont.tendsto
    rw [h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlt : ∀ᶠ v in 𝓝[≠] (0 : ℝ), |v| < V :=
    nhdsWithin_le_nhds ((isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hV))
  refine ht.congr' ?_
  filter_upwards [hlt, self_mem_nhdsWithin] with v hv hv0
  have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv0
  rw [kineticEnergyLoss_eq hV hv]
  simp only [hg]
  generalize √(1 - (v / V) ^ 2) * (1 + √(1 - (v / V) ^ 2)) = d
  calc L / V ^ 2 * (2 / d) = L / V ^ 2 * (2 / d) * (v ^ 2 / v ^ 2) := by
        rw [div_self hv2, mul_one]
    _ = L / V ^ 2 * v ^ 2 / d / (v ^ 2 / 2) := by ring

/-! ### 4. The mass of a body is a measure of its energy content (p. 641) -/

/-- "Gibt ein Körper die Energie `L` in Form von Strahlung ab, so verkleinert sich seine Masse um
`L / V²`" (Einstein 1905, p. 641). To the order considered the kinetic energies are `m₀ v² / 2`
and `m₁ v² / 2`, and `K₀ - K₁ = (L / V²) (v² / 2)`; the masses before and after therefore differ
by `L / V²`. -/
theorem mass_sub_of_kineticEnergy_sub {V v L m₀ m₁ K₀ K₁ : ℝ} (hv : v ≠ 0)
    (h₀ : K₀ = m₀ * (v ^ 2 / 2)) (h₁ : K₁ = m₁ * (v ^ 2 / 2))
    (h : K₀ - K₁ = L / V ^ 2 * (v ^ 2 / 2)) : m₀ - m₁ = L / V ^ 2 := by
  have hv2 : v ^ 2 / 2 ≠ 0 := by positivity
  apply mul_right_cancel₀ hv2
  linear_combination h - h₀ + h₁

/-- "... so ändert sich die Masse in demselben Sinne um `L / 9 · 10²⁰`, wenn die Energie in Erg
und die Masse in Grammen gemessen wird" (Einstein 1905, p. 641): with the velocity of light
`V = 3 · 10¹⁰` centimetres per second, `L / V² = L / (9 · 10²⁰)`. -/
theorem div_sq_velocityOfLight_cgs (L : ℝ) : L / (3 * 10 ^ 10) ^ 2 = L / (9 * 10 ^ 20) := by
  norm_num

/-! ### 5. Non-vacuity -/

/-- An instance: for a system moving at three fifths of the velocity of light the body loses a
quarter of the energy given off, `K₀ - K₁ = L / 4`. -/
theorem kineticEnergyLoss_three_fifths (L : ℝ) : kineticEnergyLoss 5 3 L = L / 4 := by
  have h : √(1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    rw [show (1 - (3 / 5 : ℝ) ^ 2) = (4 / 5) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [kineticEnergyLoss, h]
  ring

/-- The hypotheses of `kineticEnergy_sub` can be met: for any velocities, angle and energy given
off there are energies of the body satisfying the principle of energy in both systems. -/
theorem exists_energies (V v φ L : ℝ) :
    ∃ E₀ E₁ H₀ H₁ K₀ K₁ C : ℝ, E₀ = E₁ + (L / 2 + L / 2) ∧
      H₀ = H₁ + (transformedEnergy V v φ (L / 2) +
        transformedEnergy V v (φ + Real.pi) (L / 2)) ∧
      H₀ - E₀ = K₀ + C ∧ H₁ - E₁ = K₁ + C :=
  ⟨L, 0, transformedEnergy V v φ (L / 2) + transformedEnergy V v (φ + Real.pi) (L / 2), 0,
    transformedEnergy V v φ (L / 2) + transformedEnergy V v (φ + Real.pi) (L / 2) - L, 0, 0,
    by ring, by ring, by ring, by ring⟩

end Papers.einstein_traegheit_energieinhalt_1905
