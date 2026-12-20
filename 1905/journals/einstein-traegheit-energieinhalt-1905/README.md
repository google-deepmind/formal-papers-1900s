# Ist die Trägheit eines Körpers von seinem Energieinhalt abhängig?

> This formalization is of the published version of the paper (DOI `10.1002/andp.19053231314`) — see [`formalization.yaml`](formalization.yaml) for details. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of A. Einstein, *Ist die Trägheit eines Körpers von seinem
Energieinhalt abhängig?*, *Annalen der Physik* (4) 18 (1905), pp. 639–641
(DOI: `10.1002/andp.19053231314`; public domain). This note is the source of the equivalence
of mass and energy.

## Source & Attribution

- **Source:** A. Einstein, *Ist die Trägheit eines Körpers von seinem Energieinhalt abhängig?*, *Annalen der Physik* (4) 18 (1905), pp. 639–641 — <https://doi.org/10.1002/andp.19053231314>
- **License:** `LicenseRef-PublicDomain` (first published 1905; public domain in the United States, and the author died in 1955; Lean 4 formalization licensed under Apache-2.0)

## Main Results

All declarations are in `Papers/einstein_traegheit_energieinhalt_1905/Main.lean`, namespace
`Papers.einstein_traegheit_energieinhalt_1905`. Einstein's letters are kept: `V` is the
velocity of light, `v` the velocity of the system `(ξ, η, ζ)`, `φ` the angle of the ray with the
`x`-axis, `L` the energy given off, `E` and `H` the energies of the body relative to the two
systems and `K` its kinetic energy relative to `(ξ, η, ζ)`.

| Source (Einstein 1905) | Lean declaration |
| :--- | :--- |
| `l* = l (1 - (v/V) cos φ) / √(1 - (v/V)²)` (p. 639, quoted from § 8 of the earlier paper) | `transformedEnergy` |
| `H₀ = H₁ + [...] = H₁ + L / √(1 - (v/V)²)` (p. 640) | `transformedEnergy_add_opposite` |
| `(H₀ - E₀) - (H₁ - E₁) = L {1 / √(1 - (v/V)²) - 1}` (p. 640) | `energy_sub_energy` |
| `K₀ - K₁ = L {1 / √(1 - (v/V)²) - 1}` (p. 641) | `kineticEnergy_sub`, `kineticEnergyLoss` |
| "Die kinetische Energie des Körpers ... nimmt infolge der Lichtaussendung ab" (p. 641) | `kineticEnergyLoss_pos` |
| "... hängt ferner von der Geschwindigkeit ebenso ab wie die kinetische Energie des Elektrons" (p. 641) | `electronKineticEnergy`, `kineticEnergyLoss_eq_electronKineticEnergy` |
| "Unter Vernachlässigung von Größen vierter und höherer Ordnung": `K₀ - K₁ = (L / V²) (v² / 2)` (p. 641) | `le_kineticEnergyLoss_sub`, `kineticEnergyLoss_sub_le`, `tendsto_kineticEnergyLoss_div` |
| "... so verkleinert sich seine Masse um `L / V²`" (p. 641) | `mass_sub_of_kineticEnergy_sub` |
| "... um `L / 9 · 10²⁰`, wenn die Energie in Erg und die Masse in Grammen gemessen wird" (p. 641) | `div_sq_velocityOfLight_cgs` |

Non-vacuity: `exists_energies` (the hypotheses of `kineticEnergy_sub` can be met) and
`kineticEnergyLoss_three_fifths` (for `v / V = 3 / 5` the loss is `L / 4`).

## Formalization Notes

Formalized in Lean 4 (`v4.36.0`) over the real numbers under the standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero custom axioms.

- **The energy of light in the moving system (p. 639).** Einstein quotes the formula for `l*`
  from § 8 of *Zur Elektrodynamik bewegter Körper* and uses it without proof. It is likewise
  taken over as the definition `transformedEnergy` and is not derived from the
  Maxwell–Hertz equations.
- **The opposite direction (p. 640).** Einstein writes the second light wave with
  `1 + (v/V) cos φ`. Here it is the wave in the direction `φ + π`, and the sign comes out of
  `cos (φ + π) = -cos φ`.
- **The principle of energy and the constant `C` (pp. 640–641).** The two energy balances
  and the relations `H₀ - E₀ = K₀ + C`, `H₁ - E₁ = K₁ + C` are physical statements. They are
  hypotheses of `energy_sub_energy` and `kineticEnergy_sub`, which contain the algebra
  Einstein performs on them.
- **Velocities below that of light.** The source takes `|v| < V` for granted. The exact
  identities up to `K₀ - K₁` need no such hypothesis; the statements on sign and on order of
  magnitude assume `0 < V` and `|v| < V`.
- **"Größen vierter und höherer Ordnung" (p. 641).** The approximation is given in two forms.
  For `L ≥ 0` what is neglected lies between `(3/8) L (v/V)⁴` and `L (v/V)⁴ / √(1 - (v/V)²)`;
  the source states no constants. And `(K₀ - K₁) / (v² / 2)` tends to `L / V²` as `v → 0`.
- **The loss of mass (p. 641).** "Aus dieser Gleichung folgt unmittelbar" is read with the
  kinetic energy `m v² / 2` of a slowly moving body before and after the emission:
  `mass_sub_of_kineticEnergy_sub`. The exact counterpart is
  `kineticEnergyLoss_eq_electronKineticEnergy`.
- **Ergs and grams (p. 641).** The source does not state the value of `V`; the factor
  `9 · 10²⁰` is that of `V = 3 · 10¹⁰` centimetres per second.
- **Not formalized.** The generalization from radiation to any form of energy, and the
  closing remarks on radium salts and on radiation carrying inertia between bodies.
