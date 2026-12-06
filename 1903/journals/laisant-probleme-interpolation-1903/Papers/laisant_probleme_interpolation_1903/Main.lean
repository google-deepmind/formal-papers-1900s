/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Note sur un problème d'interpolation (C.-A. Laisant, 1903)

This module formalizes C.-A. Laisant's 1903 note in *Bulletin de la S. M. F.* (tome 31, pp. 66–68),
which reduces the problem of interpolating a curve $y = f(x)$ from prescribed areas
$F(a_i) = \int_0^{a_i} f(t)\,dt$ and first moments $G(a_i) = \int_0^{a_i} t f(t)\,dt$
to the first-order Hermite interpolation problem (Problem (a)) for the auxiliary function
$S(x) = \int_0^x F(t)\,dt = x F(x) - G(x)$, recovering $f(x) = S''(x)$.

Formalized under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.laisant_probleme_interpolation_1903

open Polynomial

/-! ## Section 1: Laisant's Integral Functions and Fundamental Identities (p. 67) -/

/-- The cumulative area function $F(x) = \int_0^x f(t)\,dt$ (Laisant 1903, p. 67). -/
@[expose] noncomputable def areaFunc (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, f t

/-- The first moment of the area with respect to the $y$-axis,
$G(x) = \int_0^x t f(t)\,dt$ (Laisant 1903, p. 67). -/
@[expose] noncomputable def momentFunc (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, t * f t

/-- The auxiliary double integral $S(x) = \int_0^x F(t)\,dt$ (Laisant 1903, p. 67). -/
@[expose] noncomputable def doubleAreaFunc (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, areaFunc f t

/-- At $x = 0$, the area function vanishes: $F(0) = 0$ (Laisant 1903, p. 67). -/
lemma areaFunc_zero (f : ℝ → ℝ) : areaFunc f 0 = 0 := by
  simp [areaFunc]

/-- At $x = 0$, the moment function vanishes: $G(0) = 0$ (Laisant 1903, p. 67). -/
lemma momentFunc_zero (f : ℝ → ℝ) : momentFunc f 0 = 0 := by
  simp [momentFunc]

/-- At $x = 0$, the auxiliary function vanishes: $S(0) = 0$ (Laisant 1903, p. 67). -/
lemma doubleAreaFunc_zero (f : ℝ → ℝ) : doubleAreaFunc f 0 = 0 := by
  simp [doubleAreaFunc]

/-- For continuous $f$, $F'(x) = f(x)$ everywhere (Laisant 1903, p. 67). -/
lemma hasDerivAt_areaFunc {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (areaFunc f) (f x) x := by
  exact intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable 0 x)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter
    hf.continuousAt

/-- For continuous $f$, $G'(x) = x f(x)$ everywhere (Laisant 1903, p. 67). -/
lemma hasDerivAt_momentFunc {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (momentFunc f) (x * f x) x := hasDerivAt_areaFunc (continuous_id.mul hf) x

/-- For continuous $f$, $F$ is continuous everywhere (Laisant 1903, p. 67). -/
lemma continuous_areaFunc {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (areaFunc f) := by
  exact Differentiable.continuous fun x => (hasDerivAt_areaFunc hf x).differentiableAt

/-- For continuous $f$, $S'(x) = F(x)$ everywhere (Laisant 1903, p. 67). -/
lemma hasDerivAt_doubleAreaFunc {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (doubleAreaFunc f) (areaFunc f x) x := hasDerivAt_areaFunc (continuous_areaFunc hf) x

/-- Derivative form of $S'(x) = F(x)$ (Laisant 1903, p. 67). -/
lemma deriv_doubleAreaFunc {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    deriv (doubleAreaFunc f) x = areaFunc f x :=
  (hasDerivAt_doubleAreaFunc hf x).deriv

/-- Second derivative recovery: $S''(x) = f(x)$ (Laisant 1903, p. 68). -/
lemma deriv_deriv_doubleAreaFunc {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    deriv (deriv (doubleAreaFunc f)) x = f x := by
  rw [funext (deriv_doubleAreaFunc hf)]
  exact (hasDerivAt_areaFunc hf x).deriv

/-- The combination $x F(x) - G(x)$ has derivative $F(x)$ (Laisant 1903, p. 67). -/
lemma hasDerivAt_mul_areaFunc_sub_momentFunc {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (fun t => t * areaFunc f t - momentFunc f t) (areaFunc f x) x := by
  have h := ((hasDerivAt_id x).mul (hasDerivAt_areaFunc hf x)).sub (hasDerivAt_momentFunc hf x)
  have hfun : (id * areaFunc f - momentFunc f) = (fun t => t * areaFunc f t - momentFunc f t) := by
    ext t
    rfl
  have hval : 1 * areaFunc f x + id x * f x - x * f x = areaFunc f x := by
    simp only [id_eq, one_mul, add_sub_cancel_right]
  rw [hfun, hval] at h
  exact h

/-- Laisant's fundamental identity (p. 67): for every continuous $f : \mathbb{R} \to \mathbb{R}$
and every $x \in \mathbb{R}$, $S(x) = x F(x) - G(x)$. -/
theorem doubleAreaFunc_eq {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    doubleAreaFunc f x = x * areaFunc f x - momentFunc f x := by
  have hg : ∀ t,
      HasDerivAt (fun t => doubleAreaFunc f t - (t * areaFunc f t - momentFunc f t)) 0 t := by
    intro t
    have h := (hasDerivAt_doubleAreaFunc hf t).sub (hasDerivAt_mul_areaFunc_sub_momentFunc hf t)
    rwa [sub_self] at h
  have hconst := is_const_of_deriv_eq_zero
    (fun t => (hg t).differentiableAt) (fun t => (hg t).deriv) x 0
  simp only [doubleAreaFunc_zero, momentFunc_zero, zero_mul, sub_zero] at hconst
  linarith

/-! ## Section 2: Problem (a) and the Area-Moment Interpolation Problem (pp. 66–68) -/

/-- A continuous function $f$ solves Laisant's area-and-moment interpolation problem
for abscissas $a_1, \dots, a_n$, areas $F_1, \dots, F_n$, and moments $G_1, \dots, G_n$
(Laisant 1903, pp. 66–67). -/
@[expose] def IsAreaMomentSolution {n : ℕ} (a F G : Fin n → ℝ) (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ ∀ i : Fin n, areaFunc f (a i) = F i ∧ momentFunc f (a i) = G i

/-- A $C^2$ function $S$ solves Problem (a) (first-order Hermite interpolation) for
abscissas $a_1, \dots, a_n$, prescribed values $y_1, \dots, y_n$, and prescribed
derivatives $d_1, \dots, d_n$ (Laisant 1903, p. 66). -/
@[expose] def IsProblemASolution {n : ℕ} (a y d : Fin n → ℝ) (S : ℝ → ℝ) : Prop :=
  (∀ x, DifferentiableAt ℝ S x) ∧
  (∀ x, DifferentiableAt ℝ (deriv S) x) ∧
  Continuous (deriv (deriv S)) ∧
  ∀ i : Fin n, S (a i) = y i ∧ deriv S (a i) = d i

/-- A $C^2$ solution $S$ to Problem (a) normalized to vanish to second order at the origin,
$S(0) = 0$ and $S'(0) = 0$, matching Laisant's observation on p. 67 that all auxiliary
functions vanish at $x = 0$. -/
@[expose] def IsOriginNormalizedProblemASolution {n : ℕ} (a y d : Fin n → ℝ) (S : ℝ → ℝ) : Prop :=
  IsProblemASolution a y d S ∧ S 0 = 0 ∧ deriv S 0 = 0

/-- Laisant's value transformation $S_i = a_i F_i - G_i$ (Laisant 1903, p. 67). -/
@[expose] def laisantValues {n : ℕ} (a F G : Fin n → ℝ) : Fin n → ℝ :=
  fun i => a i * F i - G i

/-! ## Section 3: Laisant's Reduction and Bijective Equivalence (pp. 67–68) -/

/-- Forward reduction (Laisant 1903, pp. 67–68): if $f$ solves the area-and-moment
interpolation problem for $(a, F, G)$, then $S = \int_0^\cdot F$ solves the origin-normalized
Problem (a) for $(a, a_i F_i - G_i, F_i)$, and $S'' = f$. -/
theorem laisant_reduction_forward {n : ℕ} {a F G : Fin n → ℝ} {f : ℝ → ℝ}
    (hf : IsAreaMomentSolution a F G f) :
    IsOriginNormalizedProblemASolution a (laisantValues a F G) F (doubleAreaFunc f) ∧
    ∀ x, deriv (deriv (doubleAreaFunc f)) x = f x := by
  rcases hf with ⟨hcont, hinterp⟩
  have hderiv : deriv (doubleAreaFunc f) = areaFunc f :=
    funext (deriv_doubleAreaFunc hcont)
  have hderiv2 : deriv (deriv (doubleAreaFunc f)) = f :=
    funext (deriv_deriv_doubleAreaFunc hcont)
  refine ⟨⟨⟨fun x => (hasDerivAt_doubleAreaFunc hcont x).differentiableAt,
    fun x => by rw [hderiv]; exact (hasDerivAt_areaFunc hcont x).differentiableAt,
    by rw [hderiv2]; exact hcont, fun i => ⟨?_, ?_⟩⟩,
    doubleAreaFunc_zero f, ?_⟩, deriv_deriv_doubleAreaFunc hcont⟩
  · rw [doubleAreaFunc_eq hcont (a i), (hinterp i).1, (hinterp i).2]
    rfl
  · rw [deriv_doubleAreaFunc hcont (a i), (hinterp i).1]
  · rw [deriv_doubleAreaFunc hcont 0, areaFunc_zero]

/-- Integral of the second derivative: for a $C^2$ function $S$,
$\int_0^x S''(t)\,dt = S'(x) - S'(0)$. -/
lemma areaFunc_deriv_deriv_eq {S : ℝ → ℝ}
    (hS' : ∀ x, DifferentiableAt ℝ (deriv S) x)
    (hS'' : Continuous (deriv (deriv S))) (x : ℝ) :
    areaFunc (deriv (deriv S)) x = deriv S x - deriv S 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => (hS' t).hasDerivAt)
    (hS''.intervalIntegrable 0 x)

/-- First moment of the second derivative: for a $C^2$ function $S$,
$\int_0^x t S''(t)\,dt = x S'(x) - S(x) + S(0)$. -/
lemma momentFunc_deriv_deriv_eq {S : ℝ → ℝ}
    (hS : ∀ x, DifferentiableAt ℝ S x)
    (hS' : ∀ x, DifferentiableAt ℝ (deriv S) x)
    (hS'' : Continuous (deriv (deriv S))) (x : ℝ) :
    momentFunc (deriv (deriv S)) x = x * deriv S x - S x + S 0 := by
  unfold momentFunc
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun t => t * deriv S t - S t) (t * deriv (deriv S) t) t := by
    intro t _
    have h1 := ((hasDerivAt_id t).mul (hS' t).hasDerivAt).sub (hS t).hasDerivAt
    convert h1 using 1
    · rfl
    · simp only [id_eq]
      ring
  have hint : IntervalIntegrable (fun t => t * deriv (deriv S) t) MeasureTheory.volume 0 x :=
    (continuous_id.mul hS'').intervalIntegrable 0 x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Double integral of the second derivative: for a $C^2$ function $S$ with
$S(0) = 0$ and $S'(0) = 0$, $\int_0^x (\int_0^t S''(u)\,du)\,dt = S(x)$. -/
lemma doubleAreaFunc_deriv_deriv_eq {S : ℝ → ℝ}
    (hS : ∀ x, DifferentiableAt ℝ S x)
    (hS' : ∀ x, DifferentiableAt ℝ (deriv S) x)
    (hS'' : Continuous (deriv (deriv S)))
    (hS0 : S 0 = 0) (hS'0 : deriv S 0 = 0) (x : ℝ) :
    doubleAreaFunc (deriv (deriv S)) x = S x := by
  rw [doubleAreaFunc_eq hS'' x, areaFunc_deriv_deriv_eq hS' hS'' x,
    momentFunc_deriv_deriv_eq hS hS' hS'' x, hS0, hS'0]
  ring

/-- Backward reduction / reconstruction (Laisant 1903, p. 68): if $S$ solves the
origin-normalized Problem (a) for $(a, a_i F_i - G_i, F_i)$, then $f = S''$ solves
the area-and-moment interpolation problem for $(a, F, G)$, and $\int_0^\cdot F = S$. -/
theorem laisant_reduction_backward {n : ℕ} {a F G : Fin n → ℝ} {S : ℝ → ℝ}
    (hS : IsOriginNormalizedProblemASolution a (laisantValues a F G) F S) :
    IsAreaMomentSolution a F G (deriv (deriv S)) ∧
    ∀ x, doubleAreaFunc (deriv (deriv S)) x = S x := by
  rcases hS with ⟨⟨hSdiff, hS'diff, hS''cont, hSinterp⟩, hS0, hS'0⟩
  refine ⟨⟨hS''cont, fun i => ?_⟩,
    fun x => doubleAreaFunc_deriv_deriv_eq hSdiff hS'diff hS''cont hS0 hS'0 x⟩
  rcases hSinterp i with ⟨hSi, hS'i⟩
  dsimp only [laisantValues] at hSi
  constructor
  · rw [areaFunc_deriv_deriv_eq hS'diff hS''cont, hS'i, hS'0, sub_zero]
  · rw [momentFunc_deriv_deriv_eq hSdiff hS'diff hS''cont, hS'i, hSi, hS0]
    ring

/-- Complete bijective correspondence between solutions of Laisant's area-and-moment
interpolation problem and origin-normalized $C^2$ solutions of Problem (a)
(Laisant 1903, pp. 67–68). -/
theorem laisant_bijection {n : ℕ} (a F G : Fin n → ℝ) :
    (∀ f, IsAreaMomentSolution a F G f →
      IsOriginNormalizedProblemASolution a (laisantValues a F G) F (doubleAreaFunc f) ∧
      deriv (deriv (doubleAreaFunc f)) = f) ∧
    (∀ S, IsOriginNormalizedProblemASolution a (laisantValues a F G) F S →
      IsAreaMomentSolution a F G (deriv (deriv S)) ∧
      doubleAreaFunc (deriv (deriv S)) = S) := by
  refine ⟨fun f hf => ?_, fun S hS => ?_⟩
  · obtain ⟨h1, h2⟩ := laisant_reduction_forward hf
    exact ⟨h1, funext h2⟩
  · obtain ⟨h1, h2⟩ := laisant_reduction_backward hS
    exact ⟨h1, funext h2⟩

/-! ## Section 4: Polynomial Hermite Interpolation and Explicit Existence (p. 68) -/

/-- Value basis polynomial for first-order Hermite interpolation at node $i \in s$:
$H_i(x) = (1 - 2 L_i'(v_i)(x - v_i)) L_i(x)^2$. -/
@[expose] noncomputable def hermiteBasisVal {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → ℝ) (i : ι) : ℝ[X] :=
  (1 - C (2 * (Lagrange.basis s v i).derivative.eval (v i)) * (X - C (v i))) *
    (Lagrange.basis s v i) ^ 2

/-- Derivative basis polynomial for first-order Hermite interpolation at node $i \in s$:
$K_i(x) = (x - v_i) L_i(x)^2$. -/
@[expose] noncomputable def hermiteBasisDeriv {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → ℝ) (i : ι) : ℝ[X] :=
  (X - C (v i)) * (Lagrange.basis s v i) ^ 2

/-- The first-order Hermite interpolation polynomial solving Problem (a) for nodes $v_i$,
values $y_i$, and derivatives $d_i$ ($i \in s$). -/
@[expose] noncomputable def hermitePoly {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v y d : ι → ℝ) : ℝ[X] :=
  ∑ i ∈ s, (C (y i) * hermiteBasisVal s v i + C (d i) * hermiteBasisDeriv s v i)

/-- $H_i(v_i) = 1$ for distinct nodes on $s$. -/
lemma eval_hermiteBasisVal_self {ι : Type*} [DecidableEq ι] {s : Finset ι} {v : ι → ℝ}
    (hvs : Set.InjOn v s) {i : ι} (hi : i ∈ s) :
    (hermiteBasisVal s v i).eval (v i) = 1 := by
  simp [hermiteBasisVal, Lagrange.eval_basis_self hvs hi]

/-- $H_i(v_j) = 0$ for $j \ne i$ in $s$. -/
lemma eval_hermiteBasisVal_ne {ι : Type*} [DecidableEq ι] {s : Finset ι} {v : ι → ℝ}
    {i j : ι} (hij : i ≠ j) (hj : j ∈ s) :
    (hermiteBasisVal s v i).eval (v j) = 0 := by
  simp [hermiteBasisVal, Lagrange.eval_basis_of_ne hij hj]

/-- $K_i(v_i) = 0$. -/
lemma eval_hermiteBasisDeriv_self {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → ℝ)
    (i : ι) : (hermiteBasisDeriv s v i).eval (v i) = 0 := by
  simp [hermiteBasisDeriv]

/-- $K_i(v_j) = 0$ for $j \ne i$ in $s$. -/
lemma eval_hermiteBasisDeriv_ne {ι : Type*} [DecidableEq ι] {s : Finset ι} {v : ι → ℝ}
    {i j : ι} (hij : i ≠ j) (hj : j ∈ s) :
    (hermiteBasisDeriv s v i).eval (v j) = 0 := by
  simp [hermiteBasisDeriv, Lagrange.eval_basis_of_ne hij hj]

/-- $H_i'(v_i) = 0$ for distinct nodes on $s$. -/
lemma eval_derivative_hermiteBasisVal_self {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {v : ι → ℝ} (hvs : Set.InjOn v s) {i : ι} (hi : i ∈ s) :
    (hermiteBasisVal s v i).derivative.eval (v i) = 0 := by
  simp [hermiteBasisVal, derivative_pow, Lagrange.eval_basis_self hvs hi]

/-- $H_i'(v_j) = 0$ for $j \ne i$ in $s$. -/
lemma eval_derivative_hermiteBasisVal_ne {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {v : ι → ℝ} {i j : ι} (hij : i ≠ j) (hj : j ∈ s) :
    (hermiteBasisVal s v i).derivative.eval (v j) = 0 := by
  simp [hermiteBasisVal, derivative_mul, derivative_pow, Lagrange.eval_basis_of_ne hij hj]

/-- $K_i'(v_i) = 1$ for distinct nodes on $s$. -/
lemma eval_derivative_hermiteBasisDeriv_self {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {v : ι → ℝ} (hvs : Set.InjOn v s) {i : ι} (hi : i ∈ s) :
    (hermiteBasisDeriv s v i).derivative.eval (v i) = 1 := by
  simp [hermiteBasisDeriv, Lagrange.eval_basis_self hvs hi]

/-- $K_i'(v_j) = 0$ for $j \ne i$ in $s$. -/
lemma eval_derivative_hermiteBasisDeriv_ne {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {v : ι → ℝ} {i j : ι} (hij : i ≠ j) (hj : j ∈ s) :
    (hermiteBasisDeriv s v i).derivative.eval (v j) = 0 := by
  simp [hermiteBasisDeriv, derivative_mul, derivative_pow, Lagrange.eval_basis_of_ne hij hj]

/-- Value interpolation property: $P(v_j) = y_j$ for all $j \in s$. -/
lemma eval_hermitePoly {ι : Type*} [DecidableEq ι] {s : Finset ι} {v y d : ι → ℝ}
    (hvs : Set.InjOn v s) {j : ι} (hj : j ∈ s) :
    (hermitePoly s v y d).eval (v j) = y j := by
  have hsum : ∀ (t : Finset ι) (g : ι → ℝ[X]),
      (∑ i ∈ t, g i).eval (v j) = ∑ i ∈ t, (g i).eval (v j) := by
    intro t g
    induction t using Finset.induction with
    | empty => simp
    | insert a t ha ih => simp [Finset.sum_insert ha, ih]
  unfold hermitePoly
  rw [hsum, Finset.sum_eq_single j]
  · simp [eval_hermiteBasisVal_self hvs hj, eval_hermiteBasisDeriv_self]
  · intro i _ hij
    simp [eval_hermiteBasisVal_ne hij hj, eval_hermiteBasisDeriv_ne hij hj]
  · intro h
    exact absurd hj h

/-- Derivative interpolation property: $P'(v_j) = d_j$ for all $j \in s$. -/
lemma eval_derivative_hermitePoly {ι : Type*} [DecidableEq ι] {s : Finset ι} {v y d : ι → ℝ}
    (hvs : Set.InjOn v s) {j : ι} (hj : j ∈ s) :
    (hermitePoly s v y d).derivative.eval (v j) = d j := by
  unfold hermitePoly
  rw [derivative_sum,
    show ∀ f : ι → ℝ[X], eval (v j) (∑ b ∈ s, f b) = ∑ b ∈ s, eval (v j) (f b) from
      fun f => map_sum (evalRingHom (v j)) f s,
    Finset.sum_eq_single j]
  · simp [eval_derivative_hermiteBasisVal_self hvs hj,
      eval_derivative_hermiteBasisDeriv_self hvs hj]
  · intro i _ hij
    simp [eval_derivative_hermiteBasisVal_ne hij hj,
      eval_derivative_hermiteBasisDeriv_ne hij hj]
  · intro h
    exact absurd hj h

/-- The analytic derivative of a real polynomial function equals the evaluation of its
algebraic derivative. -/
private lemma hasDerivAt_polynomial_eval (p : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun t => p.eval t) (p.derivative.eval x) x := by
  simpa [Polynomial.aeval_def] using Polynomial.hasDerivAt_aeval (q := p) x

/-- Existence of a polynomial solution to Problem (a) for distinct abscissas
(Laisant 1903, pp. 66, 68). -/
theorem exists_polynomial_problemA {n : ℕ} (a y d : Fin n → ℝ) (ha : Function.Injective a) :
    ∃ P : ℝ[X], IsProblemASolution a y d (fun x => P.eval x) := by
  refine ⟨hermitePoly Finset.univ a y d, ?_⟩
  set P := hermitePoly Finset.univ a y d
  have hderiv1 : deriv (fun x => P.eval x) = fun x => P.derivative.eval x := by
    funext x
    exact (hasDerivAt_polynomial_eval P x).deriv
  have hderiv2 : deriv (deriv (fun x => P.eval x)) = fun x => P.derivative.derivative.eval x := by
    rw [hderiv1]
    funext x
    exact (hasDerivAt_polynomial_eval P.derivative x).deriv
  refine ⟨fun x => (hasDerivAt_polynomial_eval P x).differentiableAt, ?_, ?_, ?_⟩
  · rw [hderiv1]
    exact fun x => (hasDerivAt_polynomial_eval P.derivative x).differentiableAt
  · rw [hderiv2]
    exact continuous_iff_continuousAt.mpr fun x =>
      (hasDerivAt_polynomial_eval P.derivative.derivative x).continuousAt
  · intro i
    rw [hderiv1]
    exact ⟨eval_hermitePoly (fun _ _ _ _ h => ha h) (Finset.mem_univ i),
      eval_derivative_hermitePoly (fun _ _ _ _ h => ha h) (Finset.mem_univ i)⟩

/-- Existence of a polynomial solution to Laisant's area-and-moment interpolation problem
for distinct nonzero abscissas $a_1, \dots, a_n$ (Laisant 1903, p. 68). -/
theorem exists_polynomial_areaMoment_solution {n : ℕ} (a F G : Fin n → ℝ)
    (ha : Function.Injective a) (ha0 : ∀ i, a i ≠ 0) :
    ∃ Q : ℝ[X], IsAreaMomentSolution a F G (fun x => Q.eval x) := by
  let v : Option (Fin n) → ℝ := fun
    | none => 0
    | some i => a i
  let y : Option (Fin n) → ℝ := fun
    | none => 0
    | some i => laisantValues a F G i
  let d : Option (Fin n) → ℝ := fun
    | none => 0
    | some i => F i
  have hv : Set.InjOn v (Finset.univ : Finset (Option (Fin n))) := by
    intro x _ z _ hxz
    cases x with
    | none =>
      cases z with
      | none => rfl
      | some j => exact absurd hxz.symm (ha0 j)
    | some i =>
      cases z with
      | none => exact absurd hxz (ha0 i)
      | some j => exact congrArg some (ha hxz)
  let P : ℝ[X] := hermitePoly Finset.univ v y d
  have hP' : deriv (fun x => P.eval x) = fun x => P.derivative.eval x := by
    funext x
    exact (hasDerivAt_polynomial_eval P x).deriv
  have hP'' : deriv (deriv (fun x => P.eval x)) = fun x => P.derivative.derivative.eval x := by
    rw [hP']
    funext x
    exact (hasDerivAt_polynomial_eval P.derivative x).deriv
  have hS : IsOriginNormalizedProblemASolution a (laisantValues a F G) F (fun x => P.eval x) := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · exact fun x => (hasDerivAt_polynomial_eval P x).differentiableAt
    · rw [hP']
      exact fun x => (hasDerivAt_polynomial_eval P.derivative x).differentiableAt
    · rw [hP'']
      exact P.derivative.derivative.continuous
    · intro i
      refine ⟨?_, ?_⟩
      · exact eval_hermitePoly hv (Finset.mem_univ (some i))
      · rw [hP']
        exact eval_derivative_hermitePoly hv (Finset.mem_univ (some i))
    · exact eval_hermitePoly hv (Finset.mem_univ none)
    · rw [hP']
      exact eval_derivative_hermitePoly hv (Finset.mem_univ none)
  refine ⟨P.derivative.derivative, ?_⟩
  have hsol := (laisant_reduction_backward hS).1
  rwa [hP''] at hsol

/-! ## Section 5: Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: for $f(x) = 2x$ at abscissas $a = (1, 2)$, the areas are
$F = (1, 4)$, the moments are $G = (2/3, 16/3)$, and Laisant's auxiliary function
$S(x) = x^3 / 3$ satisfies the origin-normalized Problem (a) with values
$S_i = a_i F_i - G_i = (1/3, 8/3)$ and derivatives $F = (1, 4)$. -/
theorem nonvacuity_linear_witness :
    IsAreaMomentSolution ![1, 2] ![1, 4] ![2 / 3, 16 / 3] (fun x => 2 * x) ∧
    IsOriginNormalizedProblemASolution ![1, 2]
      (laisantValues ![1, 2] ![1, 4] ![2 / 3, 16 / 3]) ![1, 4] (fun x => x ^ 3 / 3) := by
  have hS_deriv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => t ^ 3 / 3) (x ^ 2) x := by
    intro x
    convert (hasDerivAt_pow 3 x).div_const (3 : ℝ) using 1
    simp
  have hS' : deriv (fun t : ℝ => t ^ 3 / 3) = fun x => x ^ 2 := by
    funext x
    exact (hS_deriv x).deriv
  have hS'_deriv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    intro x
    convert hasDerivAt_pow 2 x using 1
    simp
  have hS'' : deriv (deriv (fun t : ℝ => t ^ 3 / 3)) = fun x => 2 * x := by
    rw [hS']
    funext x
    exact (hS'_deriv x).deriv
  have hS : IsOriginNormalizedProblemASolution ![1, 2]
      (laisantValues ![1, 2] ![1, 4] ![2 / 3, 16 / 3]) ![1, 4] (fun x => x ^ 3 / 3) := by
    refine ⟨⟨fun x => (hS_deriv x).differentiableAt, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [hS']
      exact fun x => (hS'_deriv x).differentiableAt
    · rw [hS'']
      exact continuous_const.mul continuous_id
    · intro i
      fin_cases i <;> simp [laisantValues] <;> norm_num
    · norm_num
    · simp
  have hf := (laisant_reduction_backward hS).1
  rw [hS''] at hf
  exact ⟨hf, hS⟩

end Papers.laisant_probleme_interpolation_1903
