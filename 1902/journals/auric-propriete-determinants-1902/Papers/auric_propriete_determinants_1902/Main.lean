/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic

/-!
# Sur une propriété très générale des déterminants (Auric 1902)

Formalization of A. Auric, *Sur une propriété très générale des déterminants*,
Bulletin de la Société Mathématique de France, tome 30 (1902), pp. 177–179
(DOI: `10.24033/bsmf.670`), over an arbitrary field `K` under the standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `leadingDet`, `replacedColDet`, `rhsDet`: leading principal minors `D_{q+1}^{q+1}` and
  replaced-column determinants `D_{q+1}^{r+1}`, `D_{q+1}^0` (p. 178).
- `minorDel1`, `minorDel2`: single-row/column and double-row/column cofactor minors (pp. 178–179).
- `theta`, `thetaRhs`, `AllLeadingDetsNeZero`: Auric's ratios `θ_q^i = D_q^i / D_q^q` and
  standing non-degeneracy hypothesis `D_q^q ≠ 0` (p. 178).
- `compositions`, `chainProd`, `compAlternatingSum`, `auricT`: alternating sums over integer
  compositions defining `T_p^{p+k}` (p. 178).

## Main results

- `solution_eq_sum_auricT`: general solution `x_p = ∑ θ_{p+k}^0 T_p^{p+k}` (pp. 178–179).
- `thetaRhs_eq_sum`: reciprocal linear relation `θ_p^0 = ∑ x_{p+k} θ_p^{p+k}` (p. 179).
- `theta_eq_compAlternatingSum_auricT`, `auricT_theta_orthogonality`: reciprocity and
  orthogonality between `θ` and `T` (p. 179).
- `auricT_eq_minor_ratio`: minor-ratio formula for `T_p^{p+k}` with the sharp `(-1)^k` sign
  (p. 178).
- `auric_general_determinant_identity`: Auric's general determinant identity with the sharp
  `(-1)^{k+ν}` sign (p. 179).
- `auric_case_k_eq_two_ratio`, `auric_case_k_eq_two_minors`, `auric_case_k_eq_two_det`:
  the `k = 2` Sylvester / Desnanot–Jacobi identity in ratio, minor, and `2 × 2` determinant
  forms (p. 179).
-/

public section

namespace Papers.auric_propriete_determinants_1902

open Matrix Finset BigOperators

section Definitions

variable {K : Type*} [Field K] {n : ℕ}

/-- The leading `(q + 1) × (q + 1)` principal submatrix of `A`, corresponding to the first
`q + 1` equations and first `q + 1` unknowns (Auric 1902, p. 178). -/
@[expose] def leadingSubmatrix
    (A : Matrix (Fin n) (Fin n) K) (q : Fin n) :
    Matrix (Fin (q.1 + 1)) (Fin (q.1 + 1)) K :=
  A.submatrix (Fin.castLE (Nat.succ_le_of_lt q.2)) (Fin.castLE (Nat.succ_le_of_lt q.2))

/-- The leading `(q + 1) × (q + 1)` principal minor `D_{q+1}^{q+1}` of `A`
(Auric 1902, p. 178). -/
@[expose] def leadingDet (A : Matrix (Fin n) (Fin n) K) (q : Fin n) :
    K :=
  (leadingSubmatrix A q).det

/-- The `(q + 1) × (q + 1)` matrix obtained from `leadingSubmatrix A q` by replacing its last
column with the first `q + 1` entries of column `r` of `A` (Auric 1902, p. 178). -/
@[expose] def replacedColSubmatrix
    (A : Matrix (Fin n) (Fin n) K) (q r : Fin n) :
    Matrix (Fin (q.1 + 1)) (Fin (q.1 + 1)) K :=
  (leadingSubmatrix A q).updateCol (Fin.last q.1)
    (fun i => A (Fin.castLE (Nat.succ_le_of_lt q.2) i) r)

/-- The determinant `D_{q+1}^{r+1}` obtained by replacing the last column of `D_{q+1}^{q+1}`
with column `r` of `A` restricted to the first `q + 1` rows (Auric 1902, p. 178). -/
@[expose] def replacedColDet
    (A : Matrix (Fin n) (Fin n) K) (q r : Fin n) : K :=
  (replacedColSubmatrix A q r).det

/-- The `(q + 1) × (q + 1)` matrix obtained from `leadingSubmatrix A q` by replacing its last
column with the first `q + 1` entries of the right-hand side vector `b` (Auric 1902, p. 178). -/
@[expose] def rhsSubmatrix
    (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) (q : Fin n) :
    Matrix (Fin (q.1 + 1)) (Fin (q.1 + 1)) K :=
  (leadingSubmatrix A q).updateCol (Fin.last q.1)
    (fun i => b (Fin.castLE (Nat.succ_le_of_lt q.2) i))

/-- The determinant `D_{q+1}^0` obtained by replacing the last column of `D_{q+1}^{q+1}` with
the right-hand side vector `b` restricted to the first `q + 1` rows (Auric 1902, p. 178). -/
@[expose] def rhsDet
    (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) (q : Fin n) : K :=
  (rhsSubmatrix A b q).det

/-- The minor obtained by deleting row `r` and column `c` from a `(d + 1) × (d + 1)` matrix `M`,
corresponding to Auric's `D_q^q(a_λ^μ)` (Auric 1902, p. 178). -/
@[expose] def minorDel1 {d : ℕ}
    (M : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (r c : Fin (d + 1)) : K :=
  (M.submatrix r.succAbove c.succAbove).det

/-- The minor obtained by deleting two rows (`r₂` then `r₁`) and two columns (`c₂` then `c₁`)
from a `(d + 2) × (d + 2)` matrix `M`, corresponding to Auric's `D_{p+2}^{p+2}(a_{r₁}^{c₁}
a_{r₂}^{c₂})` (Auric 1902, p. 179). -/
@[expose] def minorDel2 {d : ℕ}
    (M : Matrix (Fin (d + 2)) (Fin (d + 2)) K)
    (r₁ : Fin (d + 1)) (r₂ : Fin (d + 2)) (c₁ : Fin (d + 1)) (c₂ : Fin (d + 2)) : K :=
  ((M.submatrix r₂.succAbove c₂.succAbove).submatrix r₁.succAbove c₁.succAbove).det

/-- Auric's ratio `θ_{q+1}^{r+1} = D_{q+1}^{r+1} / D_{q+1}^{q+1}` (Auric 1902, p. 178). -/
@[expose] def theta (A : Matrix (Fin n) (Fin n) K) (q r : Fin n) : K :=
  replacedColDet A q r / leadingDet A q

/-- The matrix `Θ` with `(q, r)` entry `θ_{q+1}^{r+1}` (Auric 1902, p. 178). -/
@[expose] def thetaMatrix (A : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun q r => theta A q r

/-- Auric's right-hand side ratio `θ_{q+1}^0 = D_{q+1}^0 / D_{q+1}^{q+1}`
(Auric 1902, p. 178). -/
@[expose] def thetaRhs
    (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) (q : Fin n) : K :=
  rhsDet A b q / leadingDet A q

/-- Auric's standing non-degeneracy hypothesis `D_1^1 ≠ 0, D_2^2 ≠ 0, ..., D_n^n ≠ 0`
(Auric 1902, p. 178). -/
@[expose] def AllLeadingDetsNeZero
    (A : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ q : Fin n, leadingDet A q ≠ 0

/-- A square matrix `M` is upper unitriangular if its diagonal entries are `1` and all
strictly subdiagonal entries are `0`. -/
@[expose] def IsUpperUnitriangular
    (M : Matrix (Fin n) (Fin n) K) : Prop :=
  (∀ i : Fin n, M i i = 1) ∧ (∀ i j : Fin n, j < i → M i j = 0)

end Definitions

section Compositions

/-- The list of all compositions of `k : ℕ` into strictly positive integer parts
`λ₁ + λ₂ + ... + λ_ν = k` (`λ_i > 0`), with `compositions 0 = [[]]` (Auric 1902, p. 178). -/
@[expose] def compositions : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 =>
    (List.range (k + 1)).flatMap fun j =>
      (compositions (k - j)).map ((j + 1) :: ·)

/-- Membership characterization of `compositions k`: a list `l` belongs to `compositions k`
iff every part is positive and the parts sum to `k` (Auric 1902, p. 178). -/
theorem mem_compositions_iff (k : ℕ) (l : List ℕ) :
    l ∈ compositions k ↔ (∀ x ∈ l, 0 < x) ∧ l.sum = k := by
  induction k using Nat.strong_induction_on generalizing l with
  | _ k ih =>
    cases k with
    | zero =>
      simp only [compositions, List.mem_singleton]
      constructor
      · rintro rfl
        simp
      · rintro ⟨hpos, hsum⟩
        cases l with
        | nil => rfl
        | cons a t =>
          have ha := hpos a (by simp)
          simp only [List.sum_cons] at hsum
          omega
    | succ k =>
      simp only [compositions, List.mem_flatMap, List.mem_range, List.mem_map]
      constructor
      · rintro ⟨j, hj, l', hl', rfl⟩
        have hlt : k - j < k + 1 := by omega
        obtain ⟨hpos', hsum'⟩ := (ih (k - j) hlt l').mp hl'
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · omega
          · exact hpos' x hx
        · simp only [List.sum_cons]
          omega
      · rintro ⟨hpos, hsum⟩
        cases l with
        | nil =>
          simp at hsum
        | cons a t =>
          have ha : 0 < a := hpos a (by simp)
          simp only [List.sum_cons] at hsum
          refine ⟨a - 1, by omega, t, ?_, ?_⟩
          · have hlt : k - (a - 1) < k + 1 := by omega
            refine (ih (k - (a - 1)) hlt t).mpr ⟨?_, by omega⟩
            intro x hx
            exact hpos x (by simp [hx])
          · congr 1
            omega

/-- The list `compositions k` contains no duplicate compositions (Auric 1902, p. 178). -/
theorem compositions_nodup (k : ℕ) : (compositions k).Nodup := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp [compositions]
    | succ m =>
      rw [compositions, List.nodup_flatMap]
      refine ⟨fun j _ => ?_, ?_⟩
      · exact (ih (m - j) (by omega)).map (fun _ _ h => (List.cons.inj h).2)
      · refine List.Pairwise.imp (fun {j₁ j₂} hne l hl₁ hl₂ => ?_) List.nodup_range
        simp only [List.mem_map] at hl₁ hl₂
        rcases hl₁ with ⟨t₁, _, rfl⟩
        rcases hl₂ with ⟨t₂, _, h⟩
        have := (List.cons.inj h).1
        omega

variable {K : Type*} [Field K]

/-- Given a binary function `f : ℕ → ℕ → K`, starting index `p`, and composition
`[λ₁, ..., λ_ν]`, computes the chain product
`f p (p + λ₁) * f (p + λ₁) (p + λ₁ + λ₂) * ... * f (p + k - λ_ν) (p + k)`
(Auric 1902, p. 178). -/
@[expose] def chainProd (f : ℕ → ℕ → K) (p : ℕ) : List ℕ → K
  | [] => 1
  | d :: ds => f p (p + d) * chainProd f (p + d) ds

/-- Auric's alternating sum over compositions of `k`:
`∑_{λ₁ + ... + λ_ν = k} (-1)^ν * f p (p + λ₁) * ... * f (p + k - λ_ν) (p + k)`
(Auric 1902, p. 178). -/
@[expose] def compAlternatingSum (f : ℕ → ℕ → K) (p k : ℕ) : K :=
  ((compositions k).map fun l => (-1 : K) ^ l.length * chainProd f p l).sum

/-- Base case `k = 0` of `compAlternatingSum`. -/
lemma compAlternatingSum_zero (f : ℕ → ℕ → K) (p : ℕ) :
    compAlternatingSum f p 0 = 1 := by
  simp [compAlternatingSum, compositions, chainProd]

/-- Explicit expansion of `compAlternatingSum` for `k = 1`. -/
lemma compAlternatingSum_one (f : ℕ → ℕ → K) (p : ℕ) :
    compAlternatingSum f p 1 = -f p (p + 1) := by
  simp [compAlternatingSum, compositions, chainProd]

/-- Explicit expansion of `compAlternatingSum` for `k = 2` (used for Auric 1902, p. 179). -/
lemma compAlternatingSum_two (f : ℕ → ℕ → K) (p : ℕ) :
    compAlternatingSum f p 2 = f p (p + 1) * f (p + 1) (p + 2) - f p (p + 2) := by
  have h2 : compositions 2 = [[1, 1], [2]] := by
    simp [compositions, List.range_succ]
  rw [compAlternatingSum, h2]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil, chainProd, add_assoc]
  ring

/-- Recurrence for `compAlternatingSum f p (k + 1)` obtained by peeling off the first part
`j + 1` of each composition of `k + 1`. -/
lemma compAlternatingSum_succ (f : ℕ → ℕ → K) (p k : ℕ) :
    compAlternatingSum f p (k + 1) =
      -∑ j ∈ Finset.range (k + 1),
        f p (p + (j + 1)) * compAlternatingSum f (p + (j + 1)) (k - j) := by
  have hflat : ∀ (L : List ℕ) (h : ℕ → List K),
      (L.flatMap h).sum = (L.map fun x => (h x).sum).sum := by
    intro L h
    induction L with
    | nil => simp
    | cons x xs ih => simp [ih]
  have hmul : ∀ (c : K) (L : List (List ℕ)) (g : List ℕ → K),
      (L.map fun l => -(c * g l)).sum = -(c * (L.map g).sum) := by
    intro c L g
    induction L with
    | nil => simp
    | cons x xs ih => simp [ih]; ring
  have hrange : ∀ (m : ℕ) (g : ℕ → K),
      ((List.range m).map g).sum = ∑ j ∈ Finset.range m, g j := by
    intro m g
    induction m with
    | zero => simp
    | succ m ih => simp [List.range_succ, Finset.sum_range_succ, ih]
  rw [compAlternatingSum, compositions, List.map_flatMap, hflat, hrange, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [List.map_map]
  have hterm : (fun l => (-1 : K) ^ ((j + 1) :: l).length * chainProd f p ((j + 1) :: l)) =
      (fun l => -(f p (p + (j + 1)) * ((-1 : K) ^ l.length * chainProd f (p + (j + 1)) l))) := by
    funext l
    simp only [List.length_cons, chainProd, pow_succ]
    ring
  change ((compositions (k - j)).map
    (fun l => (-1 : K) ^ ((j + 1) :: l).length * chainProd f p ((j + 1) :: l))).sum = _
  rw [hterm, hmul, compAlternatingSum]

/-- Right-orthogonality identity for `compAlternatingSum`: if `f p p = 1`, then for `k > 0`,
`∑_{m = 0}^{k} f p (p + m) * compAlternatingSum f (p + m) (k - m) = 0`. -/
lemma compAlternatingSum_right_orthog (f : ℕ → ℕ → K) (p k : ℕ) (hf : f p p = 1) (hk : 0 < k) :
    ∑ m ∈ Finset.range (k + 1),
      f p (p + m) * compAlternatingSum f (p + m) (k - m) = 0 := by
  cases k with
  | zero => omega
  | succ k' =>
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_add_right, add_zero, Nat.sub_zero, hf, one_mul, compAlternatingSum_succ]
    ring

/-- Safe extension of a `Matrix (Fin n) (Fin n) K` to a function `ℕ → ℕ → K` by `0`
outside `Fin n`. -/
@[expose] def extendMat {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (i j : ℕ) : K :=
  if h : i < n ∧ j < n then M ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- The composition-alternating inverse matrix of an `n × n` matrix `M`, with `(p, r)` entry
`compAlternatingSum (extendMat M) p (r - p)` for `p ≤ r` and `0` for `r < p`
(Auric 1902, p. 178). -/
@[expose] def compInverseMatrix {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun p r =>
    if p.1 ≤ r.1 then compAlternatingSum (extendMat M) p.1 (r.1 - p.1) else 0

/-- Auric's symbol `T_{p+1}^{r+1}` defined as the alternating sum over compositions of `r - p`
in the `θ` symbols (Auric 1902, p. 178). -/
@[expose] def auricT {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (p r : Fin n) : K :=
  compInverseMatrix (thetaMatrix A) p r

/-- The matrix `T` with `(p, r)` entry `T_{p+1}^{r+1}` (Auric 1902, p. 178). -/
@[expose] def auricTMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K :=
  compInverseMatrix (thetaMatrix A)

/-- For `p.1 + k < n`, `auricT A p ⟨p.1 + k, h⟩` equals the composition alternating sum of
`thetaMatrix A` (Auric 1902, p. 178). -/
lemma auricT_eq_compAlternatingSum {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (p : Fin n) (k : ℕ) (hpk : p.1 + k < n) :
    auricT A p ⟨p.1 + k, hpk⟩ =
      compAlternatingSum (extendMat (thetaMatrix A)) p.1 k := by
  have hle : p.1 ≤ (⟨p.1 + k, hpk⟩ : Fin n).1 := Nat.le_add_right p.1 k
  simp only [auricT, compInverseMatrix, Matrix.of_apply, hle, ↓reduceIte, Nat.add_sub_cancel_left]

/-- `compInverseMatrix M` is always upper unitriangular. -/
lemma compInverseMatrix_isUpperUnitriangular {n : ℕ} (M : Matrix (Fin n) (Fin n) K) :
    IsUpperUnitriangular (compInverseMatrix M) := by
  constructor
  · intro i
    simp [compInverseMatrix, compAlternatingSum_zero]
  · intro i j hij
    have hnot : ¬ i.1 ≤ j.1 := Nat.not_le.mpr hij
    simp only [compInverseMatrix, Matrix.of_apply, hnot, ↓reduceIte]

/-- Right inverse property: for any upper unitriangular matrix `M`,
`M * compInverseMatrix M = 1`. -/
lemma mul_compInverseMatrix_eq_one {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (hM : IsUpperUnitriangular M) :
    M * compInverseMatrix M = 1 := by
  ext p r
  rw [Matrix.mul_apply, Matrix.one_apply]
  rcases lt_trichotomy p r with hpr | rfl | hrp
  · rw [ite_eq_right (ne_of_lt hpr)]
    have hf : extendMat M p.1 p.1 = 1 := by
      simp [extendMat, p.2, hM.1 p]
    have hk : 0 < r.1 - p.1 := by
      have : p.1 < r.1 := hpr
      omega
    rw [← compAlternatingSum_right_orthog (extendMat M) p.1 (r.1 - p.1) hf hk]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.Icc p r))]
    · refine Finset.sum_bij (fun k _ => k.1 - p.1) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc, Fin.le_def] at hk
        simp only [Finset.mem_range]
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_Icc, Fin.le_def] at hk₁ hk₂
        exact Fin.ext (by omega)
      · intro m hm
        simp only [Finset.mem_range] at hm
        refine ⟨⟨p.1 + m, by omega⟩, ?_, by simp⟩
        simp only [Finset.mem_Icc, Fin.le_def]
        omega
      · intro k hk
        simp only [Finset.mem_Icc, Fin.le_def] at hk
        have h1 : p.1 + (k.1 - p.1) = k.1 := by omega
        have h2 : r.1 - p.1 - (k.1 - p.1) = r.1 - k.1 := by omega
        rw [h1, h2]
        simp only [extendMat, p.2, k.2, and_self, ↓reduceDIte,
          compInverseMatrix, Matrix.of_apply, hk.2, ↓reduceIte]
    · intro k _ hk
      simp only [Finset.mem_Icc, not_and_or, not_le] at hk
      rcases hk with hkp | hrk
      · rw [hM.2 p k hkp, zero_mul]
      · rw [(compInverseMatrix_isUpperUnitriangular M).2 k r hrk, mul_zero]
  · rw [ite_eq_left rfl]
    rw [Finset.sum_eq_single p]
    · rw [hM.1 p, (compInverseMatrix_isUpperUnitriangular M).1 p, mul_one]
    · intro k _ hkp
      rcases lt_or_gt_of_ne hkp with hlt | hgt
      · rw [hM.2 p k hlt, zero_mul]
      · rw [(compInverseMatrix_isUpperUnitriangular M).2 k p hgt, mul_zero]
    · intro hp
      exact absurd (Finset.mem_univ p) hp
  · rw [ite_eq_right (ne_of_gt hrp)]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases lt_or_ge k p with hkp | hpk
    · rw [hM.2 p k hkp, zero_mul]
    · rw [(compInverseMatrix_isUpperUnitriangular M).2 k r (lt_of_lt_of_le hrp hpk), mul_zero]

/-- Left inverse property: for any upper unitriangular matrix `M`,
`compInverseMatrix M * M = 1`. -/
lemma compInverseMatrix_mul_eq_one {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (hM : IsUpperUnitriangular M) :
    compInverseMatrix M * M = 1 := by
  exact mul_eq_one_comm.mp (mul_compInverseMatrix_eq_one M hM)

/-- Involution property: for any upper unitriangular matrix `M`,
`compInverseMatrix (compInverseMatrix M) = M`. -/
lemma compInverseMatrix_involutive {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (hM : IsUpperUnitriangular M) :
    compInverseMatrix (compInverseMatrix M) = M := by
  have h2 : compInverseMatrix M * compInverseMatrix (compInverseMatrix M) = 1 :=
    mul_compInverseMatrix_eq_one (compInverseMatrix M) (compInverseMatrix_isUpperUnitriangular M)
  have h3 : M * compInverseMatrix M = 1 := mul_compInverseMatrix_eq_one M hM
  calc
    compInverseMatrix (compInverseMatrix M)
      = 1 * compInverseMatrix (compInverseMatrix M) := (Matrix.one_mul _).symm
    _ = (M * compInverseMatrix M) * compInverseMatrix (compInverseMatrix M) := by rw [h3]
    _ = M * (compInverseMatrix M * compInverseMatrix (compInverseMatrix M))
        := Matrix.mul_assoc _ _ _
    _ = M * 1 := by rw [h2]
    _ = M := Matrix.mul_one _

end Compositions

section LinearSystemAndReciprocity

variable {K : Type*} [Field K] {n : ℕ}

/-- Replacing the last column of `leadingSubmatrix A q` with column `q` leaves the
determinant unchanged: `D_{q+1}^{q+1} = D_{q+1}^{q+1}` (Auric 1902, p. 178). -/
lemma replacedColDet_self (A : Matrix (Fin n) (Fin n) K) (q : Fin n) :
    replacedColDet A q q = leadingDet A q := by
  unfold replacedColDet leadingDet
  congr 1
  ext i j
  by_cases hj : j = Fin.last q.1
  · subst hj
    have hq : Fin.castLE (Nat.succ_le_of_lt q.2) (Fin.last q.1) = q := Fin.ext rfl
    simp [replacedColSubmatrix, leadingSubmatrix, hq]
  · simp [replacedColSubmatrix, Matrix.updateCol_ne hj]

/-- For `r < q`, column `r` is duplicated in `replacedColSubmatrix A q r`, so
`D_{q+1}^{r+1} = 0` (Auric 1902, p. 178). -/
lemma replacedColDet_of_lt (A : Matrix (Fin n) (Fin n) K) {q r : Fin n} (h : r < q) :
    replacedColDet A q r = 0 := by
  unfold replacedColDet
  have hne : (⟨r.1, by omega⟩ : Fin (q.1 + 1)) ≠ Fin.last q.1 := by
    intro heq
    have := congrArg Fin.val heq
    simp only [Fin.val_last] at this
    omega
  apply Matrix.det_zero_of_column_eq hne
  intro i
  simp [replacedColSubmatrix, leadingSubmatrix, hne]

/-- Under `AllLeadingDetsNeZero A`, the matrix `thetaMatrix A` is upper unitriangular
(Auric 1902, p. 178). -/
lemma thetaMatrix_isUpperUnitriangular (A : Matrix (Fin n) (Fin n) K)
    (hA : AllLeadingDetsNeZero A) :
    IsUpperUnitriangular (thetaMatrix A) := by
  constructor
  · intro i
    simp [thetaMatrix, theta, replacedColDet_self, hA i]
  · intro i j hij
    simp [thetaMatrix, theta, replacedColDet_of_lt A hij]

/-- By multilinearity of the determinant in the last column, if `A *ᵥ x = b`, then
`D_{q+1}^0 = ∑ r, x r * D_{q+1}^{r+1}` (Auric 1902, p. 178-179). -/
lemma rhsDet_mulVec (A : Matrix (Fin n) (Fin n) K) (x : Fin n → K) (q : Fin n) :
    rhsDet A (A *ᵥ x) q = ∑ r : Fin n, x r * replacedColDet A q r := by
  have hcol : (fun i => (A *ᵥ x) (Fin.castLE (Nat.succ_le_of_lt q.2) i)) =
      ∑ r : Fin n, x r • (fun i => A (Fin.castLE (Nat.succ_le_of_lt q.2) i) r) := by
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [rhsDet, rhsSubmatrix, hcol]
  have hsum : ∀ (s : Finset (Fin n)) (v : Fin n → Fin (q.1 + 1) → K),
      ((leadingSubmatrix A q).updateCol (Fin.last q.1) (∑ r ∈ s, v r)).det =
        ∑ r ∈ s, ((leadingSubmatrix A q).updateCol (Fin.last q.1) (v r)).det := by
    intro s v
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 : (0 : Fin (q.1 + 1) → K) = (0 : K) • (0 : Fin (q.1 + 1) → K) := by simp
      rw [h0]
      simp only [Matrix.det_updateCol_smul, zero_mul]
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, Matrix.det_updateCol_add, ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Matrix.det_updateCol_smul, replacedColDet, replacedColSubmatrix]

/-- Matrix form of the linear relation `Θ *ᵥ x = θ^0` for a solution of `A *ᵥ x = b`
(Auric 1902, p. 179). -/
lemma thetaMatrix_mulVec_eq_thetaRhs (A : Matrix (Fin n) (Fin n) K) (b x : Fin n → K)
    (hx : A *ᵥ x = b) :
    thetaMatrix A *ᵥ x = thetaRhs A b := by
  funext q
  rw [← hx]
  simp only [Matrix.mulVec, dotProduct, thetaMatrix, Matrix.of_apply, theta, thetaRhs,
    rhsDet_mulVec, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

/-- Auric's reciprocal linear relation `θ_p^0 = ∑_{k=0}^{n-p} θ_p^{p+k} x_{p+k}`
(Auric 1902, p. 179). -/
theorem thetaRhs_eq_sum (A : Matrix (Fin n) (Fin n) K) (b x : Fin n → K)
    (hx : A *ᵥ x = b) (p : Fin n) :
    thetaRhs A b p =
      ∑ k : Fin (n - p.1), theta A p ⟨p.1 + k.1, by omega⟩ * x ⟨p.1 + k.1, by omega⟩ := by
  have h := congr_fun (thetaMatrix_mulVec_eq_thetaRhs A b x hx).symm p
  rw [h]
  simp only [Matrix.mulVec, dotProduct, thetaMatrix, Matrix.of_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin n => p ≤ r)]
  have hzero : ∑ r ∈ Finset.univ.filter (fun r : Fin n => ¬ p ≤ r), theta A p r * x r = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hr
    simp [theta, replacedColDet_of_lt A hr]
  rw [hzero, add_zero]
  refine Finset.sum_nbij'
    (fun r : Fin n => (⟨r.1 - p.1, by omega⟩ : Fin (n - p.1)))
    (fun k : Fin (n - p.1) => (⟨p.1 + k.1, by omega⟩ : Fin n))
    (fun _ _ => Finset.mem_univ _)
    (fun k _ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
      exact Nat.le_add_right _ _)
    (fun r hr => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hr
      ext
      dsimp
      omega)
    (fun k _ => by
      ext
      dsimp
      omega)
    (fun r hr => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hr
      have heq : (⟨p.1 + (r.1 - p.1), by omega⟩ : Fin n) = r := by
        ext
        dsimp
        omega
      rw [heq])

/-- Matrix inverse identity `Θ * T = 1` (Auric 1902, p. 179). -/
theorem thetaMatrix_mul_auricTMatrix (A : Matrix (Fin n) (Fin n) K)
    (hA : AllLeadingDetsNeZero A) :
    thetaMatrix A * auricTMatrix A = 1 :=
  mul_compInverseMatrix_eq_one (thetaMatrix A) (thetaMatrix_isUpperUnitriangular A hA)

/-- Matrix inverse identity `T * Θ = 1` (Auric 1902, p. 179). -/
theorem auricTMatrix_mul_thetaMatrix (A : Matrix (Fin n) (Fin n) K)
    (hA : AllLeadingDetsNeZero A) :
    auricTMatrix A * thetaMatrix A = 1 :=
  compInverseMatrix_mul_eq_one (thetaMatrix A) (thetaMatrix_isUpperUnitriangular A hA)

/-- Auric's general solution formula for the linear system (1) `A *ᵥ x = b`:
`x_p = ∑_{k=0}^{n-p} θ_{p+k}^0 * T_p^{p+k}` (Auric 1902, p. 178 & p. 179). -/
theorem solution_eq_sum_auricT (A : Matrix (Fin n) (Fin n) K) (hA : AllLeadingDetsNeZero A)
    (b x : Fin n → K) (hx : A *ᵥ x = b) (p : Fin n) :
    x p =
      ∑ k : Fin (n - p.1),
        thetaRhs A b ⟨p.1 + k.1, by omega⟩ * auricT A p ⟨p.1 + k.1, by omega⟩ := by
  have h1 : x = auricTMatrix A *ᵥ thetaRhs A b := by
    calc
      x = (1 : Matrix (Fin n) (Fin n) K) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = (auricTMatrix A * thetaMatrix A) *ᵥ x := by rw [auricTMatrix_mul_thetaMatrix A hA]
      _ = auricTMatrix A *ᵥ (thetaMatrix A *ᵥ x) := (Matrix.mulVec_mulVec x _ _).symm
      _ = auricTMatrix A *ᵥ thetaRhs A b := by rw [thetaMatrix_mulVec_eq_thetaRhs A b x hx]
  have hp : x p = ∑ r : Fin n, auricT A p r * thetaRhs A b r := by
    simpa [Matrix.mulVec, dotProduct, auricTMatrix, auricT] using congr_fun h1 p
  rw [hp]
  have hzero : ∀ r : Fin n, ¬ p.1 ≤ r.1 → auricT A p r * thetaRhs A b r = 0 := by
    intro r hr
    have hlt : r < p := Nat.lt_of_not_ge hr
    have h0 : auricT A p r = 0 :=
      (compInverseMatrix_isUpperUnitriangular (thetaMatrix A)).2 p r hlt
    rw [h0, zero_mul]
  rw [← Finset.sum_filter_of_ne (p := fun r : Fin n => p.1 ≤ r.1) (by
    intro r _ hne
    by_contra hnot
    exact hne (hzero r hnot))]
  symm
  refine Finset.sum_bij (fun k _ => ⟨p.1 + k.1, by omega⟩) ?_ ?_ ?_ ?_
  · intro k _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Nat.le_add_right p.1 k.1
  · intro k₁ _ k₂ _ h
    ext
    have hval := congr_arg Fin.val h
    dsimp at hval
    omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    refine ⟨⟨r.1 - p.1, by omega⟩, Finset.mem_univ _, ?_⟩
    ext
    dsimp
    omega
  · intro k _
    rw [mul_comm]

/-- Reciprocity between `θ` and `T`: `θ_p^{p+k}` is expressed in terms of `T` by the exact
same alternating sum over compositions of `k` (Auric 1902, p. 179):
`θ_p^{p+k} = ∑_{λ₁ + ... + λ_ν = k} (-1)^ν T_p^{p+λ₁} ... T_{p+k-λ_ν}^{p+k}`. -/
theorem theta_eq_compAlternatingSum_auricT (A : Matrix (Fin n) (Fin n) K)
    (hA : AllLeadingDetsNeZero A) (p : Fin n) (k : ℕ) (hpk : p.1 + k < n) :
    theta A p ⟨p.1 + k, hpk⟩ =
      compAlternatingSum (extendMat (auricTMatrix A)) p.1 k := by
  have hinv := compInverseMatrix_involutive (thetaMatrix A) (thetaMatrix_isUpperUnitriangular A hA)
  have hval := congr_fun (congr_fun hinv p) ⟨p.1 + k, hpk⟩
  have hle : p.1 ≤ (⟨p.1 + k, hpk⟩ : Fin n).1 := Nat.le_add_right p.1 k
  change compInverseMatrix (auricTMatrix A) p ⟨p.1 + k, hpk⟩ = thetaMatrix A p ⟨p.1 + k,
      hpk⟩ at hval
  simp only [compInverseMatrix, Matrix.of_apply, hle, ↓reduceIte, Nat.add_sub_cancel_left] at hval
  exact hval.symm

/-- Orthogonality relations between `θ` and `T` (Auric 1902, p. 179):
for `i > 0`, `∑_{k=0}^i θ_p^{p+k} T_{p+k}^{p+i} = ∑_{k=0}^i T_p^{p+k} θ_{p+k}^{p+i} = 0`
(and for `i = 0`, both sums equal `1`). -/
theorem auricT_theta_orthogonality (A : Matrix (Fin n) (Fin n) K)
    (hA : AllLeadingDetsNeZero A) (p : Fin n) (i : ℕ) (hpi : p.1 + i < n) :
    (∑ k : Fin (i + 1),
        theta A p ⟨p.1 + k.1, by omega⟩ *
          auricT A ⟨p.1 + k.1, by omega⟩ ⟨p.1 + i, hpi⟩) = (if i = 0 then 1 else 0) ∧
    (∑ k : Fin (i + 1),
        auricT A p ⟨p.1 + k.1, by omega⟩ *
          theta A ⟨p.1 + k.1, by omega⟩ ⟨p.1 + i, hpi⟩) = (if i = 0 then 1 else 0) := by
  have hsum : ∀ (M N : Matrix (Fin n) (Fin n) K),
      IsUpperUnitriangular M → IsUpperUnitriangular N →
      (∑ k : Fin (i + 1), M p ⟨p.1 + k.1, by omega⟩ * N ⟨p.1 + k.1, by omega⟩ ⟨p.1 + i, hpi⟩) =
        (M * N) p ⟨p.1 + i, hpi⟩ := by
    intro M N hM hN
    let e : Fin (i + 1) → Fin n := fun k => ⟨p.1 + k.1, by omega⟩
    have he : Function.Injective e := by
      intro a b hab
      ext
      have := congr_arg Fin.val hab
      dsimp [e] at this
      omega
    rw [Matrix.mul_apply]
    calc
      (∑ k : Fin (i + 1), M p (e k) * N (e k) ⟨p.1 + i, hpi⟩)
        = ∑ m ∈ Finset.univ.image e, M p m * N m ⟨p.1 + i, hpi⟩ := by
          rw [Finset.sum_image (fun a _ b _ h => he h)]
      _ = ∑ m : Fin n, M p m * N m ⟨p.1 + i, hpi⟩ := by
          refine Finset.sum_subset (Finset.subset_univ _) ?_
          intro m _ hm
          by_cases h1 : m.1 < p.1
          · rw [hM.2 p m h1, zero_mul]
          · by_cases h2 : p.1 + i < m.1
            · rw [hN.2 m ⟨p.1 + i, hpi⟩ h2, mul_zero]
            · exfalso
              apply hm
              refine Finset.mem_image.mpr ⟨⟨m.1 - p.1, by omega⟩, Finset.mem_univ _, ?_⟩
              ext
              dsimp [e]
              omega
  have hone : (1 : Matrix (Fin n) (Fin n) K) p ⟨p.1 + i, hpi⟩ = if i = 0 then 1 else 0 := by
    rw [Matrix.one_apply]
    have hiff : p = ⟨p.1 + i, hpi⟩ ↔ i = 0 := by
      constructor
      · intro h
        have := congr_arg Fin.val h
        dsimp at this
        omega
      · intro h
        ext
        dsimp
        omega
    simp [hiff]
  have hθ := thetaMatrix_isUpperUnitriangular A hA
  have hT := compInverseMatrix_isUpperUnitriangular (thetaMatrix A)
  constructor
  · have h := hsum (thetaMatrix A) (auricTMatrix A) hθ hT
    rw [thetaMatrix_mul_auricTMatrix A hA, hone] at h
    exact h
  · have h := hsum (auricTMatrix A) (thetaMatrix A) hT hθ
    rw [auricTMatrix_mul_thetaMatrix A hA, hone] at h
    exact h

end LinearSystemAndReciprocity

section MainDeterminantIdentity

variable {K : Type*} [Field K] {n : ℕ}

/-- Leading determinants of the truncated matrix `leadingSubmatrix A m` agree with those
of `A` for indices `q ≤ m`. -/
lemma leadingDet_leadingSubmatrix (A : Matrix (Fin n) (Fin n) K) (m : Fin n)
    (q : Fin (m.1 + 1)) :
    leadingDet (leadingSubmatrix A m) q = leadingDet A (Fin.castLE (Nat.succ_le_of_lt m.2) q) := by
  simp only [leadingDet, leadingSubmatrix]
  congr 1

/-- Replaced-column determinants of `leadingSubmatrix A m` agree with those of `A` for
indices `q, r ≤ m`. -/
lemma replacedColDet_leadingSubmatrix (A : Matrix (Fin n) (Fin n) K) (m : Fin n)
    (q r : Fin (m.1 + 1)) :
    replacedColDet (leadingSubmatrix A m) q r =
      replacedColDet A (Fin.castLE (Nat.succ_le_of_lt m.2) q)
        (Fin.castLE (Nat.succ_le_of_lt m.2) r) := rfl

/-- If `A` has all leading determinants nonzero, so does `leadingSubmatrix A m`. -/
lemma allLeadingDetsNeZero_leadingSubmatrix (A : Matrix (Fin n) (Fin n) K)
    (hA : AllLeadingDetsNeZero A) (m : Fin n) :
    AllLeadingDetsNeZero (leadingSubmatrix A m) := by
  intro q
  rw [leadingDet_leadingSubmatrix]
  exact hA _

/-- `auricT` for the truncated matrix `leadingSubmatrix A m` agrees with `auricT A` on
indices `≤ m`. -/
lemma auricT_leadingSubmatrix (A : Matrix (Fin n) (Fin n) K) (m : Fin n)
    (p r : Fin (m.1 + 1)) :
    auricT (leadingSubmatrix A m) p r =
      auricT A (Fin.castLE (Nat.succ_le_of_lt m.2) p)
        (Fin.castLE (Nat.succ_le_of_lt m.2) r) := by
  have hext : ∀ i j, i ≤ m.1 → j ≤ m.1 →
      extendMat (thetaMatrix (leadingSubmatrix A m)) i j = extendMat (thetaMatrix A) i j := by
    intro i j hi hj
    have hi1 : i < m.1 + 1 := Nat.lt_succ_of_le hi
    have hj1 : j < m.1 + 1 := Nat.lt_succ_of_le hj
    have hi2 : i < n := lt_of_le_of_lt hi m.2
    have hj2 : j < n := lt_of_le_of_lt hj m.2
    simp only [extendMat, hi1, hj1, hi2, hj2, and_self, ↓reduceDIte, thetaMatrix, Matrix.of_apply,
      theta, replacedColDet_leadingSubmatrix, leadingDet_leadingSubmatrix]
    rfl
  have hchain : ∀ (l : List ℕ) (i : ℕ), i + l.sum ≤ m.1 →
      chainProd (extendMat (thetaMatrix (leadingSubmatrix A m))) i l =
        chainProd (extendMat (thetaMatrix A)) i l := by
    intro l
    induction l with
    | nil =>
      intro i _
      rfl
    | cons d ds ih =>
      intro i hi
      simp only [List.sum_cons] at hi
      simp only [chainProd]
      rw [hext i (i + d) (by omega) (by omega), ih (i + d) (by omega)]
  simp only [auricT, compInverseMatrix, Matrix.of_apply, Fin.val_castLE]
  split_ifs with hpr
  · simp only [compAlternatingSum]
    congr 1
    apply List.map_congr_left
    intro l hl
    have hsum : l.sum = r.1 - p.1 := ((mem_compositions_iff (r.1 - p.1) l).mp hl).2
    have hr : r.1 < m.1 + 1 := r.2
    rw [hchain l p.1 (by omega)]
  · rfl

/-- Replacing column `c` of a `(d + 1) × (d + 1)` matrix `M` with the last standard basis
vector `Pi.single (Fin.last d) 1` produces determinant `(-1)^(d + c) * minorDel1 M last c`
(cofactor expansion along column `c`, used in Auric 1902, p. 178). -/
lemma det_updateCol_single_last {d : ℕ} (M : Matrix (Fin (d + 1)) (Fin (d + 1)) K)
    (c : Fin (d + 1)) :
    (M.updateCol c (Pi.single (Fin.last d) (1 : K))).det =
      (-1 : K) ^ (d + c.1) * minorDel1 M (Fin.last d) c := by
  rw [Matrix.det_succ_column _ c, Finset.sum_eq_single (Fin.last d)]
  · have hsub :
        (M.updateCol c (Pi.single (Fin.last d) (1 : K))).submatrix (Fin.last d).succAbove
            c.succAbove =
          M.submatrix (Fin.last d).succAbove c.succAbove := by
      ext i j
      simp [Matrix.submatrix_apply]
    simp [minorDel1]
  · intro i _ hi
    simp [Matrix.updateCol_self, Pi.single_eq_of_ne hi]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- For `q < Fin.last d`, the right-hand side determinant `D_{q+1}^0` with special vector
`b = Pi.single (Fin.last d) 1` vanishes (Auric 1902, p. 178). -/
lemma rhsDet_single_last_of_lt {d : ℕ} (M : Matrix (Fin (d + 1)) (Fin (d + 1)) K)
    (q : Fin (d + 1)) (hq : q < Fin.last d) :
    rhsDet M (Pi.single (Fin.last d) (1 : K)) q = 0 := by
  unfold rhsDet
  apply Matrix.det_eq_zero_of_column_eq_zero (Fin.last q.1)
  intro i
  simp only [rhsSubmatrix, Matrix.updateCol_self]
  apply Pi.single_eq_of_ne
  intro h
  have h1 : i.1 = d := by
    have := congr_arg Fin.val h
    simpa using this
  have h2 : q.1 < d := hq
  omega

/-- At `q = Fin.last d`, the right-hand side determinant `D_{d+1}^0` with special vector
`b = Pi.single (Fin.last d) 1` equals `minorDel1 M (Fin.last d) (Fin.last d)`
(Auric 1902, p. 178). -/
lemma rhsDet_single_last_eq {d : ℕ} (M : Matrix (Fin (d + 1)) (Fin (d + 1)) K) :
    rhsDet M (Pi.single (Fin.last d) (1 : K)) (Fin.last d) =
      minorDel1 M (Fin.last d) (Fin.last d) := by
  have hsub : rhsSubmatrix M (Pi.single (Fin.last d) (1 : K)) (Fin.last d) =
      M.updateCol (Fin.last d) (Pi.single (Fin.last d) (1 : K)) := by
    ext i j
    simp [rhsSubmatrix, leadingSubmatrix, Matrix.updateCol_apply]
  rw [rhsDet, hsub, det_updateCol_single_last]
  have heven : Even (d + (Fin.last d).1) := ⟨d, rfl⟩
  rw [heven.neg_one_pow, one_mul]

/-- Under `AllLeadingDetsNeZero A`, the minor `D_{m+1}^{m+1}(a_{m+1}^{m+1})` (which equals
`1` when `m = 0` and `D_m^m` when `m > 0`) is nonzero. -/
lemma minorDel1_last_last_ne_zero (A : Matrix (Fin n) (Fin n) K)
    (hA : AllLeadingDetsNeZero A) (m : Fin n) :
    minorDel1 (leadingSubmatrix A m) (Fin.last m.1) (Fin.last m.1) ≠ 0 := by
  rcases m with ⟨m, hm⟩
  cases m with
  | zero =>
    simp [minorDel1]
  | succ d =>
    have hd : d < n := Nat.lt_of_succ_lt hm
    have heq : minorDel1 (leadingSubmatrix A ⟨d + 1, hm⟩) (Fin.last (d + 1)) (Fin.last (d + 1)) =
        leadingDet A ⟨d, hd⟩ := by
      simp only [minorDel1, leadingDet]
      congr 1
      ext i j
      simp only [leadingSubmatrix, Matrix.submatrix_apply, Fin.succAbove_last]
      rfl
    rw [heq]
    exact hA ⟨d, hd⟩

/-- **Headline Theorem 1 (Auric 1902, p. 178)**:
Expression of `T_p^{p+k}` as a signed ratio of two minors of `D_{p+k}^{p+k}`:
`T_p^{p+k} = (-1)^k * D_{p+k}^{p+k}(a_{p+k}^p) / D_{p+k}^{p+k}(a_{p+k}^{p+k})`. -/
theorem auricT_eq_minor_ratio (A : Matrix (Fin n) (Fin n) K) (hA : AllLeadingDetsNeZero A)
    (p : Fin n) (k : ℕ) (hpk : p.1 + k < n) :
    auricT A p ⟨p.1 + k, hpk⟩ =
      (-1 : K) ^ k *
        minorDel1 (leadingSubmatrix A ⟨p.1 + k, hpk⟩)
          (Fin.last (p.1 + k)) ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 k)⟩ /
        minorDel1 (leadingSubmatrix A ⟨p.1 + k, hpk⟩)
          (Fin.last (p.1 + k)) (Fin.last (p.1 + k)) := by
  let m : Fin n := ⟨p.1 + k, hpk⟩
  let M : Matrix (Fin (m.1 + 1)) (Fin (m.1 + 1)) K := leadingSubmatrix A m
  let b : Fin (m.1 + 1) → K := Pi.single (Fin.last m.1) (1 : K)
  let p' : Fin (m.1 + 1) := ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 k)⟩
  have hM : AllLeadingDetsNeZero M := allLeadingDetsNeZero_leadingSubmatrix A hA m
  have hMdet : M.det ≠ 0 := hA m
  have hmin : minorDel1 M (Fin.last m.1) (Fin.last m.1) ≠ 0 :=
    minorDel1_last_last_ne_zero A hA m
  have hcast_last : Fin.castLE (Nat.succ_le_of_lt m.2) (Fin.last m.1) = m :=
    Fin.ext rfl
  have hcast_p' : Fin.castLE (Nat.succ_le_of_lt m.2) p' = p :=
    Fin.ext rfl
  have hMdet_last : leadingDet M (Fin.last m.1) = M.det := by
    rw [leadingDet_leadingSubmatrix, hcast_last]
    rfl
  let x : Fin (m.1 + 1) → K := (M.det)⁻¹ • M.cramer b
  have hx : M *ᵥ x = b := by
    dsimp [x]
    rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, inv_smul_smul₀ hMdet]
  have hsign : (-1 : K) ^ (m.1 + p'.1) = (-1 : K) ^ k := by
    have hexp : m.1 + p'.1 = k + 2 * p.1 := by dsimp [m, p']; omega
    rw [hexp, pow_add, pow_mul]
    norm_num
  have hxp'_cramer : x p' = (-1 : K) ^ k * minorDel1 M (Fin.last m.1) p' / M.det := by
    simp only [x, b, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, det_updateCol_single_last,
      hsign, div_eq_inv_mul]
  have hxp'_auric : x p' =
      minorDel1 M (Fin.last m.1) (Fin.last m.1) / M.det * auricT A p m := by
    rw [solution_eq_sum_auricT M hM b x hx p']
    rw [Finset.sum_eq_single (⟨k, by dsimp [m, p']; omega⟩ : Fin (m.1 + 1 - p'.1))]
    · have hlast : (⟨p'.1 + k, by dsimp [m, p']; omega⟩ : Fin (m.1 + 1)) = Fin.last m.1 :=
        Fin.ext rfl
      rw [hlast, thetaRhs, rhsDet_single_last_eq, hMdet_last, auricT_leadingSubmatrix,
        hcast_p', hcast_last]
    · intro j _ hj
      have hjlt : (⟨p'.1 + j.1, by omega⟩ : Fin (m.1 + 1)) < Fin.last m.1 := by
        change p'.1 + j.1 < m.1
        have : j.1 ≠ k := fun h => hj (Fin.ext h)
        have := j.2
        dsimp [m, p'] at this ⊢
        omega
      rw [thetaRhs, rhsDet_single_last_of_lt M _ hjlt, zero_div, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h1 : (-1 : K) ^ k * minorDel1 M (Fin.last m.1) p' / M.det =
      minorDel1 M (Fin.last m.1) (Fin.last m.1) / M.det * auricT A p m :=
    hxp'_cramer.symm.trans hxp'_auric
  have h2 : (-1 : K) ^ k * minorDel1 M (Fin.last m.1) p' =
      minorDel1 M (Fin.last m.1) (Fin.last m.1) * auricT A p m := by
    have hmul := congr_arg (· * M.det) h1
    rw [div_mul_cancel₀ _ hMdet, mul_right_comm, div_mul_cancel₀ _ hMdet] at hmul
    exact hmul
  rw [eq_div_iff hmin, mul_comm]
  exact h2.symm

/-- **Headline Theorem 2 (Auric 1902, p. 179)**:
Auric's very general determinant identity:
`D_{p+k}^{p+k}(a_{p+k}^p) / D_{p+k}^{p+k}(a_{p+k}^{p+k}) =`
`∑_{λ₁ + ... + λ_ν = k} (-1)^{k + ν} * (D_p^{p+λ₁} / D_p^p) * ... *`
`(D_{p+k-λ_ν}^{p+k} / D_{p+k-λ_ν}^{p+k-λ_ν})`. -/
theorem auric_general_determinant_identity (A : Matrix (Fin n) (Fin n) K)
    (hA : AllLeadingDetsNeZero A) (p : Fin n) (k : ℕ) (hpk : p.1 + k < n) :
    minorDel1 (leadingSubmatrix A ⟨p.1 + k, hpk⟩)
        (Fin.last (p.1 + k)) ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 k)⟩ /
      minorDel1 (leadingSubmatrix A ⟨p.1 + k, hpk⟩)
        (Fin.last (p.1 + k)) (Fin.last (p.1 + k)) =
    ((compositions k).map fun l =>
      (-1 : K) ^ (k + l.length) * chainProd (extendMat (thetaMatrix A)) p.1 l).sum := by
  have h1 := auricT_eq_minor_ratio A hA p k hpk
  have h2 := auricT_eq_compAlternatingSum A p k hpk
  have h3 : (-1 : K) ^ k *
      (minorDel1 (leadingSubmatrix A ⟨p.1 + k, hpk⟩)
          (Fin.last (p.1 + k)) ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 k)⟩ /
        minorDel1 (leadingSubmatrix A ⟨p.1 + k, hpk⟩)
          (Fin.last (p.1 + k)) (Fin.last (p.1 + k))) =
      compAlternatingSum (extendMat (thetaMatrix A)) p.1 k := by
    rw [← mul_div_assoc, ← h1, h2]
  have hsign : (-1 : K) ^ k * (-1 : K) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  have hmul : ∀ (L : List (List ℕ)),
      (-1 : K) ^ k *
        (L.map fun l => (-1 : K) ^ l.length * chainProd (extendMat (thetaMatrix A)) p.1 l).sum =
      (L.map fun l =>
        (-1 : K) ^ (k + l.length) * chainProd (extendMat (thetaMatrix A)) p.1 l).sum := by
    intro L
    induction L with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, ih, pow_add, mul_assoc]
  calc
    minorDel1 (leadingSubmatrix A ⟨p.1 + k, hpk⟩)
        (Fin.last (p.1 + k)) ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 k)⟩ /
      minorDel1 (leadingSubmatrix A ⟨p.1 + k, hpk⟩)
        (Fin.last (p.1 + k)) (Fin.last (p.1 + k))
      = (-1 : K) ^ k * ((-1 : K) ^ k *
          (minorDel1 (leadingSubmatrix A ⟨p.1 + k, hpk⟩)
              (Fin.last (p.1 + k)) ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 k)⟩ /
            minorDel1 (leadingSubmatrix A ⟨p.1 + k, hpk⟩)
              (Fin.last (p.1 + k)) (Fin.last (p.1 + k)))) := by
        rw [← mul_assoc, hsign, one_mul]
    _ = (-1 : K) ^ k * compAlternatingSum (extendMat (thetaMatrix A)) p.1 k := by
        rw [h3]
    _ = ((compositions k).map fun l =>
          (-1 : K) ^ (k + l.length) * chainProd (extendMat (thetaMatrix A)) p.1 l).sum :=
        hmul (compositions k)

end MainDeterminantIdentity

section ApplicationCaseTwo

variable {K : Type*} [Field K] {n : ℕ}

/-- Identification `D_{p+2}^{p+2}(a_{p+2}^{p+2}) = D_{p+1}^{p+1}` (Auric 1902, p. 179). -/
lemma minorDel1_p2_p2_eq (A : Matrix (Fin n) (Fin n) K) (p : Fin n) (hp : p.1 + 2 < n) :
    minorDel1 (leadingSubmatrix A ⟨p.1 + 2, hp⟩) (Fin.last (p.1 + 2)) (Fin.last (p.1 + 2)) =
      leadingDet A ⟨p.1 + 1, by omega⟩ := by
  simp only [minorDel1, leadingDet, leadingSubmatrix]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, Fin.succAbove_last]
  have h : ∀ k : Fin (p.1 + 2),
      Fin.castLE (Nat.succ_le_of_lt hp) k.castSucc =
        Fin.castLE (Nat.succ_le_of_lt (by omega)) k := fun k => by
    ext
    simp
  rw [h i, h j]

/-- Identification `D_{p+2}^{p+2}(a_{p+2}^{p+1}) = D_{p+1}^{p+2}` (Auric 1902, p. 179). -/
lemma minorDel1_p2_p1_eq (A : Matrix (Fin n) (Fin n) K) (p : Fin n) (hp : p.1 + 2 < n) :
    minorDel1 (leadingSubmatrix A ⟨p.1 + 2, hp⟩)
        (Fin.last (p.1 + 2)) ⟨p.1 + 1, Nat.lt_succ_of_le (Nat.le_succ _)⟩ =
      replacedColDet A ⟨p.1 + 1, by omega⟩ ⟨p.1 + 2, hp⟩ := by
  unfold minorDel1 replacedColDet leadingSubmatrix replacedColSubmatrix
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.updateCol_apply, Fin.succAbove]
  have hi : i.castSucc < Fin.last (p.1 + 2) := by
    simp [Fin.lt_def]
  simp only [hi, ↓reduceIte]
  by_cases hj : j = Fin.last (p.1 + 1)
  · subst hj
    have hnot : ¬ (Fin.last (p.1 + 1)).castSucc < ⟨p.1 + 1, Nat.lt_succ_of_le (Nat.le_succ _)⟩ := by
      simp [Fin.lt_def]
    simp only [hnot, ↓reduceIte]
    congr 1
  · have hjlt : j.castSucc < ⟨p.1 + 1, Nat.lt_succ_of_le (Nat.le_succ _)⟩ := by
      simp only [Fin.lt_def, Fin.val_castSucc]
      have hne : j.1 ≠ p.1 + 1 := fun h => hj (Fin.ext h)
      omega
    simp only [hj, hjlt, ↓reduceIte]
    congr 1

/-- Identification `D_{p+2}^{p+2}(a_{p+1}^{p+1} a_{p+2}^{p+2}) = D_p^p` (Auric 1902, p. 179). -/
lemma minorDel2_p1p2_p1p2_eq (A : Matrix (Fin n) (Fin n) K) (p : Fin n) (hp : p.1 + 2 < n) :
    minorDel2 (leadingSubmatrix A ⟨p.1 + 2, hp⟩)
        (Fin.last (p.1 + 1)) (Fin.last (p.1 + 2))
        (Fin.last (p.1 + 1)) (Fin.last (p.1 + 2)) =
      leadingDet A p := by
  simp only [minorDel2, leadingDet, leadingSubmatrix]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, Fin.succAbove_last]
  refine congr_arg₂ A (Fin.ext ?_) (Fin.ext ?_) <;> simp

/-- Identification `D_{p+2}^{p+2}(a_{p+1}^p a_{p+2}^{p+2}) = D_p^{p+1}` (Auric 1902, p. 179). -/
lemma minorDel2_p1p2_pp2_eq (A : Matrix (Fin n) (Fin n) K) (p : Fin n) (hp : p.1 + 2 < n) :
    minorDel2 (leadingSubmatrix A ⟨p.1 + 2, hp⟩)
        (Fin.last (p.1 + 1)) (Fin.last (p.1 + 2))
        ⟨p.1, Nat.lt_succ_of_le (Nat.le_succ _)⟩ (Fin.last (p.1 + 2)) =
      replacedColDet A p ⟨p.1 + 1, by omega⟩ := by
  unfold minorDel2 replacedColDet replacedColSubmatrix leadingSubmatrix
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, Fin.succAbove_last]
  by_cases hj : j = Fin.last p.1
  · subst hj
    rw [Matrix.updateCol_self]
    have hle : (⟨p.1, Nat.lt_succ_of_le (Nat.le_succ _)⟩ : Fin (p.1 + 2))
        ≤ (Fin.last p.1).castSucc := by
      simp [Fin.le_def]
    rw [Fin.succAbove_of_le_castSucc _ _ hle]
    congr 1
  · rw [Matrix.updateCol_ne hj, Matrix.submatrix_apply]
    have hlt : j.castSucc < (⟨p.1, Nat.lt_succ_of_le (Nat.le_succ _)⟩ : Fin (p.1 + 2)) := by
      simp only [Fin.lt_def, Fin.val_castSucc]
      have hne : j.1 ≠ p.1 := fun h => hj (Fin.ext h)
      omega
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
    congr 1

/-- Identification `D_{p+2}^{p+2}(a_{p+1}^p a_{p+2}^{p+1}) = D_p^{p+2}` (Auric 1902, p. 179). -/
lemma minorDel2_p1p2_pp1_eq (A : Matrix (Fin n) (Fin n) K) (p : Fin n) (hp : p.1 + 2 < n) :
    minorDel2 (leadingSubmatrix A ⟨p.1 + 2, hp⟩)
        (Fin.last (p.1 + 1)) (Fin.last (p.1 + 2))
        ⟨p.1, Nat.lt_succ_of_le (Nat.le_succ _)⟩
        ⟨p.1 + 1, Nat.lt_succ_of_le (Nat.le_succ _)⟩ =
      replacedColDet A p ⟨p.1 + 2, hp⟩ := by
  unfold minorDel2 replacedColDet replacedColSubmatrix leadingSubmatrix
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.updateCol_apply, Fin.succAbove_last]
  by_cases hj : j = Fin.last p.1
  · subst hj
    simp only [↓reduceIte]
    have h1 : (⟨p.1, Nat.lt_succ_of_le (Nat.le_succ _)⟩ : Fin (p.1 + 2)).succAbove (Fin.last p.1) =
        ⟨p.1 + 1, by omega⟩ := by
      rw [Fin.succAbove_of_le_castSucc]
      · ext; simp [Fin.last]
      · simp [Fin.last]
    have h2 : (⟨p.1 + 1, Nat.lt_succ_of_le (Nat.le_succ _)⟩ : Fin (p.1 + 3)).succAbove
        ⟨p.1 + 1, by omega⟩ = ⟨p.1 + 2, by omega⟩ := by
      rw [Fin.succAbove_of_le_castSucc]
      · ext; simp
      · simp
    rw [h1, h2]
    refine congrArg₂ A ?_ ?_ <;> ext <;> simp
  · simp only [hj, ↓reduceIte]
    have hjlt : j.1 < p.1 := by
      have := j.2
      have : j.1 ≠ p.1 := fun h => hj (Fin.ext h)
      omega
    have h1 : (⟨p.1, Nat.lt_succ_of_le (Nat.le_succ _)⟩ : Fin (p.1 + 2)).succAbove j =
        j.castSucc := by
      rw [Fin.succAbove_of_castSucc_lt]
      simp [Fin.lt_def, hjlt]
    have h2 : (⟨p.1 + 1, Nat.lt_succ_of_le (Nat.le_succ _)⟩ : Fin (p.1 + 3)).succAbove
        j.castSucc = j.castSucc.castSucc := by
      rw [Fin.succAbove_of_castSucc_lt]
      simp [Fin.lt_def]
      omega
    rw [h1, h2]
    refine congrArg₂ A ?_ ?_ <;> ext <;> simp

/-- **Application for `k = 2` (fractional form, Auric 1902, p. 179)**:
`D_{p+2}^{p+2}(a_{p+2}^p) / D_{p+2}^{p+2}(a_{p+2}^{p+2}) =`
`(D_p^{p+1} * D_{p+1}^{p+2}) / (D_p^p * D_{p+1}^{p+1}) - D_p^{p+2} / D_p^p`. -/
theorem auric_case_k_eq_two_ratio (A : Matrix (Fin n) (Fin n) K)
    (hA : AllLeadingDetsNeZero A) (p : Fin n) (hp : p.1 + 2 < n) :
    minorDel1 (leadingSubmatrix A ⟨p.1 + 2, hp⟩)
        (Fin.last (p.1 + 2)) ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 2)⟩ /
      minorDel1 (leadingSubmatrix A ⟨p.1 + 2, hp⟩)
        (Fin.last (p.1 + 2)) (Fin.last (p.1 + 2)) =
    (replacedColDet A p ⟨p.1 + 1, by omega⟩ *
      replacedColDet A ⟨p.1 + 1, by omega⟩ ⟨p.1 + 2, hp⟩) /
      (leadingDet A p * leadingDet A ⟨p.1 + 1, by omega⟩) -
    replacedColDet A p ⟨p.1 + 2, hp⟩ / leadingDet A p := by
  rw [auric_general_determinant_identity A hA p 2 hp]
  have h2 : compositions 2 = [[1, 1], [2]] := by
    simp [compositions, List.range_succ]
  have hp0 : p.1 < n := p.2
  have hp1 : p.1 + 1 < n := by omega
  rw [h2]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil, chainProd, add_assoc, extendMat, hp0, hp1, hp, and_self, ↓reduceDIte,
    thetaMatrix, Matrix.of_apply, theta, mul_one, add_zero, div_mul_div_comm]
  ring

/-- **Application for `k = 2` (cleared-denominator minor form, Auric 1902, p. 179)**:
`D_{p+2}^{p+2}(a_{p+2}^p) * D_{p+2}^{p+2}(a_{p+1}^{p+1} a_{p+2}^{p+2}) =`
`D_{p+2}^{p+2}(a_{p+1}^p a_{p+2}^{p+2}) * D_{p+2}^{p+2}(a_{p+2}^{p+1}) -`
`D_{p+2}^{p+2}(a_{p+1}^p a_{p+2}^{p+1}) * D_{p+2}^{p+2}(a_{p+2}^{p+2})`. -/
theorem auric_case_k_eq_two_minors (A : Matrix (Fin n) (Fin n) K)
    (hA : AllLeadingDetsNeZero A) (p : Fin n) (hp : p.1 + 2 < n) :
    minorDel1 (leadingSubmatrix A ⟨p.1 + 2, hp⟩)
        (Fin.last (p.1 + 2)) ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 2)⟩ *
      minorDel2 (leadingSubmatrix A ⟨p.1 + 2, hp⟩)
        (Fin.last (p.1 + 1)) (Fin.last (p.1 + 2))
        (Fin.last (p.1 + 1)) (Fin.last (p.1 + 2)) =
    minorDel2 (leadingSubmatrix A ⟨p.1 + 2, hp⟩)
        (Fin.last (p.1 + 1)) (Fin.last (p.1 + 2))
        ⟨p.1, Nat.lt_succ_of_le (Nat.le_succ _)⟩ (Fin.last (p.1 + 2)) *
      minorDel1 (leadingSubmatrix A ⟨p.1 + 2, hp⟩)
        (Fin.last (p.1 + 2)) ⟨p.1 + 1, Nat.lt_succ_of_le (Nat.le_succ _)⟩ -
    minorDel2 (leadingSubmatrix A ⟨p.1 + 2, hp⟩)
        (Fin.last (p.1 + 1)) (Fin.last (p.1 + 2))
        ⟨p.1, Nat.lt_succ_of_le (Nat.le_succ _)⟩
        ⟨p.1 + 1, Nat.lt_succ_of_le (Nat.le_succ _)⟩ *
      minorDel1 (leadingSubmatrix A ⟨p.1 + 2, hp⟩)
        (Fin.last (p.1 + 2)) (Fin.last (p.1 + 2)) := by
  rw [minorDel1_p2_p2_eq A p hp, minorDel1_p2_p1_eq A p hp,
    minorDel2_p1p2_p1p2_eq A p hp, minorDel2_p1p2_pp2_eq A p hp,
    minorDel2_p1p2_pp1_eq A p hp]
  have h := auric_case_k_eq_two_ratio A hA p hp
  rw [minorDel1_p2_p2_eq A p hp] at h
  have hD0 : leadingDet A p ≠ 0 := hA p
  have hD1 : leadingDet A ⟨p.1 + 1, by omega⟩ ≠ 0 := hA ⟨p.1 + 1, by omega⟩
  have hmul := congr_arg (· * (leadingDet A p * leadingDet A ⟨p.1 + 1, by omega⟩)) h
  dsimp only at hmul
  field_simp [hD0, hD1] at hmul
  linear_combination hmul

/-- **Application for `k = 2` (`2 × 2` determinant form, Auric 1902, p. 179)**:
`D_{p+2}^{p+2}(a_{p+2}^p) * D_{p+2}^{p+2}(a_{p+1}^{p+1} a_{p+2}^{p+2}) =`
`det !![D_{p+2}^{p+2}(a_{p+1}^p a_{p+2}^{p+2}), D_{p+2}^{p+2}(a_{p+1}^p a_{p+2}^{p+1});`
`       D_{p+2}^{p+2}(a_{p+2}^{p+2}),           D_{p+2}^{p+2}(a_{p+2}^{p+1})]`. -/
theorem auric_case_k_eq_two_det (A : Matrix (Fin n) (Fin n) K)
    (hA : AllLeadingDetsNeZero A) (p : Fin n) (hp : p.1 + 2 < n) :
    minorDel1 (leadingSubmatrix A ⟨p.1 + 2, hp⟩)
        (Fin.last (p.1 + 2)) ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 2)⟩ *
      minorDel2 (leadingSubmatrix A ⟨p.1 + 2, hp⟩)
        (Fin.last (p.1 + 1)) (Fin.last (p.1 + 2))
        (Fin.last (p.1 + 1)) (Fin.last (p.1 + 2)) =
    (!![minorDel2 (leadingSubmatrix A ⟨p.1 + 2, hp⟩) (Fin.last (p.1 + 1)) (Fin.last (p.1 + 2))
            ⟨p.1, Nat.lt_succ_of_le (Nat.le_succ _)⟩ (Fin.last (p.1 + 2)),
        minorDel2 (leadingSubmatrix A ⟨p.1 + 2, hp⟩) (Fin.last (p.1 + 1)) (Fin.last (p.1 + 2))
            ⟨p.1, Nat.lt_succ_of_le (Nat.le_succ _)⟩
            ⟨p.1 + 1, Nat.lt_succ_of_le (Nat.le_succ _)⟩;
        minorDel1 (leadingSubmatrix A ⟨p.1 + 2, hp⟩) (Fin.last (p.1 + 2)) (Fin.last (p.1 + 2)),
        minorDel1 (leadingSubmatrix A ⟨p.1 + 2, hp⟩) (Fin.last (p.1 + 2))
            ⟨p.1 + 1, Nat.lt_succ_of_le (Nat.le_succ _)⟩]).det := by
  rw [Matrix.det_fin_two]
  simpa only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] using auric_case_k_eq_two_minors A hA p hp

end ApplicationCaseTwo

section NonVacuity

/-- Concrete non-vacuity witness: a non-triangular `3 × 3` rational matrix with all leading
principal minors equal to `1 ≠ 0`, satisfying `AllLeadingDetsNeZero` with nontrivial
off-diagonal entries. -/
@[expose] def witnessMatrix : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 2, 3; 1, 3, 5; 2, 4, 7]

/-- Non-vacuity theorem: `witnessMatrix` satisfies `AllLeadingDetsNeZero`, and its
`k = 2` minor ratio `D_3^3(a_3^1) / D_3^3(a_3^3)` equals `1`. -/
theorem witnessMatrix_nonvacuous :
    AllLeadingDetsNeZero witnessMatrix ∧
    minorDel1 (leadingSubmatrix witnessMatrix ⟨2, by omega⟩) (Fin.last 2) ⟨0, by omega⟩ /
      minorDel1 (leadingSubmatrix witnessMatrix ⟨2, by omega⟩) (Fin.last 2) (Fin.last 2) = 1 := by
  constructor
  · intro q
    fin_cases q
    · simp [leadingDet, leadingSubmatrix, witnessMatrix]
    · simp [leadingDet, leadingSubmatrix, witnessMatrix, Matrix.det_fin_two]
      norm_num
    · simp [leadingDet, leadingSubmatrix, witnessMatrix, Matrix.det_fin_three]
      norm_num
  · simp [minorDel1, leadingSubmatrix, witnessMatrix, Matrix.det_fin_two, Fin.succAbove]
    norm_num

/-- Non-collapse evaluation witness: `theta`, `auricT`, and `thetaRhs` take nontrivial nonzero
values on `witnessMatrix` (showing none of the ratios or composition sums collapse to `0`). -/
theorem witnessMatrix_nonzero_evaluations :
    theta witnessMatrix 0 1 = 2 ∧
    theta witnessMatrix 0 2 = 3 ∧
    theta witnessMatrix 1 2 = 2 ∧
    auricT witnessMatrix 0 1 = -2 ∧
    auricT witnessMatrix 0 2 = 1 ∧
    thetaRhs witnessMatrix (witnessMatrix *ᵥ ![1, 2, 3]) 0 = 14 := by
  have ht01 : theta witnessMatrix 0 1 = 2 := by
    simp [theta, replacedColDet, replacedColSubmatrix, leadingDet, leadingSubmatrix, witnessMatrix]
  have ht02 : theta witnessMatrix 0 2 = 3 := by
    simp [theta, replacedColDet, replacedColSubmatrix, leadingDet, leadingSubmatrix, witnessMatrix]
  have ht12 : theta witnessMatrix 1 2 = 2 := by
    simp [theta, replacedColDet, replacedColSubmatrix, leadingDet, leadingSubmatrix, witnessMatrix,
      Matrix.det_fin_two]
    norm_num
  have hT01 : auricT witnessMatrix 0 1 = -2 := by
    have h := auricT_eq_compAlternatingSum witnessMatrix 0 1 (by decide)
    change auricT witnessMatrix 0 1 =
      compAlternatingSum (extendMat (thetaMatrix witnessMatrix)) 0 1 at h
    rw [h, compAlternatingSum_one]
    simp [extendMat, thetaMatrix, ht01]
  have hT02 : auricT witnessMatrix 0 2 = 1 := by
    have h := auricT_eq_compAlternatingSum witnessMatrix 0 2 (by decide)
    change auricT witnessMatrix 0 2 =
      compAlternatingSum (extendMat (thetaMatrix witnessMatrix)) 0 2 at h
    rw [h, compAlternatingSum_two]
    simp [extendMat, thetaMatrix, ht01, ht02, ht12]
    norm_num
  have hrhs0 : thetaRhs witnessMatrix (witnessMatrix *ᵥ ![1, 2, 3]) 0 = 14 := by
    simp [thetaRhs, rhsDet, rhsSubmatrix, leadingDet, leadingSubmatrix, witnessMatrix,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    norm_num
  exact ⟨ht01, ht02, ht12, hT01, hT02, hrhs0⟩

/-- Counterexample to the literal sign printed in Auric (1902, pp. 178–179) for odd `k`:
on `witnessMatrix` (which satisfies `AllLeadingDetsNeZero`), at `p = 0, k = 1`, the unsigned
minor-ratio display `T_p^{p+k} = D_{p+k}^{p+k}(a_{p+k}^p) / D_{p+k}^{p+k}(a_{p+k}^{p+k})`
(p. 178) gives `-2 = 2`, and the `(-1)^ν` display on p. 179 gives `2 = -2`. The sharp formulas
in `auricT_eq_minor_ratio` and `auric_general_determinant_identity` include the missing
cofactor factor `(-1)^k`. -/
theorem auric_p178_p179_sign_discrepancy_counterexample :
    AllLeadingDetsNeZero witnessMatrix ∧
    auricT witnessMatrix 0 ⟨0 + 1, by omega⟩ ≠
      minorDel1 (leadingSubmatrix witnessMatrix ⟨0 + 1, by omega⟩)
          (Fin.last (0 + 1)) ⟨0, by omega⟩ /
        minorDel1 (leadingSubmatrix witnessMatrix ⟨0 + 1, by omega⟩)
          (Fin.last (0 + 1)) (Fin.last (0 + 1)) ∧
    minorDel1 (leadingSubmatrix witnessMatrix ⟨0 + 1, by omega⟩)
          (Fin.last (0 + 1)) ⟨0, by omega⟩ /
        minorDel1 (leadingSubmatrix witnessMatrix ⟨0 + 1, by omega⟩)
          (Fin.last (0 + 1)) (Fin.last (0 + 1)) ≠
      compAlternatingSum (extendMat (thetaMatrix witnessMatrix)) 0 1 := by
  have hT01 : auricT witnessMatrix 0 ⟨0 + 1, by omega⟩ = -2 :=
    witnessMatrix_nonzero_evaluations.2.2.2.1
  have hratio :
      minorDel1 (leadingSubmatrix witnessMatrix ⟨0 + 1, by omega⟩)
          (Fin.last (0 + 1)) ⟨0, by omega⟩ /
        minorDel1 (leadingSubmatrix witnessMatrix ⟨0 + 1, by omega⟩)
          (Fin.last (0 + 1)) (Fin.last (0 + 1)) = 2 := by
    simp [minorDel1, leadingSubmatrix, witnessMatrix, Fin.succAbove]
  have hcomp : compAlternatingSum (extendMat (thetaMatrix witnessMatrix)) 0 1 = -2 := by
    rw [compAlternatingSum_one]
    simp [extendMat, thetaMatrix, witnessMatrix_nonzero_evaluations.1]
  refine ⟨witnessMatrix_nonvacuous.1, ?_, ?_⟩
  · rw [hT01, hratio]
    norm_num
  · rw [hratio, hcomp]
    norm_num

/-- Counterexample to the literal subscript `x_p` printed in the second display under
*"On a de même"* in Auric (1902, p. 179): on `witnessMatrix` with `x = ![1, 2, 3]` and
`b = witnessMatrix *ᵥ x`, `θ_1^0 = 14 ≠ 6 = ∑_k θ_1^{1+k} x_1`. The intended formula has
`x_{p+k}`, as proved in `thetaRhs_eq_sum`. -/
theorem auric_p179_rhs_index_misprint_counterexample :
    let x : Fin 3 → ℚ := ![1, 2, 3]
    let b : Fin 3 → ℚ := witnessMatrix *ᵥ x
    AllLeadingDetsNeZero witnessMatrix ∧
    witnessMatrix *ᵥ x = b ∧
    thetaRhs witnessMatrix b 0 ≠ ∑ k : Fin 3, theta witnessMatrix 0 k * x 0 := by
  intro x b
  refine ⟨witnessMatrix_nonvacuous.1, rfl, ?_⟩
  have hrhs0 : thetaRhs witnessMatrix b 0 = 14 := witnessMatrix_nonzero_evaluations.2.2.2.2.2
  have ht00 : theta witnessMatrix 0 0 = 1 := by
    simp [theta, replacedColDet_self, leadingDet, leadingSubmatrix, witnessMatrix]
  have ht01 : theta witnessMatrix 0 1 = 2 := witnessMatrix_nonzero_evaluations.1
  have ht02 : theta witnessMatrix 0 2 = 3 := witnessMatrix_nonzero_evaluations.2.1
  have hsum : (∑ k : Fin 3, theta witnessMatrix 0 k * x 0) = 6 := by
    rw [Fin.sum_univ_three, ht00, ht01, ht02]
    norm_num [x]
  rw [hrhs0, hsum]
  norm_num

/-- Sharpness of `AllLeadingDetsNeZero`: the invertible matrix `!![0, 1, 1; 1, 0, 1; 0, 0, 1]`
has `det = -1 ≠ 0` and `leadingDet A 0 = 0`, and violates the conclusion of
`auric_general_determinant_identity` at `p = 0, k = 2` (`-1 ≠ 0`). -/
theorem allLeadingDetsNeZero_sharpness :
    let A : Matrix (Fin 3) (Fin 3) ℚ := !![0, 1, 1; 1, 0, 1; 0, 0, 1]
    A.det ≠ 0 ∧
    ¬ AllLeadingDetsNeZero A ∧
    minorDel1 (leadingSubmatrix A ⟨0 + 2, by omega⟩) (Fin.last (0 + 2)) ⟨0, by omega⟩ /
      minorDel1 (leadingSubmatrix A ⟨0 + 2, by omega⟩) (Fin.last (0 + 2)) (Fin.last (0 + 2)) ≠
      ((compositions 2).map fun l =>
        (-1 : ℚ) ^ (2 + l.length) * chainProd (extendMat (thetaMatrix A)) 0 l).sum := by
  intro A
  have hdet : A.det = -1 := by
    simp [A, Matrix.det_fin_three]
  have h0 : leadingDet A 0 = 0 := by
    simp [leadingDet, leadingSubmatrix, A]
  have hlhs :
      minorDel1 (leadingSubmatrix A ⟨0 + 2, by omega⟩) (Fin.last (0 + 2)) ⟨0, by omega⟩ /
        minorDel1 (leadingSubmatrix A ⟨0 + 2, by omega⟩)
          (Fin.last (0 + 2)) (Fin.last (0 + 2)) = -1 := by
    simp [minorDel1, leadingSubmatrix, A, Matrix.det_fin_two, Fin.succAbove]
  have hrhs :
      ((compositions 2).map fun l =>
        (-1 : ℚ) ^ (2 + l.length) * chainProd (extendMat (thetaMatrix A)) 0 l).sum = 0 := by
    have h2 : compositions 2 = [[1, 1], [2]] := by
      simp [compositions, List.range_succ]
    have ht01 : theta A 0 1 = 0 := by
      simp [theta, h0]
    have ht02 : theta A 0 2 = 0 := by
      simp [theta, h0]
    rw [h2]
    simp [chainProd, extendMat, thetaMatrix, ht01, ht02]
  refine ⟨?_, ?_, ?_⟩
  · rw [hdet]; norm_num
  · intro hA
    exact hA 0 h0
  · rw [hlhs, hrhs]
    norm_num

end NonVacuity

end Papers.auric_propriete_determinants_1902
