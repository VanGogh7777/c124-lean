module

public import C124FiniteOutput
public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

@[expose] public section

noncomputable section
open scoped BigOperators CStarAlgebra ComplexOrder
attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus

namespace C124UCP

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The actual complex output matrix units, with their original index orientation. -/
def matrixUnit (i j : I) : CStarMatrix I I ℂ :=
  CStarMatrix.ofMatrix (fun p q => if p = i ∧ q = j then 1 else 0)

theorem matrixUnit_star (i j : I) : star (matrixUnit i j) = matrixUnit j i := by
  apply CStarMatrix.ext
  intro p q
  rw [CStarMatrix.star_apply]
  change star (if q = i ∧ p = j then (1 : ℂ) else 0) =
    if p = j ∧ q = i then 1 else 0
  by_cases hp : p = j <;> by_cases hq : q = i <;>
    simp [hp, hq]

theorem matrixUnit_mul (i k j : I) : matrixUnit i k * matrixUnit k j = matrixUnit i j := by
  apply CStarMatrix.ext
  intro p q
  rw [CStarMatrix.mul_apply]
  change (∑ x, (if p = i ∧ x = k then (1 : ℂ) else 0) *
    (if x = k ∧ q = j then 1 else 0)) = if p = i ∧ q = j then 1 else 0
  by_cases hp : p = i <;> by_cases hq : q = j <;>
    simp [hp, hq]

theorem cstar_sum_apply {K B : Type*} [AddCommMonoid B]
    (s : Finset K) (f : K → CStarMatrix I I B) (i j : I) :
    (∑ k ∈ s, f k) i j = ∑ k ∈ s, f k i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert, ha, CStarMatrix.add_apply, ih]

theorem matrixUnit_diagonal_sum : (∑ i : I, matrixUnit i i) = 1 := by
  apply CStarMatrix.ext
  intro p q
  rw [cstar_sum_apply]
  change (∑ i : I, if p = i ∧ q = i then (1 : ℂ) else 0) = if p = q then 1 else 0
  by_cases h : p = q
  · subst q
    simp
  · simp [h, show ∀ i, ¬(p = i ∧ q = i) by intro i hi; exact h (hi.1.trans hi.2.symm)]

/-- A concrete Gram factor for the matrix-unit Choi input; no positivity premise. -/
def choiInputRoot (i₀ : I) : CStarMatrix I I (CStarMatrix I I ℂ) :=
  CStarMatrix.ofMatrix (fun k i => if k = i₀ then matrixUnit i₀ i else 0)

def choiInput : CStarMatrix I I (CStarMatrix I I ℂ) :=
  CStarMatrix.ofMatrix matrixUnit

theorem choiInput_gram (i₀ : I) : star (choiInputRoot i₀) * choiInputRoot i₀ = choiInput := by
  apply CStarMatrix.ext
  intro i j
  rw [CStarMatrix.mul_apply]
  change (∑ k, star (if k = i₀ then matrixUnit i₀ i else 0) *
    (if k = i₀ then matrixUnit i₀ j else 0)) = matrixUnit i j
  simp [matrixUnit_star, matrixUnit_mul]

theorem choiInput_nonneg (i₀ : I) : 0 ≤ (choiInput : CStarMatrix I I (CStarMatrix I I ℂ)) := by
  rw [← choiInput_gram i₀]
  exact star_mul_self_nonneg _

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

local instance internalMatrixCFC :
    NonUnitalContinuousFunctionalCalculus ℝ (CStarMatrix I I A) IsSelfAdjoint :=
  IsSelfAdjoint.instNonUnitalContinuousFunctionalCalculus

local instance internalMatrixNonnegSpectrum : NonnegSpectrumClass ℝ (CStarMatrix I I A) :=
  CStarAlgebra.instNonnegSpectrumClass'

/-- Positivity follows from actual CP amplification of the concrete matrix-unit input. -/
theorem actual_choi_nonneg (i₀ : I) (φ : (CStarMatrix I I ℂ) →CP A) :
    0 ≤ (choiInput.map φ : CStarMatrix I I A) :=
  φ.map_cstarMatrix_nonneg choiInput (choiInput_nonneg i₀)

/-- The factor is formed inside the codomain algebra itself, never in an ambient B(H). -/
def internalChoiFactor (i₀ : I) (φ : (CStarMatrix I I ℂ) →CP A) : CStarMatrix I I A :=
  Classical.choose (CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (actual_choi_nonneg i₀ φ))

theorem internalChoiFactor_gram (i₀ : I) (φ : (CStarMatrix I I ℂ) →CP A) :
    star (internalChoiFactor i₀ φ) * internalChoiFactor i₀ φ = choiInput.map φ :=
  (Classical.choose_spec (CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (actual_choi_nonneg i₀ φ))).symm

theorem actual_choi_coefficients (i₀ : I) (φ : (CStarMatrix I I ℂ) →CP A) (i j : I) :
    φ (matrixUnit i j) = ∑ k, star (internalChoiFactor i₀ φ k i) * internalChoiFactor i₀ φ k j := by
  have h := congrArg (fun M : CStarMatrix I I A => M i j) (internalChoiFactor_gram i₀ φ)
  simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply] at h
  change (∑ k, star (internalChoiFactor i₀ φ k i) * internalChoiFactor i₀ φ k j) =
    φ (matrixUnit i j) at h
  exact h.symm

theorem actual_ucp_normalization (i₀ : I) (φ : (CStarMatrix I I ℂ) →CP A)
    (hφ : φ 1 = 1) :
    (∑ i, ∑ k, star (internalChoiFactor i₀ φ k i) * internalChoiFactor i₀ φ k i) = 1 := by
  simp_rw [← actual_choi_coefficients i₀ φ]
  rw [← map_sum, matrixUnit_diagonal_sum, hφ]

end C124UCP
