module

public import C124ColumnSlice
public import C124UCPRealization

@[expose] public section

noncomputable section
open scoped BigOperators CStarAlgebra ComplexOrder
attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus

namespace C124Density

variable {D K : Type*} [Fintype D] [DecidableEq D] [Fintype K] [DecidableEq K]
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Literal trace pairing; the reversed density indices are intentional. -/
def densityLinear (σ : CStarMatrix D D ℂ) : CStarMatrix D D A →ₗ[ℂ] A where
  toFun M := ∑ a, ∑ b, σ b a • M a b
  map_add' M N := by
    simp [CStarMatrix.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' r M := by
    simp [CStarMatrix.smul_apply, Finset.smul_sum, smul_smul, mul_comm]

local instance densityCFC :
    NonUnitalContinuousFunctionalCalculus ℝ (CStarMatrix D D ℂ) IsSelfAdjoint :=
  IsSelfAdjoint.instNonUnitalContinuousFunctionalCalculus

local instance densityNonnegSpectrum : NonnegSpectrumClass ℝ (CStarMatrix D D ℂ) :=
  CStarAlgebra.instNonnegSpectrumClass'

def densityFactor (σ : CStarMatrix D D ℂ) (hσ : 0 ≤ σ) : CStarMatrix D D ℂ :=
  Classical.choose (CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hσ)

theorem densityFactor_gram (σ : CStarMatrix D D ℂ) (hσ : 0 ≤ σ) :
    densityFactor σ hσ * star (densityFactor σ hσ) = σ :=
  (Classical.choose_spec (CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hσ)).symm

theorem scalar_column (B : CStarMatrix D D ℂ) (k : D) (M : CStarMatrix D D A) :
    C124Slice.columnForm (fun a => B a k • (1 : A)) M =
      ∑ a, ∑ b, (B b k * star (B a k)) • M a b := by
  simp [C124Slice.columnForm, star_smul, smul_mul_assoc, mul_smul_comm,
    smul_smul, mul_comm]

theorem density_gram_columns (B : CStarMatrix D D ℂ) (M : CStarMatrix D D A) :
    densityLinear (B * star B) M =
      ∑ k, C124Slice.columnForm (fun a => B a k • (1 : A)) M := by
  simp only [densityLinear, LinearMap.coe_mk, AddHom.coe_mk,
    CStarMatrix.mul_apply, CStarMatrix.star_apply, Finset.sum_smul]
  simp_rw [scalar_column]
  calc
    _ = ∑ a, ∑ k, ∑ b, (B b k * star (B a k)) • M a b := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_comm

/-- Every finite amplification is a sum of genuine column compressions. -/
theorem density_amplification_nonneg (σ : CStarMatrix D D ℂ) (hσ : 0 ≤ σ)
    (N : CStarMatrix K K (CStarMatrix D D A)) (hN : 0 ≤ N) :
    0 ≤ N.map (densityLinear σ) := by
  let B := densityFactor σ hσ
  have heq : N.map (densityLinear σ) =
      ∑ k, N.map (C124Slice.columnLinear (fun a => B a k • (1 : A))) := by
    apply CStarMatrix.ext
    intro i j
    rw [C124UCP.cstar_sum_apply]
    simp only [CStarMatrix.map_apply]
    rw [← densityFactor_gram σ hσ]
    exact density_gram_columns B (N i j)
  rw [heq]
  exact Finset.sum_nonneg fun k hk =>
    C124Slice.column_amplification_nonneg (fun a => B a k • (1 : A)) N hN

def densityCP (σ : CStarMatrix D D ℂ) (hσ : 0 ≤ σ) : CStarMatrix D D A →CP A where
  toLinearMap := densityLinear σ
  map_cstarMatrix_nonneg' k N hN := density_amplification_nonneg σ hσ N hN

theorem density_one (σ : CStarMatrix D D ℂ) (hσ : 0 ≤ σ)
    (htrace : (∑ a, σ a a) = 1) : densityCP (A := A) σ hσ 1 = 1 := by
  change (∑ a, ∑ b, σ b a • (1 : CStarMatrix D D A) a b) = 1
  have hsum (a : D) : (∑ b, σ b a • (1 : CStarMatrix D D A) a b) = σ a a • (1 : A) := by
    rw [Finset.sum_eq_single a]
    · simp [CStarMatrix.one_apply]
    · intro b hb hba
      simp [CStarMatrix.one_apply, Ne.symm hba]
    · simp
  simp_rw [hsum]
  rw [← Finset.sum_smul, htrace, one_smul]

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Composition is proved from the two actual amplification properties. -/
def averagedCP (σ : CStarMatrix D D ℂ) (hσ : 0 ≤ σ)
    (Φ : CStarMatrix I I ℂ →CP CStarMatrix D D A) : CStarMatrix I I ℂ →CP A where
  toLinearMap := (densityLinear σ).comp Φ.toLinearMap
  map_cstarMatrix_nonneg' k N hN := by
    have h := density_amplification_nonneg σ hσ (N.map Φ)
      (Φ.map_cstarMatrix_nonneg N hN)
    convert h using 1
    apply CStarMatrix.ext
    intro i j
    rfl

theorem averaged_one (σ : CStarMatrix D D ℂ) (hσ : 0 ≤ σ)
    (htrace : (∑ a, σ a a) = 1)
    (Φ : CStarMatrix I I ℂ →CP CStarMatrix D D A) (hΦ : Φ 1 = 1) :
    averagedCP σ hσ Φ 1 = 1 := by
  change densityCP σ hσ (Φ 1) = 1
  rw [hΦ]
  exact density_one σ hσ htrace

section SameResidual
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (R : StarSubalgebra ℂ (H →L[ℂ] H)) [IsClosed (R : Set (H →L[ℂ] H))]
local instance residualOrder : PartialOrder R := CStarAlgebra.spectralOrder R
local instance residualStarOrder : StarOrderedRing R := CStarAlgebra.spectralOrderedRing R

/-- The derived density average has an actual finite unitary in the SAME R. -/
theorem density_same_R_realization (i₀ : I) (σ : CStarMatrix D D ℂ) (hσ : 0 ≤ σ)
    (htrace : (∑ a, σ a a) = 1)
    (Φ : CStarMatrix I I ℂ →CP CStarMatrix D D R) (hΦ : Φ 1 = 1) :
    ∃ U : C124.Core (I × Option I) H →L[ℂ] C124.Core (I × Option I) H,
      (U.adjoint ∘L U = ContinuousLinearMap.id ℂ _ ∧
        U ∘L U.adjoint = ContinuousLinearMap.id ℂ _) ∧
      (∀ a z, (C124.coreInj a).adjoint ∘L U ∘L C124.coreInj z ∈ R) ∧
      (∀ i j, (C124.coreInj (i₀,none)).adjoint ∘L U.adjoint ∘L
        C124.outputMatrixUnit i j ∘L U ∘L C124.coreInj (i₀,none) =
          ((∑ a, ∑ b, σ b a • Φ (C124UCP.matrixUnit i j) a b : R) : H →L[ℂ] H)) := by
  exact C124UCP.actual_ucp_finite_output_realization R i₀ (averagedCP σ hσ Φ)
    (averaged_one σ hσ htrace Φ hΦ)
end SameResidual

end C124Density
