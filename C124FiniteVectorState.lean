module

public import C124OriginalStateInterface
import Mathlib.Topology.Algebra.Monoid

@[expose] public section

noncomputable section
open scoped BigOperators CStarAlgebra ComplexOrder InnerProductSpace
open ContinuousLinearMap

namespace C124Represented
variable {D E F L H H0 : Type*} [Fintype D] [DecidableEq D]
  [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] [Fintype L]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]

def vectorCLM (η : L → H0) : (H0 →L[ℂ] H0) →L[ℂ] ℂ :=
  ∑ l, (innerSL ℂ (η l)).comp (ContinuousLinearMap.apply ℂ H0 (η l))

@[simp] theorem vectorCLM_formula (η : L → H0) (T : H0 →L[ℂ] H0) :
    vectorCLM η T = ∑ l, ⟪η l, T (η l)⟫_ℂ := by simp [vectorCLM]

/-- A genuine finite vector mixture on arbitrary complete H0. No normal-state API is assumed. -/
def vectorState (η : L → H0) : (H0 →L[ℂ] H0) →P[ℂ] ℂ where
  toContinuousLinearMap := vectorCLM η
  monotone' := (monotone_iff_map_nonneg (vectorCLM η)).mpr (fun T hT => by
    rw [vectorCLM_formula]
    exact Finset.sum_nonneg (fun l _ =>
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).inner_nonneg_right (η l)))

@[simp] theorem vectorState_formula (η : L → H0) (T : H0 →L[ℂ] H0) :
    vectorState η T = ∑ l, ⟪η l, T (η l)⟫_ℂ := vectorCLM_formula η T

theorem vectorState_one (η : L → H0) (hη : ∑ l, ‖η l‖^2 = 1) :
    vectorState η 1 = 1 := by
  rw [vectorState_formula]
  change (∑ l, ⟪η l, η l⟫_ℂ) = 1
  simp only [inner_self_eq_norm_sq_to_K]
  calc
    _ = ∑ l, ((‖η l‖^2 : ℝ) : ℂ) := by
      apply Finset.sum_congr rfl
      intro l _
      convert (Complex.ofReal_pow ‖η l‖ 2).symm using 1 <;> rfl
    _ = ((∑ l, ‖η l‖^2 : ℝ) : ℂ) := (Complex.ofReal_sum _ _).symm
    _ = 1 := by rw [hη]; rfl

/-- The GLOBAL vectors live on the original H, with no finite-dimensional assumption on H or H0. -/
def Corner.globalVector (s : Corner D E F H H0)
    (B : CStarMatrix (D × E × F) (D × E × F) ℂ) (η : L → H0)
    (k : D × E × F) (l : L) : H := ∑ p, B p k • s.W p (η l)

theorem Corner.globalVector_expansion (s : Corner D E F H H0)
    (B : CStarMatrix (D × E × F) (D × E × F) ℂ) (η : L → H0)
    (T : H →L[ℂ] H) :
    (∑ k, ∑ l, ⟪s.globalVector B η k l, T (s.globalVector B η k l)⟫_ℂ) =
      s.stateCLM (B * star B) (vectorState η) T := by
  simp only [Corner.globalVector, map_sum, map_smul, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, Finset.mul_sum]
  rw [C124Slice.sum_rotate4, Finset.sum_comm]
  rw [s.stateCLM_formula]
  simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, vectorState_formula,
    comp_apply, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [adjoint_inner_right]
  simp only [RCLike.star_def]
  ring

def productFactor (σ : CStarMatrix D D ℂ) (τ : CStarMatrix E E ℂ)
    (υ : CStarMatrix F F ℂ) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hυ : 0 ≤ υ) :
    CStarMatrix (D × E × F) (D × E × F) ℂ :=
  C124Density.tensorDensity (C124Density.densityFactor σ hσ)
    (C124Density.tensorDensity (C124Density.densityFactor τ hτ) (C124Density.densityFactor υ hυ))

theorem productFactor_gram (σ : CStarMatrix D D ℂ) (τ : CStarMatrix E E ℂ)
    (υ : CStarMatrix F F ℂ) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hυ : 0 ≤ υ) :
    productFactor σ τ υ hσ hτ hυ * star (productFactor σ τ υ hσ hτ hυ) =
      C124Density.productDensity σ τ υ := by
  simp only [productFactor, C124Density.productDensity,
    ← C124Density.tensorDensity_gram, C124Density.densityFactor_gram]

theorem Corner.productState_globalVector (s : Corner D E F H H0)
    (σ : CStarMatrix D D ℂ) (τ : CStarMatrix E E ℂ) (υ : CStarMatrix F F ℂ)
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hυ : 0 ≤ υ) (η : L → H0) (T : H →L[ℂ] H) :
    s.productState σ τ υ hσ hτ hυ (vectorState η) T =
      ∑ k, ∑ l, ⟪s.globalVector (productFactor σ τ υ hσ hτ hυ) η k l,
        T (s.globalVector (productFactor σ τ υ hσ hτ hυ) η k l)⟫_ℂ := by
  rw [s.globalVector_expansion, productFactor_gram]
  rfl

theorem Corner.globalVector_normalized (s : Corner D E F H H0)
    (σ : CStarMatrix D D ℂ) (τ : CStarMatrix E E ℂ) (υ : CStarMatrix F F ℂ)
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hυ : 0 ≤ υ)
    (htrσ : (∑ a, σ a a) = 1) (htrτ : (∑ b, τ b b) = 1) (htrυ : (∑ c, υ c c) = 1)
    (η : L → H0) (hη : ∑ l, ‖η l‖^2 = 1) :
    ∑ k, ∑ l, ‖s.globalVector (productFactor σ τ υ hσ hτ hυ) η k l‖^2 = 1 := by
  have h := s.productState_one σ τ υ hσ hτ hυ htrσ htrτ htrυ
    (vectorState η) (vectorState_one η hη)
  rw [s.productState_globalVector] at h
  have hr := congrArg Complex.re h
  change (∑ k, ∑ l, ⟪s.globalVector (productFactor σ τ υ hσ hτ hυ) η k l,
    s.globalVector (productFactor σ τ υ hσ hτ hυ) η k l⟫_ℂ).re = 1 at hr
  calc
    _ = ∑ k, ∑ l, (⟪s.globalVector (productFactor σ τ υ hσ hτ hυ) η k l,
        s.globalVector (productFactor σ τ υ hσ hτ hυ) η k l⟫_ℂ).re := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      convert norm_sq_eq_re_inner (𝕜 := ℂ)
        (s.globalVector (productFactor σ τ υ hσ hτ hυ) η k l) using 1 <;> rfl
    _ = 1 := by simpa only [Complex.re_sum] using hr

/-- Precise WOT certificate for this finite vector subclass; no claim for all normal states. -/
theorem Corner.productState_WOT (s : Corner D E F H H0)
    (σ : CStarMatrix D D ℂ) (τ : CStarMatrix E E ℂ) (υ : CStarMatrix F F ℂ)
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hυ : 0 ≤ υ) (η : L → H0) :
    Continuous (fun T : H →WOT[ℂ] H =>
      s.productState σ τ υ hσ hτ hυ (vectorState η) (ContinuousLinearMapWOT.toCLM T)) := by
  simp_rw [s.productState_globalVector]
  apply continuous_finsetSum
  intro k _
  apply continuous_finsetSum
  intro l _
  exact ContinuousLinearMapWOT.continuous_inner_apply continuous_id _ _

end C124Represented
