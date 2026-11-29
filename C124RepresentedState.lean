module

public import C124OriginalProduct
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
public import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
public import OperationalModel

@[expose] public section

noncomputable section
open scoped BigOperators CStarAlgebra ComplexOrder InnerProductSpace
open ContinuousLinearMap

namespace C124Represented
variable {D E F H H0 : Type*} [Fintype D] [DecidableEq D]
  [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]

theorem operatorMatrix_blockOperator (M : CStarMatrix D D (H0 →L[ℂ] H0)) :
    C124Compression.operatorMatrix (C124Block.blockOperator M) = M := by
  apply C124Block.blockOperator_injective
  rw [C124Compression.blockOperator_operatorMatrix]

theorem operatorMatrix_one : C124Compression.operatorMatrix
    (1 : C124.Core D H0 →L[ℂ] C124.Core D H0) = 1 := by
  rw [← C124Block.blockOperator_one (D := D) (H := H0), operatorMatrix_blockOperator]

@[simp] theorem sandwichMap_apply (L R : H0 →L[ℂ] H) (T : H →L[ℂ] H) :
    sandwichMap L R T = L.adjoint ∘L T ∘L R := rfl

/-- Literal finite sum of continuous vector-block functionals on the ORIGINAL B(H). -/
def Corner.stateCLM (s : Corner D E F H H0)
    (ρ : CStarMatrix (D × E × F) (D × E × F) ℂ)
    (ζ : (H0 →L[ℂ] H0) →P[ℂ] ℂ) : (H →L[ℂ] H) →L[ℂ] ℂ :=
  ∑ p, ∑ q, ρ q p • ζ.toContinuousLinearMap.comp (sandwichMap (s.W p) (s.W q))

theorem Corner.stateCLM_formula (s : Corner D E F H H0) (ρ : CStarMatrix (D × E × F) (D × E × F) ℂ) (ζ) (T : H →L[ℂ] H) :
    s.stateCLM ρ ζ T = ∑ p, ∑ q, ρ q p * ζ ((s.W p).adjoint ∘L T ∘L s.W q) := by
  simp [Corner.stateCLM, smul_eq_mul]

theorem Corner.stateCLM_compression (s : Corner D E F H H0) (ρ : CStarMatrix (D × E × F) (D × E × F) ℂ) (ζ)
    (T : H →L[ℂ] H) :
    s.stateCLM ρ ζ T = ζ (C124Density.densityLinear ρ
      (C124Compression.operatorMatrix (s.J.adjoint ∘L T ∘L s.J))) := by
  rw [s.stateCLM_formula]
  simp only [C124Density.densityLinear, LinearMap.coe_mk, AddHom.coe_mk,
    map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  congr 2
  change (s.W p).adjoint ∘L T ∘L s.W q =
    (C124.coreInj p).adjoint ∘L (s.J.adjoint ∘L T ∘L s.J) ∘L C124.coreInj q
  rw [← s.J_inj p, ← s.J_inj q]
  simp only [adjoint_comp, comp_assoc]

theorem Corner.stateCLM_nonneg (s : Corner D E F H H0) (ρ : CStarMatrix (D × E × F) (D × E × F) ℂ) (hρ : 0 ≤ ρ) (ζ)
    (T : H →L[ℂ] H) (hT : 0 ≤ T) : 0 ≤ s.stateCLM ρ ζ T := by
  rw [s.stateCLM_compression]
  apply ζ.map_nonneg
  change 0 ≤ C124Density.densityCP ρ hρ _
  apply map_nonneg
  apply (C124Block.block_nonneg_iff _).mp
  rw [C124Compression.blockOperator_operatorMatrix]
  exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
    ((ContinuousLinearMap.nonneg_iff_isPositive.mp hT).adjoint_conj s.J)

def Corner.state (s : Corner D E F H H0) (ρ : CStarMatrix (D × E × F) (D × E × F) ℂ) (hρ : 0 ≤ ρ)
    (ζ : (H0 →L[ℂ] H0) →P[ℂ] ℂ) : (H →L[ℂ] H) →P[ℂ] ℂ where
  toContinuousLinearMap := s.stateCLM ρ ζ
  monotone' := (monotone_iff_map_nonneg (s.stateCLM ρ ζ)).mpr
    (fun T hT => s.stateCLM_nonneg ρ hρ ζ T hT)

theorem Corner.state_one (s : Corner D E F H H0) (ρ : CStarMatrix (D × E × F) (D × E × F) ℂ) (hρ : 0 ≤ ρ)
    (htrace : (∑ p, ρ p p) = 1) (ζ : (H0 →L[ℂ] H0) →P[ℂ] ℂ) (hζ : ζ 1 = 1) :
    s.state ρ hρ ζ 1 = 1 := by
  change s.stateCLM ρ ζ 1 = 1
  rw [s.stateCLM_compression]
  have hc : s.J.adjoint ∘L (1 : H →L[ℂ] H) ∘L s.J = 1 := by
    simpa only [one_def, id_comp] using s.J_gram
  rw [hc, operatorMatrix_one]
  change ζ (C124Density.densityCP ρ hρ 1) = 1
  rw [C124Density.density_one ρ hρ htrace, hζ]

theorem Corner.state_norm (s : Corner D E F H H0) (ρ : CStarMatrix (D × E × F) (D × E × F) ℂ) (hρ : 0 ≤ ρ)
    (htrace : (∑ p, ρ p p) = 1) (ζ : (H0 →L[ℂ] H0) →P[ℂ] ℂ) (hζ : ζ 1 = 1) :
    ‖(s.state ρ hρ ζ).toContinuousLinearMap‖ = 1 := by
  have h := PositiveContinuousLinearMap.ofReal_opNorm_eq_map_one (s.state ρ hρ ζ)
  rw [s.state_one ρ hρ htrace ζ hζ] at h
  exact_mod_cast h

theorem Corner.state_support (s : Corner D E F H H0) (ρ : CStarMatrix (D × E × F) (D × E × F) ℂ) (hρ : 0 ≤ ρ) (ζ)
    (T : H →L[ℂ] H) :
    s.state ρ hρ ζ ((s.A.support*s.B.support*s.C.support) * T *
      (s.A.support*s.B.support*s.C.support)) = s.state ρ hρ ζ T := by
  change s.stateCLM ρ ζ _ = s.stateCLM ρ ζ _
  rw [s.stateCLM_compression, s.stateCLM_compression, ← s.J_support]
  simp only [mul_def, comp_assoc, s.J_gram, one_def, id_comp]
  simp only [← comp_assoc, s.J_gram, one_def, comp_id, id_comp]

def Corner.productState (s : Corner D E F H H0)
    (σ : CStarMatrix D D ℂ) (τ : CStarMatrix E E ℂ) (υ : CStarMatrix F F ℂ)
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hυ : 0 ≤ υ)
    (ζ : (H0 →L[ℂ] H0) →P[ℂ] ℂ) : (H →L[ℂ] H) →P[ℂ] ℂ :=
  s.state (C124Density.productDensity σ τ υ)
    (C124Density.productDensity_nonneg σ τ υ hσ hτ hυ) ζ

theorem Corner.productState_one (s : Corner D E F H H0) (σ : CStarMatrix D D ℂ) (τ : CStarMatrix E E ℂ) (υ : CStarMatrix F F ℂ)
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hυ : 0 ≤ υ)
    (htrσ : (∑ a, σ a a) = 1) (htrτ : (∑ b, τ b b) = 1) (htrυ : (∑ c, υ c c) = 1)
    (ζ : (H0 →L[ℂ] H0) →P[ℂ] ℂ) (hζ : ζ 1 = 1) :
    s.productState σ τ υ hσ hτ hυ ζ 1 = 1 :=
  s.state_one _ _ (C124Density.productDensity_trace_one σ τ υ htrσ htrτ htrυ) ζ hζ

theorem Corner.productState_pairing (s : Corner D E F H H0) (σ : CStarMatrix D D ℂ) (τ : CStarMatrix E E ℂ) (υ : CStarMatrix F F ℂ)
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hυ : 0 ≤ υ) (ζ)
    (TA TB TC : H →L[ℂ] H)
    (hAB : Local s.B TA) (hAC : Local s.C TA)
    (hBA : Local s.A TB) (hBC : Local s.C TB)
    (hCA : Local s.A TC) (hCB : Local s.B TC) :
    s.productState σ τ υ hσ hτ hυ ζ (TA*TB*TC) =
      ζ (C124Density.densityLinear σ (localBlocks s.A s.b TA) *
        C124Density.densityLinear τ (localBlocks s.B s.b TB) *
        C124Density.densityLinear υ (localBlocks s.C s.b TC)) := by
  change s.stateCLM _ ζ _ = _
  rw [s.stateCLM_compression,
    s.original_ordered_product_compression TA TB TC hAB hAC hBA hBC hCA hCB,
    operatorMatrix_blockOperator, C124Density.product_output_identity]

/-- The literal supported finite matrix observable (all finite blocks, not just scalar tests). -/
def Corner.represent (s : Corner D E F H H0)
    (M : CStarMatrix (D × E × F) (D × E × F) (H0 →L[ℂ] H0)) : H →L[ℂ] H :=
  s.J ∘L C124Block.blockOperator M ∘L s.J.adjoint

theorem Corner.represent_blocks (s : Corner D E F H H0) (M) :
    s.J.adjoint ∘L s.represent M ∘L s.J = C124Block.blockOperator M := by
  simp only [Corner.represent, comp_assoc, s.J_gram, one_def, comp_id]
  simp only [← comp_assoc, s.J_gram, one_def, id_comp]

theorem Corner.state_represent (s : Corner D E F H H0) (ρ : CStarMatrix (D × E × F) (D × E × F) ℂ) (hρ : 0 ≤ ρ) (ζ) (M) :
    s.state ρ hρ ζ (s.represent M) = ζ (C124Density.densityLinear ρ M) := by
  change s.stateCLM ρ ζ _ = _
  rw [s.stateCLM_compression, s.represent_blocks, operatorMatrix_blockOperator]

end C124Represented
