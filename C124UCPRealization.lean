module

public import C124UCPChoi

@[expose] public section

noncomputable section
open scoped BigOperators CStarAlgebra ComplexOrder

namespace C124UCP

variable {I H : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section ConcreteResidual

variable (R : StarSubalgebra ℂ (H →L[ℂ] H)) [IsClosed (R : Set (H →L[ℂ] H))]

/-- The intrinsic positive order of the same complete residual C-star algebra. -/
local instance residualOrder : PartialOrder R := CStarAlgebra.spectralOrder R
local instance residualStarOrder : StarOrderedRing R := CStarAlgebra.spectralOrderedRing R

/-- Actual UCP maps into the same closed R have finite-unitary realization in R.
No coefficient existence, ambient factor, or Choi positivity is assumed. -/
theorem actual_ucp_finite_output_realization (i₀ : I)
    (φ : (CStarMatrix I I ℂ) →CP R) (hφ : φ 1 = 1) :
    ∃ U : C124.Core (I × Option I) H →L[ℂ] C124.Core (I × Option I) H,
      (U.adjoint ∘L U = ContinuousLinearMap.id ℂ _ ∧
        U ∘L U.adjoint = ContinuousLinearMap.id ℂ _) ∧
      (∀ a z, (C124.coreInj a).adjoint ∘L U ∘L C124.coreInj z ∈ R) ∧
      (∀ i j, (C124.coreInj (i₀,none)).adjoint ∘L U.adjoint ∘L
        C124.outputMatrixUnit i j ∘L U ∘L C124.coreInj (i₀,none) =
          (φ (matrixUnit i j) : H →L[ℂ] H)) := by
  let b : I → I → H →L[ℂ] H := fun k i => R.subtype (internalChoiFactor i₀ φ k i)
  have hbR : ∀ k i, b k i ∈ R := fun k i => (internalChoiFactor i₀ φ k i).property
  have hb : (∑ i, ∑ k, star (b k i) * b k i) = 1 := by
    have h := congrArg R.subtype (actual_ucp_normalization i₀ φ hφ)
    simpa only [map_sum, map_mul, map_star, map_one, b] using h
  have hcoeff (i j : I) :
      (φ (matrixUnit i j) : H →L[ℂ] H) = ∑ k, star (b k i) * b k j := by
    change R.subtype (φ (matrixUnit i j)) = _
    have h := congrArg R.subtype (actual_choi_coefficients i₀ φ i j)
    simpa only [map_sum, map_mul, map_star, b] using h
  obtain ⟨U, hu, hr, hc⟩ := C124.coefficient_finite_output_realization R b i₀ hbR hb
  refine ⟨U, hu, hr, fun i j => ?_⟩
  exact (hc i j).trans (hcoeff i j).symm

end ConcreteResidual
end C124UCP
