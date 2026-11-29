module

public import C124RepresentedState

@[expose] public section

noncomputable section
open scoped BigOperators CStarAlgebra ComplexOrder InnerProductSpace
open ContinuousLinearMap

namespace C124Represented
variable {D E F I H H0 G : Type*} [Fintype D] [DecidableEq D]
  [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
  [Fintype I] [DecidableEq I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- The full original blank/controller/output formula, on unrestricted ancillary G. -/
def originalCP (blank : H →ₗᵢ[ℂ] G) (U : G →L[ℂ] G)
    (out : CStarMatrix I I ℂ →⋆ₐ[ℂ] (G →L[ℂ] G)) :
    CStarMatrix I I ℂ →CP (H →L[ℂ] H) where
  toLinearMap :=
    { toFun x := (U ∘L blank.toContinuousLinearMap).adjoint ∘L out x ∘L
        (U ∘L blank.toContinuousLinearMap)
      map_add' x y := by simp only [map_add, comp_add, add_comp]
      map_smul' r x := by simp only [map_smul, comp_smul, smul_comp, RingHom.id_apply] }
  map_cstarMatrix_nonneg' k N hN := by
    have h := C124Compression.compression_amplification_nonneg
      (U ∘L blank.toContinuousLinearMap) (N.map out)
      ((CompletelyPositiveMapClass.toCompletelyPositiveLinearMap out).map_cstarMatrix_nonneg N hN)
    convert h using 1
    apply CStarMatrix.ext
    intro i j
    rfl

theorem originalCP_formula (blank : H →ₗᵢ[ℂ] G) (U : G →L[ℂ] G) (out)
    (x : CStarMatrix I I ℂ) :
    originalCP blank U out x = blank.toContinuousLinearMap.adjoint ∘L U.adjoint ∘L
      out x ∘L U ∘L blank.toContinuousLinearMap := by
  change (U ∘L blank.toContinuousLinearMap).adjoint ∘L out x ∘L
    (U ∘L blank.toContinuousLinearMap) = _
  simp only [adjoint_comp, comp_assoc]

theorem originalCP_one (blank : H →ₗᵢ[ℂ] G) (U : G →L[ℂ] G)
    (out : CStarMatrix I I ℂ →⋆ₐ[ℂ] (G →L[ℂ] G))
    (hU : U.adjoint ∘L U = 1) : originalCP blank U out 1 = 1 := by
  rw [originalCP_formula, map_one]
  have hb : blank.toContinuousLinearMap.adjoint ∘L blank.toContinuousLinearMap = 1 :=
    (ContinuousLinearMap.isometry_iff_adjoint_comp_self _).mp blank.isometry
  simp only [one_def, id_comp, ← comp_assoc]
  have hU' : U.adjoint ∘L U = ContinuousLinearMap.id ℂ G := hU
  simp only [comp_assoc, hU', id_comp, hb]
  rfl

theorem localBlocks_compressed (X : Columns D H) (b : H0 →L[ℂ] H)
    (R : StarSubalgebra ℂ (H0 →L[ℂ] H0)) [IsClosed (R : Set (H0 →L[ℂ] H0))]
    (Φ : CStarMatrix I I ℂ →CP (H →L[ℂ] H))
    (hR : C124Compression.EntryRange R (synthesis (columnsAtBase X b)) Φ) (x) :
    localBlocks X b (Φ x) =
      (C124Compression.compressedLinear R (synthesis (columnsAtBase X b)) Φ hR x).map R.subtype := by
  apply CStarMatrix.ext
  intro a r
  change _ = (C124Compression.compressedLinear R _ Φ hR x a r : H0 →L[ℂ] H0)
  rw [C124Compression.compressedLinear_entry, synthesis_inj, synthesis_inj]
  rfl

/-- Scalar test matrices times the literal residual observable, represented on original H. -/
def testMatrix (KA : CStarMatrix D D ℂ) (KB : CStarMatrix E E ℂ)
    (KC : CStarMatrix F F ℂ) (S : H0 →L[ℂ] H0) :
    CStarMatrix (D × E × F) (D × E × F) (H0 →L[ℂ] H0) :=
  CStarMatrix.ofMatrix fun p q => (KA p.1 q.1 * KB p.2.1 q.2.1 * KC p.2.2 q.2.2) • S

theorem testMatrix_density (σ : CStarMatrix D D ℂ) (τ : CStarMatrix E E ℂ)
    (υ : CStarMatrix F F ℂ) (KA : CStarMatrix D D ℂ) (KB : CStarMatrix E E ℂ)
    (KC : CStarMatrix F F ℂ) (S : H0 →L[ℂ] H0) :
    C124Density.densityLinear (C124Density.productDensity σ τ υ) (testMatrix KA KB KC S) =
      ((∑ a, ∑ b, σ b a * KA a b) * (∑ a, ∑ b, τ b a * KB a b) *
        (∑ a, ∑ b, υ b a * KC a b)) • S := by
  change C124Density.densityLinear (C124Density.productDensity σ τ υ) (testMatrix KA KB KC S) =
    (C124Density.densityLinear σ KA * C124Density.densityLinear τ KB *
      C124Density.densityLinear υ KC) • S
  rw [← C124Density.product_output_identity σ τ υ KA KB KC]
  simp only [C124Density.densityLinear, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.sum_smul, C124Density.liftABC_entries, smul_eq_mul]
  change (∑ p, ∑ q, C124Density.productDensity σ τ υ q p •
    ((KA p.1 q.1 * KB p.2.1 q.2.1 * KC p.2.2 q.2.2) • S)) = _
  simp only [smul_smul, Finset.sum_smul]

theorem Corner.productState_test (s : Corner D E F H H0)
    (σ : CStarMatrix D D ℂ) (τ : CStarMatrix E E ℂ) (υ : CStarMatrix F F ℂ)
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hυ : 0 ≤ υ)
    (ζ : (H0 →L[ℂ] H0) →P[ℂ] ℂ)
    (KA : CStarMatrix D D ℂ) (KB : CStarMatrix E E ℂ) (KC : CStarMatrix F F ℂ)
    (S : H0 →L[ℂ] H0) :
    s.productState σ τ υ hσ hτ hυ ζ (s.represent (testMatrix KA KB KC S)) =
      (∑ a, ∑ b, σ b a * KA a b) * (∑ a, ∑ b, τ b a * KB a b) *
        (∑ a, ∑ b, υ b a * KC a b) * ζ S := by
  change s.state _ _ ζ _ = _
  rw [s.state_represent, testMatrix_density, map_smul, smul_eq_mul]

end C124Represented
