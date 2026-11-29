module

public import C124BlockRepresentation

@[expose] public section

noncomputable section
open scoped BigOperators CStarAlgebra ComplexOrder InnerProductSpace
open ContinuousLinearMap

namespace C124Compression

variable {D K I : Type*} [Fintype D] [DecidableEq D]
  [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
variable {H G F : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The actual componentwise finite amplification of a map between different Hilbert spaces. -/
def amplify (E : F →L[ℂ] G) : C124.Core K F →L[ℂ] C124.Core K G :=
  ∑ k, C124.coreInj k ∘L E ∘L (C124.coreInj k).adjoint

@[simp] theorem amplify_apply (E : F →L[ℂ] G) (x : C124.Core K F) (k : K) :
    amplify E x k = E (x k) := by
  change (PiLp.proj (𝕜 := ℂ) 2 (fun _ : K => G) k) (amplify E x) = _
  simp [amplify, PiLp.single_apply]

@[simp] theorem amplify_adjoint_apply (E : F →L[ℂ] G) (x : C124.Core K G) (k : K) :
    (amplify E).adjoint x k = E.adjoint (x k) := by
  have h : (amplify (K := K) E).adjoint = amplify E.adjoint := by
    simp only [amplify, map_sum, adjoint_comp, adjoint_adjoint, comp_assoc]
  rw [h, amplify_apply]

/-- Literal amplified compression; no multiplicativity or support invariance of E is used. -/
theorem amplification_compression (E : F →L[ℂ] G)
    (M : CStarMatrix K K (G →L[ℂ] G)) :
    C124Block.blockOperator (M.map (fun T => E.adjoint ∘L T ∘L E)) =
      (amplify E).adjoint ∘L C124Block.blockOperator M ∘L amplify E := by
  ext x k
  simp only [C124Block.blockOperator_apply, CStarMatrix.map_apply, comp_apply,
    amplify_adjoint_apply, amplify_apply, map_sum]

/-- Actual cross-Hilbert compression preserves the cone at EVERY finite amplification. -/
theorem compression_amplification_nonneg (E : F →L[ℂ] G)
    (M : CStarMatrix K K (G →L[ℂ] G)) (hM : 0 ≤ M) :
    0 ≤ M.map (fun T => E.adjoint ∘L T ∘L E) := by
  apply (C124Block.block_nonneg_iff _).mp
  rw [amplification_compression]
  exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
    ((ContinuousLinearMap.nonneg_iff_isPositive.mp
      ((C124Block.block_nonneg_iff M).mpr hM)).adjoint_conj (amplify E))

/-- Actual entries of an operator on the finite Hilbert direct sum. -/
def operatorMatrix (T : C124.Core D H →L[ℂ] C124.Core D H) :
    CStarMatrix D D (H →L[ℂ] H) :=
  CStarMatrix.ofMatrix fun a b => (C124.coreInj a).adjoint ∘L T ∘L C124.coreInj b

theorem blockOperator_operatorMatrix (T : C124.Core D H →L[ℂ] C124.Core D H) :
    C124Block.blockOperator (operatorMatrix T) = T := by
  ext x a
  rw [C124Block.blockOperator_apply]
  change (∑ b, (C124.coreInj a).adjoint (T (C124.coreInj b (x b)))) = (T x) a
  rw [← map_sum, ← map_sum, C124.sum_coreInj, C124.coreInj_adjoint_apply]

section Residual
variable (R : StarSubalgebra ℂ (H →L[ℂ] H)) [IsClosed (R : Set (H →L[ℂ] H))]
local instance residualOrder : PartialOrder R := CStarAlgebra.spectralOrder R
local instance residualStarOrder : StarOrderedRing R := CStarAlgebra.spectralOrderedRing R

/-- The precise entry-range interface. It does not assert a spatial/type-I decomposition. -/
def EntryRange (E : C124.Core D H →L[ℂ] G)
    (Φ : CStarMatrix I I ℂ →CP (G →L[ℂ] G)) : Prop :=
  ∀ x a b, (E ∘L C124.coreInj a).adjoint ∘L Φ x ∘L (E ∘L C124.coreInj b) ∈ R

/-- Entries of E* Φ(x) E after the FULL original action Φ. -/
def compressedLinear (E : C124.Core D H →L[ℂ] G)
    (Φ : CStarMatrix I I ℂ →CP (G →L[ℂ] G)) (hR : EntryRange R E Φ) :
    CStarMatrix I I ℂ →ₗ[ℂ] CStarMatrix D D R where
  toFun x := CStarMatrix.ofMatrix fun a b =>
    ⟨(E ∘L C124.coreInj a).adjoint ∘L Φ x ∘L (E ∘L C124.coreInj b), hR x a b⟩
  map_add' x y := by
    apply CStarMatrix.ext
    intro a b
    apply Subtype.ext
    change (E ∘L C124.coreInj a).adjoint ∘L Φ (x + y) ∘L (E ∘L C124.coreInj b) =
      (E ∘L C124.coreInj a).adjoint ∘L Φ x ∘L (E ∘L C124.coreInj b) +
      (E ∘L C124.coreInj a).adjoint ∘L Φ y ∘L (E ∘L C124.coreInj b)
    simp only [map_add, comp_add, add_comp]
  map_smul' r x := by
    apply CStarMatrix.ext
    intro a b
    apply Subtype.ext
    change (E ∘L C124.coreInj a).adjoint ∘L Φ (r • x) ∘L (E ∘L C124.coreInj b) =
      r • ((E ∘L C124.coreInj a).adjoint ∘L Φ x ∘L (E ∘L C124.coreInj b))
    simp only [map_smul, smul_comp, comp_smul]

@[simp] theorem compressedLinear_entry (E : C124.Core D H →L[ℂ] G)
    (Φ : CStarMatrix I I ℂ →CP (G →L[ℂ] G)) (hR : EntryRange R E Φ)
    (x : CStarMatrix I I ℂ) (a b : D) :
    (compressedLinear R E Φ hR x a b : H →L[ℂ] H) =
      (E ∘L C124.coreInj a).adjoint ∘L Φ x ∘L (E ∘L C124.coreInj b) := rfl

/-- The represented compressed matrix is PROVED equal to the full-action compression. -/
theorem represented_compression (E : C124.Core D H →L[ℂ] G)
    (Φ : CStarMatrix I I ℂ →CP (G →L[ℂ] G)) (hR : EntryRange R E Φ)
    (x : CStarMatrix I I ℂ) :
    C124Block.residualBlockHom R (compressedLinear R E Φ hR x) =
      E.adjoint ∘L Φ x ∘L E := by
  have h : (compressedLinear R E Φ hR x).map R.subtype =
      operatorMatrix (E.adjoint ∘L Φ x ∘L E) := by
    apply CStarMatrix.ext
    intro a b
    change (E ∘L C124.coreInj a).adjoint ∘L Φ x ∘L (E ∘L C124.coreInj b) =
      (C124.coreInj a).adjoint ∘L (E.adjoint ∘L Φ x ∘L E) ∘L C124.coreInj b
    simp only [adjoint_comp, comp_assoc]
  change C124Block.blockOperator ((compressedLinear R E Φ hR x).map R.subtype) = _
  rw [h, blockOperator_operatorMatrix]

/-- CP follows from ORIGINAL Φ, actual compression, and the faithful intrinsic cone reflection. -/
theorem compressed_amplification_nonneg (E : C124.Core D H →L[ℂ] G)
    (Φ : CStarMatrix I I ℂ →CP (G →L[ℂ] G)) (hR : EntryRange R E Φ)
    (N : CStarMatrix K K (CStarMatrix I I ℂ)) (hN : 0 ≤ N) :
    0 ≤ N.map (compressedLinear R E Φ hR) := by
  apply (C124Block.residual_amplification_nonneg_iff R _).mp
  have h := compression_amplification_nonneg E (N.map Φ)
    (Φ.map_cstarMatrix_nonneg N hN)
  convert h using 1
  apply CStarMatrix.ext
  intro i j
  simp only [CStarMatrix.map_apply, represented_compression]

def compressedCP (E : C124.Core D H →L[ℂ] G)
    (Φ : CStarMatrix I I ℂ →CP (G →L[ℂ] G)) (hR : EntryRange R E Φ) :
    CStarMatrix I I ℂ →CP CStarMatrix D D R where
  toLinearMap := compressedLinear R E Φ hR
  map_cstarMatrix_nonneg' _k N hN := compressed_amplification_nonneg R E Φ hR N hN

/-- Unitality requires exactly the original unit and the input-state isometry E*E=Id. -/
theorem compressed_one (E : C124.Core D H →L[ℂ] G)
    (Φ : CStarMatrix I I ℂ →CP (G →L[ℂ] G)) (hR : EntryRange R E Φ)
    (hΦ : Φ 1 = 1) (hE : E.adjoint ∘L E = ContinuousLinearMap.id ℂ _) :
    compressedCP R E Φ hR 1 = 1 := by
  apply C124Block.residualBlockHom_injective R
  change C124Block.residualBlockHom R (compressedLinear R E Φ hR 1) = _
  rw [represented_compression, hΦ, C124Block.residualBlockHom_one]
  simpa only [one_def, id_comp, comp_id] using hE

/-- Actual original-map compression, actual positive trace-one density, SAME-R unitary.
No desired finite CP map or output identity is a premise. Original controller excursions
are retained inside Φ; only the INPUT STATE embedding E is finite. -/
theorem original_compression_density_same_R_realization (i₀ : I)
    (E : C124.Core D H →L[ℂ] G)
    (Φ : CStarMatrix I I ℂ →CP (G →L[ℂ] G)) (hR : EntryRange R E Φ)
    (hΦ : Φ 1 = 1) (hE : E.adjoint ∘L E = ContinuousLinearMap.id ℂ _)
    (σ : CStarMatrix D D ℂ) (hσ : 0 ≤ σ) (htrace : (∑ a, σ a a) = 1) :
    ∃ U : C124.Core (I × Option I) H →L[ℂ] C124.Core (I × Option I) H,
      (U.adjoint ∘L U = ContinuousLinearMap.id ℂ _ ∧
        U ∘L U.adjoint = ContinuousLinearMap.id ℂ _) ∧
      (∀ a z, (C124.coreInj a).adjoint ∘L U ∘L C124.coreInj z ∈ R) ∧
      (∀ i j, (C124.coreInj (i₀,none)).adjoint ∘L U.adjoint ∘L
        C124.outputMatrixUnit i j ∘L U ∘L C124.coreInj (i₀,none) =
          ∑ a, ∑ b, σ b a • ((E ∘L C124.coreInj a).adjoint ∘L
            Φ (C124UCP.matrixUnit i j) ∘L (E ∘L C124.coreInj b))) := by
  obtain ⟨U, hU, hUR, hout⟩ := C124Density.density_same_R_realization R i₀ σ hσ
    htrace (compressedCP R E Φ hR) (compressed_one R E Φ hR hΦ hE)
  refine ⟨U, hU, hUR, fun i j => ?_⟩
  rw [hout i j]
  change R.subtype (∑ a, ∑ b, σ b a • compressedCP R E Φ hR
    (C124UCP.matrixUnit i j) a b) = _
  simp only [map_sum, map_smul]
  rfl

end Residual
end C124Compression
