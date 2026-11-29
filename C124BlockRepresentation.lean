module

public import C124DensitySlice
public import Mathlib.Analysis.CStarAlgebra.Hom

@[expose] public section

noncomputable section
open scoped BigOperators CStarAlgebra ComplexOrder InnerProductSpace
open ContinuousLinearMap

namespace C124Block

variable {D K : Type*} [Fintype D] [DecidableEq D] [Fintype K] [DecidableEq K]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Actual finite block action on the Hilbert direct sum of the original H. -/
def blockOperator (M : CStarMatrix D D (H →L[ℂ] H)) :
    C124.Core D H →L[ℂ] C124.Core D H :=
  ∑ b, C124.finiteColumn (fun a => M a b) ∘L (C124.coreInj b).adjoint

@[simp] theorem blockOperator_apply (M : CStarMatrix D D (H →L[ℂ] H))
    (x : C124.Core D H) (a : D) : blockOperator M x a = ∑ b, M a b (x b) := by
  change (PiLp.proj (𝕜 := ℂ) 2 (fun _ : D => H) a) (blockOperator M x) = _
  simp [blockOperator, map_sum]

theorem blockOperator_blocks (M : CStarMatrix D D (H →L[ℂ] H)) (a b : D) :
    (C124.coreInj a).adjoint ∘L blockOperator M ∘L C124.coreInj b = M a b := by
  ext x
  simp [blockOperator_apply, C124.coreInj_apply, PiLp.single_apply,
    apply_ite, eq_comm]

theorem blockOperator_injective : Function.Injective
    (blockOperator : CStarMatrix D D (H →L[ℂ] H) → _) := by
  intro M N h
  apply CStarMatrix.ext
  intro a b
  rw [← blockOperator_blocks M a b, ← blockOperator_blocks N a b, h]

theorem blockOperator_mul (M N : CStarMatrix D D (H →L[ℂ] H)) :
    blockOperator (M * N) = blockOperator M * blockOperator N := by
  ext x a
  simp only [blockOperator_apply, CStarMatrix.mul_apply, sum_apply,
    mul_apply_eq_comp, comp_apply, map_sum]
  exact Finset.sum_comm

theorem blockOperator_star (M : CStarMatrix D D (H →L[ℂ] H)) :
    blockOperator (star M) = star (blockOperator M) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [star_eq_adjoint, adjoint_inner_left]
  change (∑ a, ⟪blockOperator (star M) x a, y a⟫_ℂ) =
    ∑ a, ⟪x a, blockOperator M y a⟫_ℂ
  simp only [blockOperator_apply, sum_inner, inner_sum, CStarMatrix.star_apply,
    star_eq_adjoint, adjoint_inner_left]
  exact Finset.sum_comm

theorem blockOperator_one : blockOperator (1 : CStarMatrix D D (H →L[ℂ] H)) = 1 := by
  ext x a
  rw [blockOperator_apply, Finset.sum_eq_single a]
  · simp
  · intro b hb hba
    simp [CStarMatrix.one_apply, Ne.symm hba]
  · simp

/-- Faithful concrete star representation; boundedness comes from finite sums. -/
def blockHom : CStarMatrix D D (H →L[ℂ] H) →⋆ₙₐ[ℂ]
    (C124.Core D H →L[ℂ] C124.Core D H) where
  toFun := blockOperator
  map_zero' := by ext x a; simp
  map_add' M N := by ext x a; simp [CStarMatrix.add_apply, Finset.sum_add_distrib]
  map_smul' r M := by ext x a; simp [CStarMatrix.smul_apply, Finset.smul_sum]
  map_mul' := blockOperator_mul
  map_star' := blockOperator_star

theorem block_nonneg_iff (M : CStarMatrix D D (H →L[ℂ] H)) :
    0 ≤ blockOperator M ↔ 0 ≤ M := by
  change 0 ≤ (blockHom (D := D) (H := H)) M ↔ 0 ≤ M
  simpa only [map_zero] using
    (NonUnitalStarAlgHom.map_le_map_iff (blockHom (D := D) (H := H))
      blockOperator_injective (x := 0) (y := M))

section Residual
variable (R : StarSubalgebra ℂ (H →L[ℂ] H)) [IsClosed (R : Set (H →L[ℂ] H))]
local instance residualOrder : PartialOrder R := CStarAlgebra.spectralOrder R
local instance residualStarOrder : StarOrderedRing R := CStarAlgebra.spectralOrderedRing R

def residualBlockHom : CStarMatrix D D R →⋆ₙₐ[ℂ]
    (C124.Core D H →L[ℂ] C124.Core D H) :=
  blockHom.comp (CStarMatrix.mapₙₐ R.subtype.toNonUnitalStarAlgHom)

theorem residualBlockHom_blocks (M : CStarMatrix D D R) (a b : D) :
    (C124.coreInj a).adjoint ∘L residualBlockHom R M ∘L C124.coreInj b =
      (M a b : H →L[ℂ] H) := blockOperator_blocks _ a b

theorem residualBlockHom_injective : Function.Injective (residualBlockHom (D := D) R) := by
  intro M N h
  apply CStarMatrix.ext
  intro a b
  apply Subtype.ext
  rw [← residualBlockHom_blocks R M a b, ← residualBlockHom_blocks R N a b, h]

theorem residualBlockHom_one : residualBlockHom (D := D) R 1 = 1 := by
  change blockOperator ((1 : CStarMatrix D D R).map R.subtype) = 1
  have h : (1 : CStarMatrix D D R).map R.subtype = (1 : CStarMatrix D D (H →L[ℂ] H)) := by
    apply CStarMatrix.ext
    intro a b
    by_cases hab : a = b <;> simp [CStarMatrix.map_apply, CStarMatrix.one_apply, hab]
  rw [h]
  exact blockOperator_one

/-- Intrinsic positive-cone reflection at every finite amplification. -/
theorem residual_amplification_nonneg_iff (M : CStarMatrix K K (CStarMatrix D D R)) :
    0 ≤ M.map (residualBlockHom R) ↔ 0 ≤ M := by
  let f := CStarMatrix.mapₙₐ (n := K) (residualBlockHom (D := D) R)
  have hf : Function.Injective f := CStarMatrix.map_injective (residualBlockHom_injective R)
  change 0 ≤ f M ↔ 0 ≤ M
  simpa only [map_zero] using
    (NonUnitalStarAlgHom.map_le_map_iff f hf (x := 0) (y := M))
end Residual

end C124Block
