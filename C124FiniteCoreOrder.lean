module

public import C124FiniteCore

/-! Finite-core order comparison from C124 v0.4, §3.4 and §8. -/

@[expose] public section

noncomputable section
open scoped BigOperators InnerProductSpace InnerProduct
open ContinuousLinearMap

namespace C124

variable {I H : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Loewner order is exactly quadratic-form order for bounded selfadjoint operators. -/
theorem operator_le_iff_quadratic {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (T B : K →L[ℂ] K) (hT : IsSelfAdjoint T) (hB : IsSelfAdjoint B) :
    T ≤ B ↔ ∀ x, Complex.re ⟪x, T x⟫_ℂ ≤ Complex.re ⟪x, B x⟫_ℂ := by
  constructor
  · intro h x
    have hq := (ContinuousLinearMap.le_def.mp h).re_inner_nonneg_right x
    change 0 ≤ Complex.re ⟪x, (B - T) x⟫_ℂ at hq
    simpa only [sub_apply, inner_sub_right, Complex.sub_re,
      sub_nonneg] using hq
  · intro h
    apply ContinuousLinearMap.le_def.mpr
    refine ContinuousLinearMap.isPositive_def'.mpr ⟨hB.sub hT, fun x => ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, inner_re_symm]
    change 0 ≤ Complex.re ⟪x, (B - T) x⟫_ℂ
    rw [sub_apply, inner_sub_right, Complex.sub_re]
    exact sub_nonneg.mpr (h x)

/-- T ≤ d (I_core tensor S), S = sum_i E_i* T E_i, with H arbitrary. -/
theorem finite_core_domination (T : Core I H →L[ℂ] Core I H) (hT : 0 ≤ T) :
    T ≤ (Fintype.card I : ℂ) • coreLift (corePartialTrace T) := by
  have hTp := ContinuousLinearMap.nonneg_iff_isPositive.mp hT
  have hL := coreLift_positive (I := I) (corePartialTrace T) (corePartialTrace_positive T hT)
  have hB : IsSelfAdjoint ((Fintype.card I : ℂ) • coreLift (I := I) (corePartialTrace T)) := by
    rw [isSelfAdjoint_iff]
    simp only [star_smul, star_natCast, hL.isSelfAdjoint.star_eq]
  apply (operator_le_iff_quadratic T _ hTp.isSelfAdjoint hB).mpr
  intro x
  simpa [ContinuousLinearMap.smul_apply, inner_smul_right, Complex.mul_re,
    coreLift_quadratic] using finite_core_domination_quadratic T hT x

/-- The block lift acts as S independently on every core coordinate. -/
theorem coreLift_apply (S : H →L[ℂ] H) (x : Core I H) (i : I) :
    (coreLift S x) i = S (x i) := by
  change (PiLp.proj (𝕜 := ℂ) 2 (fun _ : I => H) i) (coreLift S x) = _
  simp only [coreLift, sum_apply, map_sum, ContinuousLinearMap.comp_apply,
    coreInj_adjoint_apply, coreInj_apply]
  simp [PiLp.single_apply]

/-- The operator tau_core tensor S for tau_core = I_core/d.
Its block-diagonal realization is explicit; no residual finite-dimensional assumption. -/
def normalizedCoreLift (S : H →L[ℂ] H) : Core I H →L[ℂ] Core I H :=
  (Fintype.card I : ℂ)⁻¹ • coreLift S

/-- Exact normalization: d² (tau_core tensor S) = d (I_core tensor S). -/
theorem normalizedCoreLift_coefficient [Nonempty I] (S : H →L[ℂ] H) :
    (Fintype.card I : ℂ) ^ 2 • normalizedCoreLift (I := I) S =
      (Fintype.card I : ℂ) • coreLift S := by
  have hd : (Fintype.card I : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp [normalizedCoreLift, smul_smul, pow_two, mul_assoc, hd]

/-- The source's normalized d² bound, for every positive bounded operator and arbitrary H. -/
theorem finite_core_domination_normalized [Nonempty I]
    (T : Core I H →L[ℂ] Core I H) (hT : 0 ≤ T) :
    T ≤ (Fintype.card I : ℂ) ^ 2 • normalizedCoreLift (corePartialTrace T) := by
  rw [normalizedCoreLift_coefficient]
  exact finite_core_domination T hT


end C124
