module

public import C124CorePilot

/-! Finite-core order comparison from C124 v0.4, §3.4 and §8. -/

@[expose] public section

noncomputable section
open scoped BigOperators InnerProductSpace InnerProduct
open ContinuousLinearMap

namespace C124

variable {I H : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev Core (I H : Type*) := PiLp 2 (fun _ : I => H)

def coreInj (i : I) : H →L[ℂ] Core I H :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : I => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℂ (fun _ : I => H) i)

@[simp] theorem coreInj_apply (i : I) (x : H) :
    coreInj i x = PiLp.single 2 i x := rfl

theorem inner_coreInj_right (i : I) (x : Core I H) (y : H) :
    ⟪x, coreInj i y⟫_ℂ = ⟪x i, y⟫_ℂ := by
  change (∑ j : I, ⟪x j, (Pi.single i y : I → H) j⟫_ℂ) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

@[simp] theorem coreInj_adjoint_apply (i : I) (x : Core I H) :
    (coreInj i).adjoint x = x i := by
  apply ext_inner_right ℂ
  intro y
  rw [adjoint_inner_left, inner_coreInj_right]

theorem sum_coreInj (x : Core I H) : ∑ i, coreInj i (x i) = x := by
  simpa [coreInj, ContinuousLinearMap.comp_apply] using
    (ContinuousLinearMap.sum_comp_single ℂ (fun _ : I => H)
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : I => H)).symm.toContinuousLinearMap
      (WithLp.ofLp x))

/-- Finite-core partial trace: sum of the actual bounded diagonal blocks. -/
def corePartialTrace (T : Core I H →L[ℂ] Core I H) : H →L[ℂ] H :=
  ∑ i, (coreInj i).adjoint ∘L T ∘L coreInj i

/-- The bounded block-diagonal operator representing I_core tensor S. -/
def coreLift (S : H →L[ℂ] H) : Core I H →L[ℂ] Core I H :=
  ∑ i, coreInj i ∘L S ∘L (coreInj i).adjoint

theorem corePartialTrace_positive (T : Core I H →L[ℂ] Core I H) (hT : 0 ≤ T) :
    (corePartialTrace T).IsPositive := by
  apply ContinuousLinearMap.isPositive_sum
  intro i _
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).adjoint_conj (coreInj i)

theorem coreLift_positive (S : H →L[ℂ] H) (hS : S.IsPositive) :
    (coreLift (I := I) S).IsPositive := by
  apply ContinuousLinearMap.isPositive_sum
  intro i _
  exact hS.conj_adjoint (coreInj i)

theorem coreLift_quadratic (S : H →L[ℂ] H) (x : Core I H) :
    Complex.re ⟪x, coreLift S x⟫_ℂ = ∑ i, Complex.re ⟪x i, S (x i)⟫_ℂ := by
  simp only [coreLift, sum_apply, inner_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← adjoint_inner_left, coreInj_adjoint_apply]

theorem factorization_quadratic (T A : Core I H →L[ℂ] Core I H)
    (hA : T = star A * A) (x : Core I H) :
    Complex.re ⟪x, T x⟫_ℂ = ‖A x‖ ^ 2 := by
  rw [hA, star_eq_adjoint, mul_apply_eq_comp, adjoint_inner_right]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (A x)).symm

theorem partialTrace_factorization_quadratic (T A : Core I H →L[ℂ] Core I H)
    (hA : T = star A * A) (y : H) :
    Complex.re ⟪y, corePartialTrace T y⟫_ℂ = ∑ j, ‖A (coreInj j y)‖ ^ 2 := by
  simp only [corePartialTrace, sum_apply, inner_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, adjoint_inner_right]
  exact factorization_quadratic T A hA (coreInj j y)

/-- Arbitrary-residual finite-core domination in quadratic-form language.
The factorization is discharged for every positive bounded T by the C-star square-root theorem. -/
theorem finite_core_domination_quadratic (T : Core I H →L[ℂ] Core I H)
    (hT : 0 ≤ T) (x : Core I H) :
    Complex.re ⟪x, T x⟫_ℂ ≤
      (Fintype.card I : ℝ) * ∑ i, Complex.re ⟪x i, corePartialTrace T (x i)⟫_ℂ := by
  obtain ⟨A, hA⟩ := positive_factorization T hT
  rw [factorization_quadratic T A hA]
  simp_rw [partialTrace_factorization_quadratic T A hA]
  have hsum : (∑ i, (A.comp (coreInj i)) (x i)) = A x := by
    simp only [ContinuousLinearMap.comp_apply]
    rw [← map_sum, sum_coreInj]
  rw [← hsum]
  exact finite_core_gram_domination (fun i => A.comp (coreInj i)) (fun i => x i)


end C124
