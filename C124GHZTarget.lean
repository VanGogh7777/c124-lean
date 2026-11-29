module

public import C124GHZObjective

@[expose] public section

noncomputable section
open scoped BigOperators ComplexOrder

namespace C124Operational
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

def ghzScale (I : Type*) [Fintype I] : ℂ :=
  (((Real.sqrt (Fintype.card I : ℝ))⁻¹ : ℝ) : ℂ)

def ghzVector (I : Type*) [Fintype I] [DecidableEq I] : I × I × I → ℂ :=
  fun p => ∑ i, if p = (i,i,i) then ghzScale I else 0

theorem ghzVector_diagonal (i : I) : ghzVector I (i,i,i) = ghzScale I := by
  simp [ghzVector, Prod.ext_iff]

theorem ghzVector_star (p : I × I × I) : star (ghzVector I p) = ghzVector I p := by
  unfold ghzVector
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : p = (i,i,i) <;> simp [h, ghzScale]

theorem ghz_sum (f : I × I × I → ℂ) :
    (∑ p, ghzVector I p * f p) = ghzScale I * ∑ i : I, f (i,i,i) := by
  simp only [ghzVector, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (i,i,i)]
  · simp
  · intro p _ hp
    simp [hp]
  · simp

theorem ghz_sum_right (f : I × I × I → ℂ) :
    (∑ p, f p * ghzVector I p) = ghzScale I * ∑ i : I, f (i,i,i) := by
  simpa only [mul_comm] using ghz_sum f

theorem ghzScale_square : ghzScale I * ghzScale I = (((Fintype.card I : ℝ)⁻¹ : ℝ) : ℂ) := by
  rw [ghzScale]
  rw [← Complex.ofReal_mul]
  congr 1
  rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]

theorem ghzVector_normalized : (∑ p : I × I × I, star (ghzVector I p) * ghzVector I p) = 1 := by
  simp_rw [ghzVector_star]
  rw [ghz_sum, show (∑ i : I, ghzVector I (i,i,i)) =
    (Fintype.card I : ℂ) * ghzScale I by simp [ghzVector_diagonal, nsmul_eq_mul]]
  rw [mul_left_comm, ghzScale_square]
  have hd : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  norm_cast
  exact mul_inv_cancel₀ hd

/-- The objective used in operationalQ is exactly the normalized GHZ-vector
overlap of the actual density matrix, not a surrogate score. -/
theorem ghzFidelity_overlap (ρ : Matrix (I × I × I) (I × I × I) ℂ) :
    ghzFidelity ρ =
      (∑ p, ∑ q, star (ghzVector I p) * ρ p q * ghzVector I q).re := by
  have h : (∑ p, ∑ q, star (ghzVector I p) * ρ p q * ghzVector I q) =
      (((Fintype.card I : ℝ)⁻¹ : ℝ) : ℂ) * ∑ i : I, ∑ j : I, ρ (i,i,i) (j,j,j) := by
    calc
      _ = ∑ p, ghzVector I p * (∑ q, ρ p q * ghzVector I q) := by
        simp only [ghzVector_star, Finset.mul_sum, mul_assoc]
      _ = ∑ p, ghzVector I p * (ghzScale I * ∑ j : I, ρ p (j,j,j)) := by
        simp_rw [ghz_sum_right]
      _ = ghzScale I * ∑ i : I, (ghzScale I * ∑ j : I, ρ (i,i,i) (j,j,j)) :=
        ghz_sum _
      _ = (ghzScale I * ghzScale I) * ∑ i : I, ∑ j : I, ρ (i,i,i) (j,j,j) := by
        simp only [← Finset.mul_sum, mul_assoc]
      _ = _ := by rw [ghzScale_square]
  rw [h, ghzFidelity]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

end C124Operational
