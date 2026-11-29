module

public import C124OperationalProductCore

@[expose] public section

noncomputable section
open scoped BigOperators CStarAlgebra ComplexOrder InnerProductSpace
open ContinuousLinearMap

namespace C124Operational
variable {H P K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype P] [DecidableEq P] [Fintype K]

/-- Positivity forces real square expectations, without a normality premise. -/
theorem positiveFunctional_square_im
    (ζ : (H →L[ℂ] H) →P[ℂ] ℂ) (A : H →L[ℂ] H) :
    (ζ (star A * A)).im = 0 := by
  have h := ζ.map_nonneg (star_mul_self_nonneg A)
  exact (Complex.le_def.mp h).2.symm

/-- Scalar Gram conjugacy from the two actual positive squares A+B and A+iB. -/
theorem positiveFunctional_gram_conj
    (ζ : (H →L[ℂ] H) →P[ℂ] ℂ) (A B : H →L[ℂ] H) :
    ζ (star B * A) = star (ζ (star A * B)) := by
  have haa := positiveFunctional_square_im ζ A
  have hbb := positiveFunctional_square_im ζ B
  have hp := positiveFunctional_square_im ζ (A + B)
  simp only [star_add, add_mul, mul_add, map_add, Complex.add_im] at hp
  have hi := positiveFunctional_square_im ζ (A + Complex.I • B)
  simp only [star_add, star_smul, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, smul_smul, map_add, map_smul, smul_eq_mul] at hi
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im] at hi
  apply Complex.ext
  · simp only [Complex.star_def, Complex.conj_re]
    nlinarith
  · simp only [Complex.star_def, Complex.conj_im]
    linarith

/-- Literal reversed Heisenberg/Schroedinger matrix indices. -/
def functionalColumnDensity
    (v : K → P → H →L[ℂ] H)
    (ζ : (H →L[ℂ] H) →P[ℂ] ℂ) : Matrix P P ℂ :=
  fun p q => ζ (∑ k, star (v k q) * v k p)

theorem functionalColumnDensity_quadratic
    (v : K → P → H →L[ℂ] H)
    (ζ : (H →L[ℂ] H) →P[ℂ] ℂ) (x : P → ℂ) :
    (∑ p, ∑ q, star (x p) * functionalColumnDensity v ζ p q * x q) =
      ζ (∑ k, star (∑ p, star (x p) • v k p) *
        (∑ p, star (x p) • v k p)) := by
  simp only [functionalColumnDensity, map_sum, star_sum, Finset.sum_mul,
    Finset.mul_sum, star_smul, star_star, smul_mul_assoc, mul_smul_comm,
    smul_smul, map_smul, smul_eq_mul]
  rw [sum_reverse3]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

theorem functionalColumnDensity_posSemidef
    (v : K → P → H →L[ℂ] H)
    (ζ : (H →L[ℂ] H) →P[ℂ] ℂ) :
    (functionalColumnDensity v ζ).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext p q
    change star (ζ (∑ k, star (v k p) * v k q)) =
      ζ (∑ k, star (v k q) * v k p)
    simp only [map_sum, star_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact (positiveFunctional_gram_conj ζ (v k p) (v k q)).symm
  · intro x
    change 0 ≤ ∑ p, star (x p) * ∑ q, functionalColumnDensity v ζ p q * x q
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [functionalColumnDensity_quadratic]
    exact ζ.map_nonneg (Finset.sum_nonneg (fun k _ => star_mul_self_nonneg _))

theorem functionalColumnDensity_trace
    (v : K → P → H →L[ℂ] H)
    (ζ : (H →L[ℂ] H) →P[ℂ] ℂ) (hζ : ζ 1 = 1)
    (hv : (∑ p, ∑ k, star (v k p) * v k p) = 1) :
    (functionalColumnDensity v ζ).trace = 1 := by
  change (∑ p, ζ (∑ k, star (v k p) * v k p)) = 1
  rw [← map_sum, hv, hζ]

theorem functionalColumnDensity_state
    (v : K → P → H →L[ℂ] H)
    (ζ : (H →L[ℂ] H) →P[ℂ] ℂ) (hζ : ζ 1 = 1)
    (hv : (∑ p, ∑ k, star (v k p) * v k p) = 1) :
    (functionalColumnDensity v ζ).PosSemidef ∧
      (functionalColumnDensity v ζ).trace = 1 :=
  ⟨functionalColumnDensity_posSemidef v ζ, functionalColumnDensity_trace v ζ hζ hv⟩

end C124Operational
