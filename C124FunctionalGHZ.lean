module

public import C124FunctionalDensity

@[expose] public section

noncomputable section
open scoped BigOperators CStarAlgebra ComplexOrder InnerProductSpace
open ContinuousLinearMap

namespace C124Operational
variable {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Exact finite noncommutative variance identity after the actual functional. -/
theorem positiveFunctional_variance_identity {J : Type*} [Fintype J]
    (ζ : (H →L[ℂ] H) →P[ℂ] ℂ) (A : J → H →L[ℂ] H) :
    (∑ i, ∑ j, (ζ (star (A i - A j) * (A i - A j))).re) =
      2 * ((Fintype.card J : ℝ) * ∑ i, (ζ (star (A i) * A i)).re -
        (ζ (star (∑ i, A i) * (∑ i, A i))).re) := by
  have hc : (∑ i, ∑ j, (ζ (star (A i) * A j)).re) =
      (ζ (star (∑ i, A i) * (∑ i, A i))).re := by
    simp only [star_sum, Finset.sum_mul, Finset.mul_sum, map_sum, Complex.re_sum]
    exact Finset.sum_comm
  have hc' : (∑ i, ∑ j, (ζ (star (A j) * A i)).re) =
      (ζ (star (∑ i, A i) * (∑ i, A i))).re := by
    rw [Finset.sum_comm]
    exact hc
  have hd : (∑ i : J, ∑ _j : J, (ζ (star (A i) * A i)).re) =
      (Fintype.card J : ℝ) * ∑ i, (ζ (star (A i) * A i)).re := by
    simp [nsmul_eq_mul, Finset.mul_sum]
  have hd' : (∑ _i : J, ∑ j : J, (ζ (star (A j) * A j)).re) =
      (Fintype.card J : ℝ) * ∑ i, (ζ (star (A i) * A i)).re := by
    rw [Finset.sum_comm]
    exact hd
  simp only [star_sub, sub_mul, mul_sub, map_sub, Complex.sub_re,
    Finset.sum_sub_distrib]
  rw [hd, hd', hc, hc']
  ring

theorem positiveFunctional_sum_square_le {J : Type*} [Fintype J]
    (ζ : (H →L[ℂ] H) →P[ℂ] ℂ) (A : J → H →L[ℂ] H) :
    (ζ (star (∑ i, A i) * (∑ i, A i))).re ≤
      (Fintype.card J : ℝ) * ∑ i, (ζ (star (A i) * A i)).re := by
  have hn : 0 ≤ ∑ i, ∑ j, (ζ (star (A i - A j) * (A i - A j))).re := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    exact (Complex.le_def.mp (ζ.map_nonneg (star_mul_self_nonneg _))).1
  rw [positiveFunctional_variance_identity] at hn
  linarith

variable {I K : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype K]

theorem functionalGHZFidelity_column
    (v : K → (I × I × I) → H →L[ℂ] H)
    (ζ : (H →L[ℂ] H) →P[ℂ] ℂ) :
    ghzFidelity (functionalColumnDensity v ζ) = (Fintype.card I : ℝ)⁻¹ *
      ∑ k, (ζ (star (∑ i : I, v k (i,i,i)) * (∑ i : I, v k (i,i,i)))).re := by
  have he : (∑ i : I, ∑ j : I, functionalColumnDensity v ζ (i,i,i) (j,j,j)) =
      ∑ k, ζ (star (∑ i : I, v k (i,i,i)) * (∑ i : I, v k (i,i,i))) := by
    simp only [functionalColumnDensity, map_sum, star_sum, Finset.sum_mul, Finset.mul_sum]
    rw [sum_reverse3]
    apply Finset.sum_congr rfl
    intro k _
    exact Finset.sum_comm
  rw [ghzFidelity, he, Complex.re_sum]

theorem functionalGHZFidelity_bounds
    (v : K → (I × I × I) → H →L[ℂ] H)
    (ζ : (H →L[ℂ] H) →P[ℂ] ℂ) (hζ : ζ 1 = 1)
    (hv : (∑ p, ∑ k, star (v k p) * v k p) = 1) :
    0 ≤ ghzFidelity (functionalColumnDensity v ζ) ∧
      ghzFidelity (functionalColumnDensity v ζ) ≤ 1 := by
  have hn : (∑ p, ∑ k, (ζ (star (v k p) * v k p)).re) = 1 := by
    have h := congrArg Complex.re (functionalColumnDensity_trace v ζ hζ hv)
    simpa only [Matrix.trace, Matrix.diag, functionalColumnDensity, map_sum, Complex.re_sum,
      Complex.one_re] using h
  have hnonneg (p : I × I × I) (k : K) : 0 ≤ (ζ (star (v k p) * v k p)).re :=
    (Complex.le_def.mp (ζ.map_nonneg (star_mul_self_nonneg _))).1
  have hd : (∑ i : I, ∑ k, (ζ (star (v k (i,i,i)) * v k (i,i,i))).re) ≤ 1 :=
    (diagonal_sum_le (fun p => ∑ k, (ζ (star (v k p) * v k p)).re)
      (fun p => Finset.sum_nonneg (fun k _ => hnonneg p k))).trans_eq hn
  have hcard : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have hN : (∑ k, (ζ (star (∑ i : I, v k (i,i,i)) *
      (∑ i : I, v k (i,i,i)))).re) ≤ (Fintype.card I : ℝ) := by
    calc
      _ ≤ ∑ k, (Fintype.card I : ℝ) *
          ∑ i : I, (ζ (star (v k (i,i,i)) * v k (i,i,i))).re :=
        Finset.sum_le_sum (fun k _ => positiveFunctional_sum_square_le ζ _)
      _ = (Fintype.card I : ℝ) *
          ∑ i : I, ∑ k, (ζ (star (v k (i,i,i)) * v k (i,i,i))).re := by
        simp only [Finset.mul_sum]
        exact Finset.sum_comm
      _ ≤ (Fintype.card I : ℝ) * 1 := mul_le_mul_of_nonneg_left hd hcard.le
      _ = _ := mul_one _
  rw [functionalGHZFidelity_column]
  constructor
  · exact mul_nonneg (inv_nonneg.mpr hcard.le)
      (Finset.sum_nonneg (fun k _ =>
        (Complex.le_def.mp (ζ.map_nonneg (star_mul_self_nonneg _))).1))
  · calc
      _ ≤ (Fintype.card I : ℝ)⁻¹ * (Fintype.card I : ℝ) :=
        mul_le_mul_of_nonneg_left hN (inv_nonneg.mpr hcard.le)
      _ = 1 := inv_mul_cancel₀ hcard.ne'

end C124Operational
