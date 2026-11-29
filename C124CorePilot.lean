module

public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Algebra.Order.Chebyshev

/-! Finite-core order comparison from C124 v0.4, §3.4 and §8. -/

@[expose] public section

noncomputable section
open scoped BigOperators InnerProductSpace
open ContinuousLinearMap

namespace C124

variable {I H K : Type*} [Fintype I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem norm_sum_sq_le (y : I → K) :
    ‖∑ i, y i‖ ^ 2 ≤ (Fintype.card I : ℝ) * ∑ i, ‖y i‖ ^ 2 := by
  calc
    ‖∑ i, y i‖ ^ 2 ≤ (∑ i, ‖y i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ (Fintype.card I : ℝ) * ∑ i, ‖y i‖ ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖y i‖)

theorem finite_core_gram_domination (L : I → H →L[ℂ] K) (x : I → H) :
    ‖∑ i, L i (x i)‖ ^ 2 ≤
      (Fintype.card I : ℝ) * ∑ i, ∑ j, ‖L j (x i)‖ ^ 2 := by
  classical
  exact (norm_sum_sq_le _).trans <|
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => Finset.single_le_sum
        (fun j _ => sq_nonneg ‖L j (x i)‖) (Finset.mem_univ i)) (Nat.cast_nonneg _)

theorem positive_factorization [CompleteSpace K] (T : K →L[ℂ] K) (hT : 0 ≤ T) :
    ∃ A : K →L[ℂ] K, T = star A * A :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hT


end C124
