module

public import C124UCPChoi

@[expose] public section

noncomputable section
open scoped BigOperators CStarAlgebra ComplexOrder
attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus

namespace C124Slice

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {D K : Type*} [Fintype D] [DecidableEq D] [Fintype K] [DecidableEq K]

theorem sum_rotate4 {B X Y Z T : Type*} [AddCommMonoid B]
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] (f : X → Y → Z → T → B) :
    (∑ x, ∑ y, ∑ z, ∑ t, f x y z t) = ∑ z, ∑ t, ∑ x, ∑ y, f x y z t := by
  calc
    _ = ∑ x, ∑ z, ∑ t, ∑ y, f x y z t := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z hz
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z hz
      rw [Finset.sum_comm]

/-- The literal column compression of a finite matrix, with its original entry order. -/
def columnForm (v : D → A) (M : CStarMatrix D D A) : A :=
  ∑ a, ∑ b, star (v a) * M a b * v b

def columnLinear (v : D → A) : CStarMatrix D D A →ₗ[ℂ] A where
  toFun := columnForm v
  map_add' M N := by
    simp [columnForm, CStarMatrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' r M := by
    simp [columnForm, CStarMatrix.smul_apply, mul_smul_comm, smul_mul_assoc,
      Finset.smul_sum]

/-- Square Gram matrices suffice; no rectangular positivity interface is assumed. -/
def columnGramRows (v : D → A) (Q : CStarMatrix K K (CStarMatrix D D A))
    (c : D) : CStarMatrix K K A :=
  CStarMatrix.ofMatrix (fun p i => ∑ b, Q p i c b * v b)

theorem column_amplification_gram (v : D → A)
    (Q : CStarMatrix K K (CStarMatrix D D A)) :
    (star Q * Q).map (columnLinear v) =
      ∑ c, star (columnGramRows v Q c) * columnGramRows v Q c := by
  apply CStarMatrix.ext
  intro i j
  rw [C124UCP.cstar_sum_apply]
  simp only [CStarMatrix.map_apply]
  change columnForm v ((star Q * Q) i j) = _
  unfold columnForm
  simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, C124UCP.cstar_sum_apply]
  change
    (∑ a, ∑ b, star (v a) *
      (∑ p, ∑ c, star (Q p i c a) * Q p j c b) * v b) =
      ∑ c, ∑ p, star (∑ a, Q p i c a * v a) * (∑ b, Q p j c b * v b)
  simp_rw [star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
  rw [sum_rotate4, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c hc
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  simp only [mul_assoc]

local instance matrixCFC {J B : Type*} [Fintype J] [DecidableEq J] [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] :
    NonUnitalContinuousFunctionalCalculus ℝ (CStarMatrix J J B) IsSelfAdjoint :=
  IsSelfAdjoint.instNonUnitalContinuousFunctionalCalculus

local instance matrixNonnegSpectrum {J B : Type*} [Fintype J] [DecidableEq J] [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] : NonnegSpectrumClass ℝ (CStarMatrix J J B) :=
  CStarAlgebra.instNonnegSpectrumClass'

theorem column_amplification_nonneg (v : D → A)
    (N : CStarMatrix K K (CStarMatrix D D A)) (hN : 0 ≤ N) :
    0 ≤ N.map (columnLinear v) := by
  letI : NonUnitalContinuousFunctionalCalculus ℝ
      (CStarMatrix K K (CStarMatrix D D A)) IsSelfAdjoint :=
    matrixCFC (J := K) (B := CStarMatrix D D A)
  letI : NonnegSpectrumClass ℝ (CStarMatrix K K (CStarMatrix D D A)) :=
    matrixNonnegSpectrum (J := K) (B := CStarMatrix D D A)
  obtain ⟨Q, hQ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hN
  rw [hQ, column_amplification_gram]
  exact Finset.sum_nonneg (fun c hc => star_mul_self_nonneg _)

/-- Genuine complete positivity is derived at every amplification from the column formula. -/
def columnCP (v : D → A) : CStarMatrix D D A →CP A where
  toLinearMap := columnLinear v
  map_cstarMatrix_nonneg' k N hN := column_amplification_nonneg v N hN

end C124Slice
