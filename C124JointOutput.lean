module

public import C124FiniteProtocol
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import OperationalModel

@[expose] public section

noncomputable section
open scoped BigOperators CStarAlgebra ComplexOrder InnerProductSpace
open ContinuousLinearMap

namespace C124Operational

theorem sum_reverse3 {A B C X : Type*} [Fintype A] [Fintype B] [Fintype C]
    [AddCommMonoid X] (f : A → B → C → X) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ b, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ b, ∑ c, ∑ a, f a b c := by
      apply Finset.sum_congr rfl
      intro b _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem gram_mul (a a' b b' : H →L[ℂ] H)
    (hba : Commute (star b) (star a)) (hba' : Commute (star b) a') :
    star (a * b) * (a' * b') = (star a * a') * (star b * b') := by
  calc
    _ = (star b * (star a * a')) * b' := by simp only [star_mul, mul_assoc]
    _ = ((star a * a') * star b) * b' := by rw [(hba.mul_right hba').eq]
    _ = _ := by simp only [mul_assoc]

theorem triple_gram {R S T : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hRS : Commutes R S) (hRT : Commutes R T) (hST : Commutes S T)
    (a a' : R) (b b' : S) (c c' : T) :
    star ((a : H →L[ℂ] H) * b * c) * ((a' : H →L[ℂ] H) * b' * c') =
      (star (a : H →L[ℂ] H) * a') * (star (b : H →L[ℂ] H) * b') *
        (star (c : H →L[ℂ] H) * c') := by
  have hc : Commute (star (c : H →L[ℂ] H))
      (star ((a : H →L[ℂ] H) * b)) := by
    rw [star_mul]
    exact ((hST (star b) (star c)).symm).mul_right ((hRT (star a) (star c)).symm)
  rw [gram_mul _ _ _ _ hc
    (((hRT a' (star c)).symm).mul_right ((hST b' (star c)).symm)),
    gram_mul _ _ _ _ (hRS (star a) (star b)).symm (hRS a' (star b)).symm]

section Joint
variable {IA IB IC : Type*}
  [Fintype IA] [DecidableEq IA] [Fintype IB] [DecidableEq IB]
  [Fintype IC] [DecidableEq IC]
  {RA RB RC : StarSubalgebra ℂ (H →L[ℂ] H)}

theorem jointCoefficient_gram (hAB : Commutes RA RB) (hAC : Commutes RA RC)
    (hBC : Commutes RB RC) (a : Protocol IA H RA) (b : Protocol IB H RB)
    (c : Protocol IC H RC) (p q : IA × IB × IC) :
    (∑ k, star (jointCoefficient a b c k p) * jointCoefficient a b c k q) =
      a.map (C124UCP.matrixUnit p.1 q.1) *
        b.map (C124UCP.matrixUnit p.2.1 q.2.1) *
        c.map (C124UCP.matrixUnit p.2.2 q.2.2) := by
  simp only [jointCoefficient, Fintype.sum_prod_type]
  simp_rw [triple_gram hAB hAC hBC]
  rw [a.map_matrixUnit, b.map_matrixUnit, c.map_matrixUnit]
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact sum_reverse3 _

theorem jointCoefficient_normalized (hAB : Commutes RA RB) (hAC : Commutes RA RC)
    (hBC : Commutes RB RC) (a : Protocol IA H RA) (b : Protocol IB H RB)
    (c : Protocol IC H RC) :
    (∑ p, ∑ k, star (jointCoefficient a b c k p) * jointCoefficient a b c k p) = 1 := by
  simp_rw [jointCoefficient_gram hAB hAC hBC]
  simp only [Fintype.sum_prod_type]
  have ha : (∑ i : IA, a.map (C124UCP.matrixUnit i i)) = 1 := by
    rw [← map_sum, C124UCP.matrixUnit_diagonal_sum]
    exact a.action.map_one
  have hb : (∑ i : IB, b.map (C124UCP.matrixUnit i i)) = 1 := by
    rw [← map_sum, C124UCP.matrixUnit_diagonal_sum]
    exact b.action.map_one
  have hc : (∑ i : IC, c.map (C124UCP.matrixUnit i i)) = 1 := by
    rw [← map_sum, C124UCP.matrixUnit_diagonal_sum]
    exact c.action.map_one
  calc
    _ = (∑ i : IA, a.map (C124UCP.matrixUnit i i)) *
        (∑ j : IB, b.map (C124UCP.matrixUnit j j)) *
        (∑ l : IC, c.map (C124UCP.matrixUnit l l)) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact sum_reverse3 _
    _ = 1 := by rw [ha, hb, hc]; simp
end Joint

section Density
variable {P K L : Type*} [Fintype P] [DecidableEq P]
  [Fintype K] [Fintype L]

/-- Literal scalar density, with reversed Heisenberg/Gram indices. -/
def columnDensity (v : K → P → H →L[ℂ] H) (η : L → H) : Matrix P P ℂ :=
  fun p q => ∑ k, ∑ l, ⟪v k q (η l), v k p (η l)⟫_ℂ

theorem columnDensity_pairing (v : K → P → H →L[ℂ] H) (η : L → H) (p q : P) :
    columnDensity v η p q =
      C124Represented.vectorState η (∑ k, star (v k q) * v k p) := by
  rw [C124Represented.vectorState_formula]
  simp only [sum_apply, inner_sum, mul_apply_eq_comp, star_eq_adjoint,
    adjoint_inner_right]
  exact Finset.sum_comm

theorem columnDensity_gram (v : K → P → H →L[ℂ] H) (η : L → H) :
    columnDensity v η =
      (Matrix.gram ℂ (fun p : P =>
        (WithLp.toLp 2 (fun kl : K × L => v kl.1 p (η kl.2)) : C124.Core (K × L) H))).transpose := by
  ext p q
  change (∑ k, ∑ l, ⟪v k q (η l), v k p (η l)⟫_ℂ) =
    ∑ kl : K × L, ⟪v kl.1 q (η kl.2), v kl.1 p (η kl.2)⟫_ℂ
  simp only [Fintype.sum_prod_type]

/-- Positivity is derived from the actual finite vector Gram matrix and its
transpose, retaining the reversed density indices. -/
theorem columnDensity_posSemidef (v : K → P → H →L[ℂ] H) (η : L → H) :
    (columnDensity v η).PosSemidef := by
  rw [columnDensity_gram]
  exact (Matrix.posSemidef_gram ℂ _).transpose

theorem columnDensity_trace (v : K → P → H →L[ℂ] H) (η : L → H)
    (hv : (∑ p, ∑ k, star (v k p) * v k p) = 1)
    (hη : ∑ l, ‖η l‖ ^ 2 = 1) : (columnDensity v η).trace = 1 := by
  change (∑ p, columnDensity v η p p) = 1
  simp_rw [columnDensity_pairing]
  rw [← map_sum, hv, C124Represented.vectorState_one η hη]
end Density

section ActualOutput
variable {IA IB IC L : Type*}
  [Fintype IA] [DecidableEq IA] [Fintype IB] [DecidableEq IB]
  [Fintype IC] [DecidableEq IC] [Fintype L]
  {RA RB RC : StarSubalgebra ℂ (H →L[ℂ] H)}

def outputDensity (a : Protocol IA H RA) (b : Protocol IB H RB)
    (c : Protocol IC H RC) (η : L → H) : Matrix (IA × IB × IC) (IA × IB × IC) ℂ :=
  columnDensity (jointCoefficient a b c) η

theorem outputDensity_pairing (hAB : Commutes RA RB) (hAC : Commutes RA RC)
    (hBC : Commutes RB RC) (a : Protocol IA H RA) (b : Protocol IB H RB)
    (c : Protocol IC H RC) (η : L → H) (p q : IA × IB × IC) :
    outputDensity a b c η p q = C124Represented.vectorState η
      (a.map (C124UCP.matrixUnit q.1 p.1) *
        b.map (C124UCP.matrixUnit q.2.1 p.2.1) *
        c.map (C124UCP.matrixUnit q.2.2 p.2.2)) := by
  rw [outputDensity, columnDensity_pairing, jointCoefficient_gram hAB hAC hBC]

theorem outputDensity_state (hAB : Commutes RA RB) (hAC : Commutes RA RC)
    (hBC : Commutes RB RC) (a : Protocol IA H RA) (b : Protocol IB H RB)
    (c : Protocol IC H RC) (η : L → H) (hη : ∑ l, ‖η l‖ ^ 2 = 1) :
    (outputDensity a b c η).PosSemidef ∧ (outputDensity a b c η).trace = 1 := by
  exact ⟨columnDensity_posSemidef _ _, columnDensity_trace _ _
    (jointCoefficient_normalized hAB hAC hBC a b c) hη⟩
end ActualOutput

end C124Operational
