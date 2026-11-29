module

public import OperationalModel
public import C124FunctionalProductCore
public import C124FiniteCoreOrder

/-! The operational wrappers apply the preserved proofs. The order theorems are exported directly. -/

@[expose] public section

noncomputable section
open scoped BigOperators CStarAlgebra ComplexOrder InnerProductSpace
open ContinuousLinearMap

namespace C124Operational.Palomar

variable {D E F H H0 : Type*}
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  [Fintype F] [DecidableEq F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]

section BothDirections
variable {IA IB IC : Type*}
  [Fintype IA] [DecidableEq IA] [nonemptyIA : Nonempty IA]
  [Fintype IB] [DecidableEq IB] [nonemptyIB : Nonempty IB]
  [Fintype IC] [DecidableEq IC] [nonemptyIC : Nonempty IC]
  {MA MB MC : StarSubalgebra ℂ (H →L[ℂ] H)}
  {RA RB RC : StarSubalgebra ℂ (H0 →L[ℂ] H0)}
  [closedA : IsClosed (RA : Set (H0 →L[ℂ] H0))] [closedB : IsClosed (RB : Set (H0 →L[ℂ] H0))]
  [closedC : IsClosed (RC : Set (H0 →L[ℂ] H0))]

include nonemptyIA nonemptyIB nonemptyIC closedA closedB closedC in
theorem functional_forward_output (s : C124Represented.Corner D E F H H0)
    (A : Bridge s.A s.B s.C s.b (cornerColumn s) MA RA)
    (B : Bridge s.B s.A s.C s.b (cornerColumn s) MB RB)
    (C : Bridge s.C s.A s.B s.b (cornerColumn s) MC RC)
    (hMAB : Commutes MA MB) (hMAC : Commutes MA MC) (hMBC : Commutes MB MC)
    (hRAB : Commutes RA RB) (hRAC : Commutes RA RC) (hRBC : Commutes RB RC)
    (σ : CStarMatrix D D ℂ) (τ : CStarMatrix E E ℂ) (υ : CStarMatrix F F ℂ)
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hυ : 0 ≤ υ)
    (htrσ : (∑ a, σ a a) = 1) (htrτ : (∑ b, τ b b) = 1) (htrυ : (∑ c, υ c c) = 1)
    (ζ : (H0 →L[ℂ] H0) →P[ℂ] ℂ) (a : Protocol IA H MA) (b : Protocol IB H MB) (c : Protocol IC H MC) :
    ∃ ar : Protocol IA H0 RA, ∃ br : Protocol IB H0 RB, ∃ cr : Protocol IC H0 RC,
      outputMatrix a b c (productEvaluation s σ τ υ ζ) = outputMatrix ar br cr ζ.toContinuousLinearMap := by
  exact C124Operational.functional_forward_output s A B C hMAB hMAC hMBC hRAB hRAC hRBC
    σ τ υ hσ hτ hυ htrσ htrτ htrυ ζ a b c

include nonemptyIA nonemptyIB nonemptyIC closedA closedB closedC in
theorem functional_reverse_output (s : C124Represented.Corner D E F H H0)
    (A : Bridge s.A s.B s.C s.b (cornerColumn s) MA RA)
    (B : Bridge s.B s.A s.C s.b (cornerColumn s) MB RB)
    (C : Bridge s.C s.A s.B s.b (cornerColumn s) MC RC)
    (hMAB : Commutes MA MB) (hMAC : Commutes MA MC) (hMBC : Commutes MB MC)
    (hRAB : Commutes RA RB) (hRAC : Commutes RA RC) (hRBC : Commutes RB RC)
    (σ : CStarMatrix D D ℂ) (τ : CStarMatrix E E ℂ) (υ : CStarMatrix F F ℂ)
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hυ : 0 ≤ υ)
    (htrσ : (∑ a, σ a a) = 1) (htrτ : (∑ b, τ b b) = 1) (htrυ : (∑ c, υ c c) = 1)
    (ζ : (H0 →L[ℂ] H0) →P[ℂ] ℂ) (a : Protocol IA H0 RA) (b : Protocol IB H0 RB)
    (c : Protocol IC H0 RC) :
    outputMatrix (fixedLift A.j a) (fixedLift B.j b) (fixedLift C.j c)
      (productEvaluation s σ τ υ ζ) = outputMatrix a b c ζ.toContinuousLinearMap := by
  exact C124Operational.functional_reverse_output s A B C hMAB hMAC hMBC hRAB hRAC hRBC
    σ τ υ hσ hτ hυ htrσ htrτ htrυ ζ a b c

end BothDirections

section FunctionalProductCore
variable {I D E F H H0 : Type*}
  [Fintype I] [DecidableEq I] [nonemptyI : Nonempty I]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  [Fintype F] [DecidableEq F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
  {MA MB MC : StarSubalgebra ℂ (H →L[ℂ] H)}
  {RA RB RC : StarSubalgebra ℂ (H0 →L[ℂ] H0)}
  [closedA : IsClosed (RA : Set (H0 →L[ℂ] H0))] [closedB : IsClosed (RB : Set (H0 →L[ℂ] H0))]
  [closedC : IsClosed (RC : Set (H0 →L[ℂ] H0))]

include nonemptyI closedA closedB closedC in
theorem product_core_functional_operational_equality (s : C124Represented.Corner D E F H H0)
    (A : Bridge s.A s.B s.C s.b (cornerColumn s) MA RA)
    (B : Bridge s.B s.A s.C s.b (cornerColumn s) MB RB)
    (C : Bridge s.C s.A s.B s.b (cornerColumn s) MC RC)
    (hMAB : Commutes MA MB) (hMAC : Commutes MA MC) (hMBC : Commutes MB MC)
    (hRAB : Commutes RA RB) (hRAC : Commutes RA RC) (hRBC : Commutes RB RC)
    (σ : CStarMatrix D D ℂ) (τ : CStarMatrix E E ℂ) (υ : CStarMatrix F F ℂ)
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hυ : 0 ≤ υ)
    (htrσ : (∑ a, σ a a) = 1) (htrτ : (∑ b, τ b b) = 1) (htrυ : (∑ c, υ c c) = 1)
    (ζ : (H0 →L[ℂ] H0) →P[ℂ] ℂ) (hζ : ζ 1 = 1) :
    operationalQ (I := I) MA MB MC (productEvaluation s σ τ υ ζ) ≤
        operationalQ (I := I) RA RB RC ζ.toContinuousLinearMap ∧
      operationalQ (I := I) RA RB RC ζ.toContinuousLinearMap ≤
        operationalQ (I := I) MA MB MC (productEvaluation s σ τ υ ζ) ∧
      operationalQ (I := I) MA MB MC (productEvaluation s σ τ υ ζ) =
        operationalQ (I := I) RA RB RC ζ.toContinuousLinearMap := by
  exact C124Operational.product_core_functional_operational_equality (I := I) s A B C hMAB hMAC hMBC hRAB hRAC hRBC
    σ τ υ hσ hτ hυ htrσ htrτ htrυ ζ hζ

end FunctionalProductCore

end C124Operational.Palomar
