module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Algebra.Order.Chebyshev

/-! Finite represented-core operational equality and finite-core operator domination in C124 v0.4. -/

@[expose] public section
noncomputable section
open scoped BigOperators CStarAlgebra ComplexOrder InnerProductSpace
open ContinuousLinearMap

namespace C124

open scoped InnerProduct

variable {I H : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev Core (I H : Type*) := PiLp 2 (fun _ : I => H)

def coreInj (i : I) : H →L[ℂ] Core I H :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : I => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℂ (fun _ : I => H) i)

/-- Finite-core partial trace: sum of the actual bounded diagonal blocks. -/
def corePartialTrace (T : Core I H →L[ℂ] Core I H) : H →L[ℂ] H :=
  ∑ i, (coreInj i).adjoint ∘L T ∘L coreInj i

/-- The bounded block-diagonal operator representing I_core tensor S. -/
def coreLift (S : H →L[ℂ] H) : Core I H →L[ℂ] Core I H :=
  ∑ i, coreInj i ∘L S ∘L (coreInj i).adjoint

/-- The operator tau_core tensor S for tau_core = I_core/d.
Its block-diagonal realization is explicit; no residual finite-dimensional assumption. -/
def normalizedCoreLift (S : H →L[ℂ] H) : Core I H →L[ℂ] Core I H :=
  (Fintype.card I : ℂ)⁻¹ • coreLift S

end C124

namespace C124Represented

variable {D E F H H0 : Type*} [Fintype D] [DecidableEq D]
  [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
/-- The primitive finite columns of an actual represented matrix-unit family. -/
structure Columns (D H : Type*) [DecidableEq D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  q : H →L[ℂ] H
  q_star : star q = q
  q_sq : q * q = q
  v : D → H →L[ℂ] H
  gram : ∀ a b, star (v a) * v b = if a = b then q else 0
  right_q : ∀ a, v a * q = v a

structure Cross (X : Columns D H) (Y : Columns E H) : Prop where
  qq : Commute X.q Y.q
  qv : ∀ b, Commute X.q (Y.v b)
  vq : ∀ a, Commute (X.v a) Y.q
  vv : ∀ a b, Commute (X.v a) (Y.v b)
  sv : ∀ a b, Commute (star (X.v a)) (Y.v b)

structure Corner (D E F H H0 : Type*) [DecidableEq D] [DecidableEq E] [DecidableEq F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0] where
  A : Columns D H
  B : Columns E H
  C : Columns F H
  AB : Cross A B
  AC : Cross A C
  BC : Cross B C
  base : H0 →ₗᵢ[ℂ] H
  range_base : LinearMap.range base.toContinuousLinearMap.toLinearMap =
    (A.q * (B.q * C.q)).toLinearMap.range

def Corner.b (s : Corner D E F H H0) : H0 →L[ℂ] H := s.base.toContinuousLinearMap

def columnsAtBase (X : Columns D H) (b : H0 →L[ℂ] H) : D → H0 →L[ℂ] H :=
  fun a => X.v a ∘L b

def localBlocks (X : Columns D H) (b : H0 →L[ℂ] H) (T : H →L[ℂ] H) :
    CStarMatrix D D (H0 →L[ℂ] H0) :=
  CStarMatrix.ofMatrix fun a r => (columnsAtBase X b a).adjoint ∘L T ∘L
    columnsAtBase X b r
/-- Exactly other-core locality: no own support, original controller or output premise. -/
def Local (X : Columns D H) (T : H →L[ℂ] H) : Prop :=
  Commute T X.q ∧ ∀ a, Commute T (X.v a) ∧ Commute T (star (X.v a))

def sandwichMap (L R : H0 →L[ℂ] H) : (H →L[ℂ] H) →L[ℂ] (H0 →L[ℂ] H0) :=
  (compL ℂ H0 H H0 L.adjoint).comp ((compL ℂ H0 H H).flip R)

end C124Represented

namespace C124Operational

variable {I H H0 : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
/-- The concrete operational class has a positive finite work dimension and a
two-sided unitary matrix over the fixed local algebra. There are no output,
positivity, compression, lift or optimization identities in its fields. -/
structure Protocol (I H : Type*) [Fintype I] [DecidableEq I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : StarSubalgebra ℂ (H →L[ℂ] H)) where
  work : ℕ
  work_pos : 0 < work
  β : I × Fin work → ℂ
  β_unit : ∑ t, star (β t) * β t = 1
  U : CStarMatrix (I × Fin work) (I × Fin work) R
  unit_left : star U * U = 1
  unit_right : U * star U = 1

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}
/-- Actual final column in the same local algebra, including the arbitrary scalar blank. -/
def Protocol.coefficient (p : Protocol I H R) (k : Fin p.work) (i : I) : R :=
  ∑ t, p.β t • p.U (i,k) t
/-- Fixed elementwise commutation of the actual local algebras. -/
def Commutes (R S : StarSubalgebra ℂ (H →L[ℂ] H)) : Prop :=
  ∀ r : R, ∀ s : S, Commute (r : H →L[ℂ] H) (s : H →L[ℂ] H)
/-- The literal GHZ overlap Re[(1/d) sum_ij rho(iii,jjj)]. -/
def ghzFidelity (ρ : Matrix (I × I × I) (I × I × I) ℂ) : ℝ :=
  (Fintype.card I : ℝ)⁻¹ * (∑ i, ∑ j, ρ (i,i,i) (j,j,j)).re

section Joint
variable {IA IB IC : Type*}
  [Fintype IA] [DecidableEq IA] [Fintype IB] [DecidableEq IB]
  [Fintype IC] [DecidableEq IC]
  {RA RB RC : StarSubalgebra ℂ (H →L[ℂ] H)}
/-- The actual ordered product of the three local final-column coefficients. -/
def jointCoefficient (a : Protocol IA H RA) (b : Protocol IB H RB)
    (c : Protocol IC H RC) (k : Fin a.work × Fin b.work × Fin c.work)
    (p : IA × IB × IC) : H →L[ℂ] H :=
  (a.coefficient k.1 p.1 : H →L[ℂ] H) * b.coefficient k.2.1 p.2.1 *
    c.coefficient k.2.2 p.2.2

end Joint
section Lift
variable {R : StarSubalgebra ℂ (H0 →L[ℂ] H0)}
  {M : StarSubalgebra ℂ (H →L[ℂ] H)}

theorem matrix_map_one {A B T : Type*} [Fintype T] [DecidableEq T]
    [Semiring A] [StarRing A] [Algebra ℂ A] [Semiring B] [StarRing B] [Algebra ℂ B]
    (j : A →⋆ₐ[ℂ] B) :
    (CStarMatrix.mapₙₐ j.toNonUnitalStarAlgHom) (1 : CStarMatrix T T A) = 1 := by
  apply CStarMatrix.ext
  intro a b
  by_cases h : a = b <;> simp [CStarMatrix.map_apply, CStarMatrix.one_apply, h]

end Lift
section Bridge
variable {D E F P : Type*} [Fintype D] [DecidableEq D]
  [DecidableEq E] [DecidableEq F]
/-- Honest source spatial interfaces, fixed before a protocol or output size.
Only local structural range, other-core locality and the fixed residual action
are fields. No protocol, positivity, lift, output or q identity is a field. -/
structure Bridge (X : C124Represented.Columns D H) (Y : C124Represented.Columns E H)
    (Z : C124Represented.Columns F H) (b : H0 →L[ℂ] H) (W : P → H0 →L[ℂ] H)
    (M : StarSubalgebra ℂ (H →L[ℂ] H)) (R : StarSubalgebra ℂ (H0 →L[ℂ] H0)) where
  localY : ∀ T : M, C124Represented.Local Y (T : H →L[ℂ] H)
  localZ : ∀ T : M, C124Represented.Local Z (T : H →L[ℂ] H)
  entries : ∀ T : M, ∀ a r : D,
    C124Represented.localBlocks X b (T : H →L[ℂ] H) a r ∈ R
  j : R →⋆ₐ[ℂ] M
  intertwines : ∀ r : R, ∀ p : P,
    (j r : H →L[ℂ] H) ∘L W p = W p ∘L (r : H0 →L[ℂ] H0)

end Bridge
end C124Operational

namespace C124Operational.Palomar

section State
variable {D E F H H0 : Type*} [Fintype D] [DecidableEq D]
  [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
/-- Ordered product of the three represented core columns at the residual base. -/
def cornerColumn (s : C124Represented.Corner D E F H H0)
    (p : D × E × F) : H0 →L[ℂ] H :=
  (s.A.v p.1 * (s.B.v p.2.1 * s.C.v p.2.2)) ∘L s.b
/-- Evaluation of the product of the three finite densities with the residual functional. -/
def productEvaluation (s : C124Represented.Corner D E F H H0)
    (σ : CStarMatrix D D ℂ) (τ : CStarMatrix E E ℂ) (υ : CStarMatrix F F ℂ)
    (ζ : (H0 →L[ℂ] H0) →P[ℂ] ℂ) : (H →L[ℂ] H) →L[ℂ] ℂ :=
  ∑ p : D × E × F, ∑ q : D × E × F,
    (σ q.1 p.1 * (τ q.2.1 p.2.1 * υ q.2.2 p.2.2)) •
      ζ.toContinuousLinearMap.comp
        (C124Represented.sandwichMap (cornerColumn s p) (cornerColumn s q))

end State
section Output
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {IA IB IC : Type*} [Fintype IA] [DecidableEq IA] [Fintype IB] [DecidableEq IB]
  [Fintype IC] [DecidableEq IC]
  {RA RB RC : StarSubalgebra ℂ (H →L[ℂ] H)}
/-- Full ordered Gram output matrix of the three concrete protocols. -/
def outputMatrix (a : Protocol IA H RA) (b : Protocol IB H RB) (c : Protocol IC H RC)
    (ζ : (H →L[ℂ] H) →L[ℂ] ℂ) : Matrix (IA × IB × IC) (IA × IB × IC) ℂ :=
  fun p q => ζ (∑ k : Fin a.work × Fin b.work × Fin c.work,
    star (jointCoefficient a b c k q) * jointCoefficient a b c k p)

end Output
section Supremum
variable {I H : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
/-- GHZ fidelity supremum over every concrete finite local protocol triple. -/
def operationalQ (SA SB SC : StarSubalgebra ℂ (H →L[ℂ] H))
    (ζ : (H →L[ℂ] H) →L[ℂ] ℂ) : ℝ :=
  sSup (Set.range (fun t : Protocol I H SA × Protocol I H SB × Protocol I H SC =>
    ghzFidelity (outputMatrix t.1 t.2.1 t.2.2 ζ)))

end Supremum
section Lift
variable {I H H0 : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
  {R : StarSubalgebra ℂ (H0 →L[ℂ] H0)} {M : StarSubalgebra ℂ (H →L[ℂ] H)}

theorem fixedLift_unit_left (j : R →⋆ₐ[ℂ] M) (p : Protocol I H0 R) :
    star ((CStarMatrix.mapₙₐ j.toNonUnitalStarAlgHom) p.U) *
      (CStarMatrix.mapₙₐ j.toNonUnitalStarAlgHom) p.U = 1 := by
  rw [← map_star, ← map_mul, p.unit_left, matrix_map_one]

theorem fixedLift_unit_right (j : R →⋆ₐ[ℂ] M) (p : Protocol I H0 R) :
    (CStarMatrix.mapₙₐ j.toNonUnitalStarAlgHom) p.U *
      star ((CStarMatrix.mapₙₐ j.toNonUnitalStarAlgHom) p.U) = 1 := by
  rw [← map_star, ← map_mul, p.unit_right, matrix_map_one]
/-- Entrywise fixed embedding with the original work type and blank. -/
def fixedLift (j : R →⋆ₐ[ℂ] M) (p : Protocol I H0 R) : Protocol I H M where
  work := p.work
  work_pos := p.work_pos
  β := p.β
  β_unit := p.β_unit
  U := (CStarMatrix.mapₙₐ j.toNonUnitalStarAlgHom) p.U
  unit_left := fixedLift_unit_left j p
  unit_right := fixedLift_unit_right j p

end Lift
end C124Operational.Palomar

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
  sorry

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
  sorry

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
  sorry

end FunctionalProductCore
end C124Operational.Palomar

namespace C124

open scoped InnerProduct

variable {I H : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem finite_core_domination (T : Core I H →L[ℂ] Core I H) (hT : 0 ≤ T) :
    T ≤ (Fintype.card I : ℂ) • coreLift (corePartialTrace T) := by sorry

theorem finite_core_domination_normalized [Nonempty I]
    (T : Core I H →L[ℂ] Core I H) (hT : 0 ≤ T) :
    T ≤ (Fintype.card I : ℂ) ^ 2 • normalizedCoreLift (corePartialTrace T) := by sorry

end C124
