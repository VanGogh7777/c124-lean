module

public import C124FunctionalGHZ

@[expose] public section

noncomputable section
open scoped BigOperators CStarAlgebra ComplexOrder InnerProductSpace
open ContinuousLinearMap

namespace C124Operational
variable {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section ActualOutput
variable {IA IB IC : Type*}
  [Fintype IA] [DecidableEq IA] [Fintype IB] [DecidableEq IB]
  [Fintype IC] [DecidableEq IC]
  {RA RB RC : StarSubalgebra ℂ (H →L[ℂ] H)}

/-- The unchanged actual ordered product-unitary column, evaluated in ζ. -/
def functionalOutputDensity (a : Protocol IA H RA) (b : Protocol IB H RB)
    (c : Protocol IC H RC) (ζ : (H →L[ℂ] H) →P[ℂ] ℂ) :
    Matrix (IA × IB × IC) (IA × IB × IC) ℂ :=
  functionalColumnDensity (jointCoefficient a b c) ζ

theorem functionalOutputDensity_pairing
    (hAB : Commutes RA RB) (hAC : Commutes RA RC) (hBC : Commutes RB RC)
    (a : Protocol IA H RA) (b : Protocol IB H RB) (c : Protocol IC H RC)
    (ζ : (H →L[ℂ] H) →P[ℂ] ℂ) (p q : IA × IB × IC) :
    functionalOutputDensity a b c ζ p q = ζ
      (a.map (C124UCP.matrixUnit q.1 p.1) *
        b.map (C124UCP.matrixUnit q.2.1 p.2.1) *
        c.map (C124UCP.matrixUnit q.2.2 p.2.2)) := by
  rw [functionalOutputDensity, functionalColumnDensity,
    jointCoefficient_gram hAB hAC hBC]

theorem functionalOutputDensity_physical
    (a : Protocol IA H RA) (b : Protocol IB H RB) (c : Protocol IC H RC)
    (ζ : (H →L[ℂ] H) →P[ℂ] ℂ) (p q : IA × IB × IC) :
    functionalOutputDensity a b c ζ p q = ζ
      ((jointBlankEmbedding a b c).adjoint ∘L (jointController a b c).adjoint ∘L
        jointOutputUnit a b c q p ∘L jointController a b c ∘L jointBlankEmbedding a b c) := by
  rw [jointOutput_compression]
  rfl

theorem functionalOutputDensity_state
    (hAB : Commutes RA RB) (hAC : Commutes RA RC) (hBC : Commutes RB RC)
    (a : Protocol IA H RA) (b : Protocol IB H RB) (c : Protocol IC H RC)
    (ζ : (H →L[ℂ] H) →P[ℂ] ℂ) (hζ : ζ 1 = 1) :
    (functionalOutputDensity a b c ζ).PosSemidef ∧
      (functionalOutputDensity a b c ζ).trace = 1 :=
  functionalColumnDensity_state _ ζ hζ (jointCoefficient_normalized hAB hAC hBC a b c)
end ActualOutput

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  {SA SB SC : StarSubalgebra ℂ (H →L[ℂ] H)}

def functionalFidelity (a : Protocol I H SA) (b : Protocol I H SB)
    (c : Protocol I H SC) (ζ : (H →L[ℂ] H) →P[ℂ] ℂ) : ℝ :=
  ghzFidelity (functionalOutputDensity a b c ζ)

theorem functionalFidelity_bounds
    (hAB : Commutes SA SB) (hAC : Commutes SA SC) (hBC : Commutes SB SC)
    (a : Protocol I H SA) (b : Protocol I H SB) (c : Protocol I H SC)
    (ζ : (H →L[ℂ] H) →P[ℂ] ℂ) (hζ : ζ 1 = 1) :
    0 ≤ functionalFidelity a b c ζ ∧ functionalFidelity a b c ζ ≤ 1 :=
  functionalGHZFidelity_bounds _ ζ hζ (jointCoefficient_normalized hAB hAC hBC a b c)

/-- Independently all concrete protocols, before any comparison construction. -/
def functionalOperationalValues
    (SA SB SC : StarSubalgebra ℂ (H →L[ℂ] H))
    (ζ : (H →L[ℂ] H) →P[ℂ] ℂ) : Set ℝ :=
  Set.range (fun t : Protocol I H SA × Protocol I H SB × Protocol I H SC =>
    functionalFidelity t.1 t.2.1 t.2.2 ζ)

def functionalOperationalQ
    (SA SB SC : StarSubalgebra ℂ (H →L[ℂ] H))
    (ζ : (H →L[ℂ] H) →P[ℂ] ℂ) : ℝ :=
  sSup (functionalOperationalValues (I := I) SA SB SC ζ)

theorem functionalOperationalValues_nonempty
    (SA SB SC : StarSubalgebra ℂ (H →L[ℂ] H))
    (ζ : (H →L[ℂ] H) →P[ℂ] ℂ) :
    (functionalOperationalValues (I := I) SA SB SC ζ).Nonempty := by
  exact ⟨_, ⟨(Protocol.identity SA,Protocol.identity SB,Protocol.identity SC),rfl⟩⟩

theorem functionalOperationalValues_bounded
    (hAB : Commutes SA SB) (hAC : Commutes SA SC) (hBC : Commutes SB SC)
    (ζ : (H →L[ℂ] H) →P[ℂ] ℂ) (hζ : ζ 1 = 1) :
    BddAbove (functionalOperationalValues (I := I) SA SB SC ζ) := by
  refine ⟨1,?_⟩
  rintro x ⟨⟨a,b,c⟩,rfl⟩
  exact (functionalFidelity_bounds hAB hAC hBC a b c ζ hζ).2

end C124Operational
