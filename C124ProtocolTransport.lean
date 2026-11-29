module

public import C124ProtocolRealization
public import OperationalModel

@[expose] public section

noncomputable section
open scoped BigOperators CStarAlgebra ComplexOrder InnerProductSpace
open ContinuousLinearMap

namespace C124Operational
variable {I H H0 : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]

section Lift
variable {R : StarSubalgebra ℂ (H0 →L[ℂ] H0)}
  {M : StarSubalgebra ℂ (H →L[ℂ] H)}

/-- Entrywise fixed original-local lift, with unchanged finite work and blank. -/
def Protocol.lift (j : R →⋆ₐ[ℂ] M) (p : Protocol I H0 R) : Protocol I H M where
  work := p.work
  work_pos := p.work_pos
  β := p.β
  β_unit := p.β_unit
  U := (CStarMatrix.mapₙₐ j.toNonUnitalStarAlgHom) p.U
  unit_left := by
    rw [← map_star, ← map_mul, p.unit_left, matrix_map_one]
  unit_right := by
    rw [← map_star, ← map_mul, p.unit_right, matrix_map_one]

theorem Protocol.lift_coefficient (j : R →⋆ₐ[ℂ] M) (p : Protocol I H0 R)
    (k : Fin p.work) (i : I) : (p.lift j).coefficient k i = j (p.coefficient k i) := by
  change (∑ t, p.β t • j (p.U (i,k) t)) = j (∑ t, p.β t • p.U (i,k) t)
  simp only [map_sum, map_smul]

def Protocol.localObservable (p : Protocol I H0 R) (i j : I) : R :=
  ∑ k, star (p.coefficient k i) * p.coefficient k j

theorem Protocol.map_localObservable (p : Protocol I H0 R) (i j : I) :
    p.map (C124UCP.matrixUnit i j) = R.subtype (p.localObservable i j) := by
  rw [p.map_matrixUnit]
  simp only [Protocol.localObservable, map_sum, map_star, map_mul,
    StarSubalgebra.subtype_apply]

theorem Protocol.lift_localObservable (j : R →⋆ₐ[ℂ] M) (p : Protocol I H0 R)
    (i l : I) : (p.lift j).localObservable i l = j (p.localObservable i l) := by
  simp only [Protocol.localObservable, map_sum, map_mul, map_star]
  change (∑ k : Fin p.work, star ((p.lift j).coefficient k i) * (p.lift j).coefficient k l) = _
  apply Finset.sum_congr rfl
  intro k _
  rw [Protocol.lift_coefficient j p k i, Protocol.lift_coefficient j p k l]

theorem Protocol.lift_map (j : R →⋆ₐ[ℂ] M) (p : Protocol I H0 R) (i l : I) :
    (p.lift j).map (C124UCP.matrixUnit i l) = M.subtype (j (p.localObservable i l)) := by
  rw [Protocol.map_localObservable, Protocol.lift_localObservable]
end Lift

section Bridge
variable {D E F P : Type*} [Fintype D] [DecidableEq D]
  [DecidableEq E] [DecidableEq F]

variable {X : C124Represented.Columns D H} {Y : C124Represented.Columns E H}
  {Z : C124Represented.Columns F H} {b : H0 →L[ℂ] H} {W : P → H0 →L[ℂ] H}
  {M : StarSubalgebra ℂ (H →L[ℂ] H)} {R : StarSubalgebra ℂ (H0 →L[ℂ] H0)}

theorem Bridge.protocol_entryRange (s : Bridge X Y Z b W M R) (p : Protocol I H M)
    [IsClosed (R : Set (H0 →L[ℂ] H0))] :
    C124Compression.EntryRange R (C124Represented.synthesis
      (C124Represented.columnsAtBase X b)) p.map := by
  intro x a r
  rw [C124Represented.synthesis_inj, C124Represented.synthesis_inj]
  exact s.entries ⟨p.map x, p.map_mem x⟩ a r

theorem Bridge.lift_intertwines (s : Bridge X Y Z b W M R)
    (p : Protocol I H0 R) (i j : I) (a : P) :
    (p.lift s.j).map (C124UCP.matrixUnit i j) ∘L W a =
      W a ∘L p.map (C124UCP.matrixUnit i j) := by
  rw [Protocol.lift_map, p.map_localObservable]
  exact s.intertwines (p.localObservable i j) a

section Averaged
variable [IsClosed (R : Set (H0 →L[ℂ] H0))]
local instance bridgeResidualOrder : PartialOrder R := CStarAlgebra.spectralOrder R
local instance bridgeResidualStarOrder : StarOrderedRing R := CStarAlgebra.spectralOrderedRing R

def Bridge.average (s : Bridge X Y Z b W M R) (p : Protocol I H M)
    (σ : CStarMatrix D D ℂ) (hσ : 0 ≤ σ) : CStarMatrix I I ℂ →CP R :=
  C124Density.averagedCP σ hσ
    (C124Compression.compressedCP R (C124Represented.synthesis
      (C124Represented.columnsAtBase X b)) p.map (s.protocol_entryRange p))

theorem Bridge.average_one (s : Bridge X Y Z b W M R) (p : Protocol I H M)
    (hb : b.adjoint ∘L b = 1) (hq : X.q ∘L b = b)
    (σ : CStarMatrix D D ℂ) (hσ : 0 ≤ σ) (htr : (∑ a, σ a a) = 1) :
    s.average p σ hσ 1 = 1 := by
  apply C124Density.averaged_one σ hσ htr
  apply C124Compression.compressed_one R _ p.map (s.protocol_entryRange p) p.action.map_one
  exact C124Represented.synthesis_adjoint_self _
    (C124Represented.columnsAtBase_gram X b hb hq)

theorem Bridge.average_formula (s : Bridge X Y Z b W M R) (p : Protocol I H M)
    (σ : CStarMatrix D D ℂ) (hσ : 0 ≤ σ) (x : CStarMatrix I I ℂ) :
    (s.average p σ hσ x : H0 →L[ℂ] H0) =
      C124Density.densityLinear σ (C124Represented.localBlocks X b (p.map x)) := by
  rw [C124Represented.density_compressed_sum X b R p.map (s.protocol_entryRange p) σ x]
  change R.subtype (∑ a, ∑ r, σ r a •
    C124Compression.compressedCP R (C124Represented.synthesis
      (C124Represented.columnsAtBase X b)) p.map (s.protocol_entryRange p) x a r) = _
  simp only [map_sum, map_smul, StarSubalgebra.subtype_apply]
  rfl

/-- Forward EVERY concrete original protocol: an actual same-R averaged CP map
and an actual finite-unitary protocol with every unchanged-map coefficient. -/
theorem Bridge.forward_protocol (s : Bridge X Y Z b W M R) (p : Protocol I H M)
    (i₀ : I) (hb : b.adjoint ∘L b = 1) (hq : X.q ∘L b = b)
    (σ : CStarMatrix D D ℂ) (hσ : 0 ≤ σ) (htr : (∑ a, σ a a) = 1) :
    ∃ q : Protocol I H0 R, ∀ i j,
      q.map (C124UCP.matrixUnit i j) =
        C124Density.densityLinear σ (C124Represented.localBlocks X b
          (p.map (C124UCP.matrixUnit i j))) := by
  obtain ⟨q,hqmap⟩ := ucp_protocol_realization (R := R) (H := H0) i₀ (s.average p σ hσ)
    (s.average_one p hb hq σ hσ htr)
  exact ⟨q, fun i j => (hqmap i j).trans (s.average_formula p σ hσ _)⟩
end Averaged
end Bridge

end C124Operational
