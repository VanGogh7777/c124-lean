module

public import C124ProductProtocol

@[expose] public section

noncomputable section
open scoped BigOperators CStarAlgebra ComplexOrder InnerProductSpace
open ContinuousLinearMap

namespace C124Operational
variable {I K H : Type*} [Fintype I] [DecidableEq I]
  [Fintype K] [DecidableEq K] [Nonempty K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R : StarSubalgebra ℂ (H →L[ℂ] H)}

/-- Reindex arbitrary finite nonempty local work to the fixed Nat-indexed class. -/
def Protocol.ofFinite (β : I × K → ℂ) (hβ : ∑ t, star (β t) * β t = 1)
    (U : CStarMatrix (I × K) (I × K) R)
    (hU : star U * U = 1 ∧ U * star U = 1) : Protocol I H R where
  work := Fintype.card K
  work_pos := Fintype.card_pos
  β t := β ((Equiv.prodCongr (Equiv.refl I) (Fintype.equivFin K)).symm t)
  β_unit := by
    let e := Equiv.prodCongr (Equiv.refl I) (Fintype.equivFin K)
    change (∑ t, star (β (e.symm t)) * β (e.symm t)) = 1
    calc
      _ = ∑ t : I × K, star (β t) * β t := e.symm.sum_comp _
      _ = 1 := hβ
  U := CStarMatrix.reindexₐ ℂ R (Equiv.prodCongr (Equiv.refl I) (Fintype.equivFin K)) U
  unit_left := by rw [← map_star, ← map_mul, hU.1, map_one]
  unit_right := by rw [← map_star, ← map_mul, hU.2, map_one]

theorem Protocol.ofFinite_coefficient (β : I × K → ℂ)
    (hβ : ∑ t, star (β t) * β t = 1) (U : CStarMatrix (I × K) (I × K) R)
    (hU : star U * U = 1 ∧ U * star U = 1) (k : Fin (Fintype.card K)) (i : I) :
    (Protocol.ofFinite β hβ U hU).coefficient k i =
      ∑ t : I × K, β t • U (i,(Fintype.equivFin K).symm k) t := by
  let e := Equiv.prodCongr (Equiv.refl I) (Fintype.equivFin K)
  change (∑ t : I × Fin (Fintype.card K),
    β (e.symm t) • U (i,(Fintype.equivFin K).symm k) (e.symm t)) = _
  exact e.symm.sum_comp
    (fun t : I × K => β t • U (i,(Fintype.equivFin K).symm k) t)

theorem Protocol.ofFinite_map (β : I × K → ℂ)
    (hβ : ∑ t, star (β t) * β t = 1) (U : CStarMatrix (I × K) (I × K) R)
    (hU : star U * U = 1 ∧ U * star U = 1) (i j : I) :
    (Protocol.ofFinite β hβ U hU).map (C124UCP.matrixUnit i j) =
      ∑ k : K, star (R.subtype (∑ t : I × K, β t • U (i,k) t)) *
        R.subtype (∑ t : I × K, β t • U (j,k) t) := by
  let p : Protocol I H R := Protocol.ofFinite β hβ U hU
  let f : K → R := fun k => ∑ t : I × K, β t • U (i,k) t
  let g : K → R := fun k => ∑ t : I × K, β t • U (j,k) t
  have hi (k : Fin (Fintype.card K)) : p.coefficient k i = f ((Fintype.equivFin K).symm k) :=
    Protocol.ofFinite_coefficient β hβ U hU k i
  have hj (k : Fin (Fintype.card K)) : p.coefficient k j = g ((Fintype.equivFin K).symm k) :=
    Protocol.ofFinite_coefficient β hβ U hU k j
  change p.map (C124UCP.matrixUnit i j) = ∑ k : K, star (R.subtype (f k)) * R.subtype (g k)
  rw [Protocol.map_matrixUnit]
  calc
    _ = ∑ k : Fin (Fintype.card K),
        star (R.subtype (f ((Fintype.equivFin K).symm k))) *
          R.subtype (g ((Fintype.equivFin K).symm k)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hi k, hj k]
      rfl
    _ = _ := (Fintype.equivFin K).symm.sum_comp
      (fun k : K => star (R.subtype (f k)) * R.subtype (g k))

section Operator
variable [IsClosed (R : Set (H →L[ℂ] H))]
local instance residualOrder : PartialOrder R := CStarAlgebra.spectralOrder R
local instance residualStarOrder : StarOrderedRing R := CStarAlgebra.spectralOrderedRing R

def localOperatorMatrix (V : C124.Core (I × K) H →L[ℂ] C124.Core (I × K) H)
    (hVR : ∀ t u : I × K, C124Compression.operatorMatrix V t u ∈ R) :
    CStarMatrix (I × K) (I × K) R :=
  CStarMatrix.ofMatrix fun (t u : I × K) =>
    (⟨C124Compression.operatorMatrix V t u, hVR t u⟩ : R)

theorem localOperatorMatrix_representation
    (V : C124.Core (I × K) H →L[ℂ] C124.Core (I × K) H)
    (hVR : ∀ t u : I × K, C124Compression.operatorMatrix V t u ∈ R) :
    C124Block.residualBlockHom R (localOperatorMatrix V hVR) = V := by
  change C124Block.blockOperator (C124Compression.operatorMatrix V) = V
  exact C124Compression.blockOperator_operatorMatrix V

theorem localOperatorMatrix_unitary
    (V : C124.Core (I × K) H →L[ℂ] C124.Core (I × K) H)
    (hVR : ∀ t u : I × K, C124Compression.operatorMatrix V t u ∈ R)
    (hV : V.adjoint ∘L V = 1 ∧ V ∘L V.adjoint = 1) :
    star (localOperatorMatrix V hVR) * localOperatorMatrix V hVR = 1 ∧
      localOperatorMatrix V hVR * star (localOperatorMatrix V hVR) = 1 := by
  constructor
  · apply C124Block.residualBlockHom_injective R
    rw [map_mul, map_star, localOperatorMatrix_representation, C124Block.residualBlockHom_one]
    exact hV.1
  · apply C124Block.residualBlockHom_injective R
    rw [map_mul, map_star, localOperatorMatrix_representation, C124Block.residualBlockHom_one]
    exact hV.2

def basisProtocol (i₀ : I) (k₀ : K)
    (V : C124.Core (I × K) H →L[ℂ] C124.Core (I × K) H)
    (hVR : ∀ t u : I × K, C124Compression.operatorMatrix V t u ∈ R)
    (hV : V.adjoint ∘L V = 1 ∧ V ∘L V.adjoint = 1) : Protocol I H R :=
  Protocol.ofFinite (fun t => if t = (i₀,k₀) then 1 else 0)
    (by simp) (localOperatorMatrix V hVR) (localOperatorMatrix_unitary V hVR hV)

theorem operator_basis_column
    (V : C124.Core (I × K) H →L[ℂ] C124.Core (I × K) H) (e : I × K) :
    V ∘L C124.coreInj e = C124.finiteColumn
      (fun t : I × K => (C124.coreInj t).adjoint ∘L V ∘L C124.coreInj e) := by
  ext x t
  simp

theorem basisProtocol_map (i₀ : I) (k₀ : K)
    (V : C124.Core (I × K) H →L[ℂ] C124.Core (I × K) H)
    (hVR : ∀ t u : I × K, C124Compression.operatorMatrix V t u ∈ R)
    (hV : V.adjoint ∘L V = 1 ∧ V ∘L V.adjoint = 1) (i j : I) :
    (basisProtocol i₀ k₀ V hVR hV).map (C124UCP.matrixUnit i j) =
      (C124.coreInj (i₀,k₀)).adjoint ∘L V.adjoint ∘L
        (outputHom (I := I) (K := K) (H := H)) (C124UCP.matrixUnit i j) ∘L
          V ∘L C124.coreInj (i₀,k₀) := by
  rw [basisProtocol, Protocol.ofFinite_map]
  have hc : (C124.coreInj (i₀,k₀)).adjoint ∘L V.adjoint =
      (V ∘L C124.coreInj (i₀,k₀)).adjoint := by rw [adjoint_comp]
  rw [← comp_assoc (C124.coreInj (i₀,k₀)).adjoint V.adjoint, hc]
  simp only [comp_assoc]
  rw [operator_basis_column, outputHom_matrixUnit, finiteColumn_output_compression]
  apply Finset.sum_congr rfl
  intro k _
  simp only [ite_smul, one_smul, zero_smul]
  have hs (a : I × K) :
      (∑ t : I × K, if t = (i₀,k₀) then localOperatorMatrix V hVR a t else 0) =
        localOperatorMatrix V hVR a (i₀,k₀) := by simp
  rw [hs, hs]
  rfl

/-- Every actual UCP map into the same closed R has a protocol in the faithful
finite Nat-indexed class, obtained from the accepted local finite unitary. -/
theorem ucp_protocol_realization (i₀ : I) (φ : CStarMatrix I I ℂ →CP R) (hφ : φ 1 = 1) :
    ∃ p : Protocol I H R, ∀ i j, p.map (C124UCP.matrixUnit i j) =
      (φ (C124UCP.matrixUnit i j) : H →L[ℂ] H) := by
  obtain ⟨V,hV,hVR,hout⟩ := C124UCP.actual_ucp_finite_output_realization R i₀ φ hφ
  have hVR' : ∀ t u : I × Option I, C124Compression.operatorMatrix V t u ∈ R := by
    intro t u
    exact hVR t u
  refine ⟨basisProtocol i₀ (none : Option I) V hVR' hV, fun i j => ?_⟩
  rw [basisProtocol_map i₀ (none : Option I) V hVR' hV i j]
  rw [outputHom_matrixUnit]
  exact hout i j
end Operator

end C124Operational
