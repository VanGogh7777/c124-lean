module

public import C124FiniteVectorState

@[expose] public section

noncomputable section
open scoped BigOperators CStarAlgebra ComplexOrder InnerProductSpace
open ContinuousLinearMap

namespace C124Represented
variable {D E F I H H0 G : Type*} [Fintype D] [DecidableEq D]
  [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
  [Fintype I] [DecidableEq I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- The original physical blank and unrestricted two-sided controller, not a finite support map. -/
structure Action (I H G : Type*) [Fintype I] [DecidableEq I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] where
  blank : H →ₗᵢ[ℂ] G
  U : G →L[ℂ] G
  unit_left : U.adjoint ∘L U = 1
  unit_right : U ∘L U.adjoint = 1
  out : CStarMatrix I I ℂ →⋆ₐ[ℂ] (G →L[ℂ] G)

def Action.map (a : Action I H G) : CStarMatrix I I ℂ →CP (H →L[ℂ] H) :=
  originalCP a.blank a.U a.out

theorem Action.map_formula (a : Action I H G) (x) :
    a.map x = a.blank.toContinuousLinearMap.adjoint ∘L a.U.adjoint ∘L a.out x ∘L
      a.U ∘L a.blank.toContinuousLinearMap := originalCP_formula _ _ _ _

theorem Action.map_one (a : Action I H G) : a.map 1 = 1 :=
  originalCP_one _ _ _ a.unit_left

/-- Coefficient reconstruction gives the actual finite sum on H, not a stipulated test identity. -/
theorem Corner.represent_sum (s : Corner D E F H H0)
    (M : CStarMatrix (D × E × F) (D × E × F) (H0 →L[ℂ] H0)) :
    s.represent M = ∑ q, ∑ p, s.W p ∘L M p q ∘L (s.W q).adjoint := by
  have hrow (q) : (C124.coreInj q).adjoint ∘L s.J.adjoint = (s.W q).adjoint := by
    rw [← adjoint_comp, s.J_inj]
  have hcol (q) : s.J ∘L C124.finiteColumn (fun p => M p q) =
      ∑ p, s.W p ∘L M p q := by
    ext x
    simp only [comp_apply, C124.finiteColumn, sum_apply, map_sum]
    apply Finset.sum_congr rfl
    intro p _
    exact congrArg (fun L : H0 →L[ℂ] H => L (M p q x)) (s.J_inj p)
  ext x
  change s.J (C124Block.blockOperator M (s.J.adjoint x)) = _
  simp only [C124Block.blockOperator, sum_apply, comp_apply, map_sum]
  apply Finset.sum_congr rfl
  intro q _
  have hc := congrArg (fun L : H0 →L[ℂ] H =>
    L ((C124.coreInj q).adjoint (s.J.adjoint x))) (hcol q)
  simpa only [sum_apply, comp_apply, ← comp_apply (C124.coreInj q).adjoint s.J.adjoint,
    hrow] using hc

theorem Corner.test_sum (s : Corner D E F H H0)
    (KA : CStarMatrix D D ℂ) (KB : CStarMatrix E E ℂ) (KC : CStarMatrix F F ℂ)
    (S : H0 →L[ℂ] H0) :
    s.represent (testMatrix KA KB KC S) = ∑ q, ∑ p,
      (KA p.1 q.1 * KB p.2.1 q.2.1 * KC p.2.2 q.2.2) •
        (s.W p ∘L S ∘L (s.W q).adjoint) := by
  rw [s.represent_sum (testMatrix KA KB KC S)]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro p _
  change s.W p ∘L ((KA p.1 q.1 * KB p.2.1 q.2.1 * KC p.2.2 q.2.2) • S) ∘L
    (s.W q).adjoint = _
  simp only [comp_smul, smul_comp]

section SourcePairing
variable {IA IB IC GA GB GC : Type*}
  [Fintype IA] [DecidableEq IA] [Fintype IB] [DecidableEq IB] [Fintype IC] [DecidableEq IC]
  [NormedAddCommGroup GA] [InnerProductSpace ℂ GA] [CompleteSpace GA]
  [NormedAddCommGroup GB] [InnerProductSpace ℂ GB] [CompleteSpace GB]
  [NormedAddCommGroup GC] [InnerProductSpace ℂ GC] [CompleteSpace GC]

/-- Literal original observables, original H, constructed positive product state, original order.
Regional locality is explicitly required for this exact physical formula. -/
theorem Corner.original_output_pairing (s : Corner D E F H H0)
    (a : Action IA H GA) (b : Action IB H GB) (c : Action IC H GC)
    (σ : CStarMatrix D D ℂ) (τ : CStarMatrix E E ℂ) (υ : CStarMatrix F F ℂ)
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hυ : 0 ≤ υ)
    (ζ : (H0 →L[ℂ] H0) →P[ℂ] ℂ)
    (iA jA : IA) (iB jB : IB) (iC jC : IC)
    (hAB : Local s.B (a.map (C124UCP.matrixUnit iA jA)))
    (hAC : Local s.C (a.map (C124UCP.matrixUnit iA jA)))
    (hBA : Local s.A (b.map (C124UCP.matrixUnit iB jB)))
    (hBC : Local s.C (b.map (C124UCP.matrixUnit iB jB)))
    (hCA : Local s.A (c.map (C124UCP.matrixUnit iC jC)))
    (hCB : Local s.B (c.map (C124UCP.matrixUnit iC jC))) :
    s.productState σ τ υ hσ hτ hυ ζ
      (a.map (C124UCP.matrixUnit iA jA) * b.map (C124UCP.matrixUnit iB jB) *
        c.map (C124UCP.matrixUnit iC jC)) =
      ζ (C124Density.densityLinear σ (localBlocks s.A s.b (a.map (C124UCP.matrixUnit iA jA))) *
        C124Density.densityLinear τ (localBlocks s.B s.b (b.map (C124UCP.matrixUnit iB jB))) *
        C124Density.densityLinear υ (localBlocks s.C s.b (c.map (C124UCP.matrixUnit iC jC)))) :=
  s.productState_pairing σ τ υ hσ hτ hυ ζ _ _ _ hAB hAC hBA hBC hCA hCB

end SourcePairing

/-- Explicit join to the accepted SAME-R realization, with the finite state isometry DERIVED. -/
theorem columns_density_same_R (X : Columns D H) (b : H0 →L[ℂ] H)
    (hb : b.adjoint ∘L b = 1) (hq : X.q ∘L b = b)
    (R : StarSubalgebra ℂ (H0 →L[ℂ] H0)) [IsClosed (R : Set (H0 →L[ℂ] H0))]
    (i₀ : I) (a : Action I H G)
    (hR : C124Compression.EntryRange R (synthesis (columnsAtBase X b)) a.map)
    (σ : CStarMatrix D D ℂ) (hσ : 0 ≤ σ) (htrace : (∑ i, σ i i) = 1) :
    ∃ V : C124.Core (I × Option I) H0 →L[ℂ] C124.Core (I × Option I) H0,
      (V.adjoint ∘L V = ContinuousLinearMap.id ℂ _ ∧
        V ∘L V.adjoint = ContinuousLinearMap.id ℂ _) ∧
      (∀ i j, (C124.coreInj i).adjoint ∘L V ∘L C124.coreInj j ∈ R) ∧
      (∀ i j, (C124.coreInj (i₀,none)).adjoint ∘L V.adjoint ∘L
        C124.outputMatrixUnit i j ∘L V ∘L C124.coreInj (i₀,none) =
        C124Density.densityLinear σ (localBlocks X b (a.map (C124UCP.matrixUnit i j)))) := by
  have hE : (synthesis (columnsAtBase X b)).adjoint ∘L synthesis (columnsAtBase X b) =
      ContinuousLinearMap.id ℂ _ := synthesis_adjoint_self _ (columnsAtBase_gram X b hb hq)
  obtain ⟨V,hV,hVR,hout⟩ := C124Compression.original_compression_density_same_R_realization
    R i₀ (synthesis (columnsAtBase X b)) a.map hR a.map_one hE σ hσ htrace
  refine ⟨V,hV,hVR,fun i j => ?_⟩
  rw [hout]
  simp only [synthesis_inj]
  rfl

theorem density_compressed_sum (X : Columns D H) (b : H0 →L[ℂ] H)
    (R : StarSubalgebra ℂ (H0 →L[ℂ] H0)) [IsClosed (R : Set (H0 →L[ℂ] H0))]
    (Φ : CStarMatrix I I ℂ →CP (H →L[ℂ] H))
    (hR : C124Compression.EntryRange R (synthesis (columnsAtBase X b)) Φ)
    (σ : CStarMatrix D D ℂ) (x : CStarMatrix I I ℂ) :
    C124Density.densityLinear σ (localBlocks X b (Φ x)) =
      ∑ a, ∑ r, σ r a •
        (C124Compression.compressedLinear R (synthesis (columnsAtBase X b)) Φ hR x a r :
          H0 →L[ℂ] H0) := by
  simp only [C124Compression.compressedLinear_entry, synthesis_inj]
  rfl

section SameResidualPairing
variable {IA IB IC GA GB GC : Type*}
  [Fintype IA] [DecidableEq IA] [Fintype IB] [DecidableEq IB] [Fintype IC] [DecidableEq IC]
  [NormedAddCommGroup GA] [InnerProductSpace ℂ GA] [CompleteSpace GA]
  [NormedAddCommGroup GB] [InnerProductSpace ℂ GB] [CompleteSpace GB]
  [NormedAddCommGroup GC] [InnerProductSpace ℂ GC] [CompleteSpace GC]

/-- The ambient state pairing joined to the literal accepted SAME-R coefficient matrices.
The separate `columns_density_same_R` theorem realizes each of these three slices unitarily.
Entry membership is an explicit structural interface; it is not a spatial decomposition. -/
theorem Corner.original_output_pairing_same_R (s : Corner D E F H H0)
    (a : Action IA H GA) (b : Action IB H GB) (c : Action IC H GC)
    (RA RB RC : StarSubalgebra ℂ (H0 →L[ℂ] H0))
    [IsClosed (RA : Set (H0 →L[ℂ] H0))] [IsClosed (RB : Set (H0 →L[ℂ] H0))]
    [IsClosed (RC : Set (H0 →L[ℂ] H0))]
    (hRA : C124Compression.EntryRange RA s.EA a.map)
    (hRB : C124Compression.EntryRange RB s.EB b.map)
    (hRC : C124Compression.EntryRange RC s.EC c.map)
    (σ : CStarMatrix D D ℂ) (τ : CStarMatrix E E ℂ) (υ : CStarMatrix F F ℂ)
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hυ : 0 ≤ υ)
    (ζ : (H0 →L[ℂ] H0) →P[ℂ] ℂ)
    (iA jA : IA) (iB jB : IB) (iC jC : IC)
    (hAB : Local s.B (a.map (C124UCP.matrixUnit iA jA)))
    (hAC : Local s.C (a.map (C124UCP.matrixUnit iA jA)))
    (hBA : Local s.A (b.map (C124UCP.matrixUnit iB jB)))
    (hBC : Local s.C (b.map (C124UCP.matrixUnit iB jB)))
    (hCA : Local s.A (c.map (C124UCP.matrixUnit iC jC)))
    (hCB : Local s.B (c.map (C124UCP.matrixUnit iC jC))) :
    s.productState σ τ υ hσ hτ hυ ζ
      (a.map (C124UCP.matrixUnit iA jA) * b.map (C124UCP.matrixUnit iB jB) *
        c.map (C124UCP.matrixUnit iC jC)) =
      ζ ((∑ k, ∑ l, σ l k • (C124Compression.compressedLinear RA s.EA a.map hRA
          (C124UCP.matrixUnit iA jA) k l : H0 →L[ℂ] H0)) *
        (∑ k, ∑ l, τ l k • (C124Compression.compressedLinear RB s.EB b.map hRB
          (C124UCP.matrixUnit iB jB) k l : H0 →L[ℂ] H0)) *
        (∑ k, ∑ l, υ l k • (C124Compression.compressedLinear RC s.EC c.map hRC
          (C124UCP.matrixUnit iC jC) k l : H0 →L[ℂ] H0))) := by
  rw [s.original_output_pairing a b c σ τ υ hσ hτ hυ ζ iA jA iB jB iC jC
    hAB hAC hBA hBC hCA hCB]
  rw [density_compressed_sum s.A s.b RA a.map hRA,
    density_compressed_sum s.B s.b RB b.map hRB,
    density_compressed_sum s.C s.b RC c.map hRC]
  rfl

end SameResidualPairing

end C124Represented
