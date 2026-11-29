module

public import C124ProtocolTransport

@[expose] public section

noncomputable section
open scoped BigOperators CStarAlgebra ComplexOrder InnerProductSpace
open ContinuousLinearMap

namespace C124Operational
variable {D E F L H H0 : Type*}
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  [Fintype F] [DecidableEq F] [Fintype L]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]

def productVectors (s : C124Represented.Corner D E F H H0)
    (σ : CStarMatrix D D ℂ) (τ : CStarMatrix E E ℂ) (υ : CStarMatrix F F ℂ)
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hυ : 0 ≤ υ) (η : L → H0) :
    ((D × E × F) × L) → H := fun t =>
  s.globalVector (C124Represented.productFactor σ τ υ hσ hτ hυ) η t.1 t.2

theorem productVectors_state (s : C124Represented.Corner D E F H H0)
    (σ : CStarMatrix D D ℂ) (τ : CStarMatrix E E ℂ) (υ : CStarMatrix F F ℂ)
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hυ : 0 ≤ υ) (η : L → H0) (T : H →L[ℂ] H) :
    C124Represented.vectorState (productVectors s σ τ υ hσ hτ hυ η) T =
      s.productState σ τ υ hσ hτ hυ (C124Represented.vectorState η) T := by
  rw [C124Represented.vectorState_formula, s.productState_globalVector]
  simp only [productVectors, Fintype.sum_prod_type]

theorem productVectors_normalized (s : C124Represented.Corner D E F H H0)
    (σ : CStarMatrix D D ℂ) (τ : CStarMatrix E E ℂ) (υ : CStarMatrix F F ℂ)
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hυ : 0 ≤ υ)
    (htrσ : (∑ a, σ a a) = 1) (htrτ : (∑ b, τ b b) = 1) (htrυ : (∑ c, υ c c) = 1)
    (η : L → H0) (hη : ∑ l, ‖η l‖ ^ 2 = 1) :
    (∑ t, ‖productVectors s σ τ υ hσ hτ hυ η t‖ ^ 2) = 1 := by
  simp only [productVectors, Fintype.sum_prod_type]
  simpa only [Fintype.sum_prod_type] using
    s.globalVector_normalized σ τ υ hσ hτ hυ htrσ htrτ htrυ η hη

theorem intertwines_mul (A B : H →L[ℂ] H) (a b : H0 →L[ℂ] H0)
    (W : H0 →L[ℂ] H) (hA : A ∘L W = W ∘L a) (hB : B ∘L W = W ∘L b) :
    (A * B) ∘L W = W ∘L (a * b) := by
  calc
    _ = A ∘L (B ∘L W) := comp_assoc _ _ _
    _ = A ∘L (W ∘L b) := by rw [hB]
    _ = (A ∘L W) ∘L b := (comp_assoc _ _ _).symm
    _ = (W ∘L a) ∘L b := by rw [hA]
    _ = _ := comp_assoc _ _ _

/-- Ignore-cores state equality is derived from the fixed structural W-action,
the actual block state definition and trace-one product density. -/
theorem productState_intertwined (s : C124Represented.Corner D E F H H0)
    (σ : CStarMatrix D D ℂ) (τ : CStarMatrix E E ℂ) (υ : CStarMatrix F F ℂ)
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hυ : 0 ≤ υ)
    (htrσ : (∑ a, σ a a) = 1) (htrτ : (∑ b, τ b b) = 1) (htrυ : (∑ c, υ c c) = 1)
    (ζ : (H0 →L[ℂ] H0) →P[ℂ] ℂ) (T : H →L[ℂ] H) (r : H0 →L[ℂ] H0)
    (hT : ∀ p, T ∘L s.W p = s.W p ∘L r) :
    s.productState σ τ υ hσ hτ hυ ζ T = ζ r := by
  have hblock (p q : D × E × F) :
      (s.W p).adjoint ∘L T ∘L s.W q = if p = q then r else 0 := by
    rw [hT q, ← comp_assoc, s.W_gram]
    split_ifs <;> simp [ContinuousLinearMap.one_def]
  change s.stateCLM (C124Density.productDensity σ τ υ) ζ T = ζ r
  rw [s.stateCLM_formula]
  simp_rw [hblock]
  have hs (p : D × E × F) :
      (∑ q, C124Density.productDensity σ τ υ q p * ζ (if p = q then r else 0)) =
        C124Density.productDensity σ τ υ p p * ζ r := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp
      simp [Ne.symm hqp]
    · simp
  simp_rw [hs]
  rw [← Finset.sum_mul, C124Density.productDensity_trace_one σ τ υ htrσ htrτ htrυ,
    one_mul]

section BothDirections
variable {IA IB IC : Type*}
  [Fintype IA] [DecidableEq IA] [Nonempty IA]
  [Fintype IB] [DecidableEq IB] [Nonempty IB]
  [Fintype IC] [DecidableEq IC] [Nonempty IC]
  {MA MB MC : StarSubalgebra ℂ (H →L[ℂ] H)}
  {RA RB RC : StarSubalgebra ℂ (H0 →L[ℂ] H0)}
  [IsClosed (RA : Set (H0 →L[ℂ] H0))] [IsClosed (RB : Set (H0 →L[ℂ] H0))]
  [IsClosed (RC : Set (H0 →L[ℂ] H0))]

theorem forward_output (s : C124Represented.Corner D E F H H0)
    (A : Bridge s.A s.B s.C s.b s.W MA RA)
    (B : Bridge s.B s.A s.C s.b s.W MB RB)
    (C : Bridge s.C s.A s.B s.b s.W MC RC)
    (hMAB : Commutes MA MB) (hMAC : Commutes MA MC) (hMBC : Commutes MB MC)
    (hRAB : Commutes RA RB) (hRAC : Commutes RA RC) (hRBC : Commutes RB RC)
    (σ : CStarMatrix D D ℂ) (τ : CStarMatrix E E ℂ) (υ : CStarMatrix F F ℂ)
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hυ : 0 ≤ υ)
    (htrσ : (∑ a, σ a a) = 1) (htrτ : (∑ b, τ b b) = 1) (htrυ : (∑ c, υ c c) = 1)
    (η : L → H0) (a : Protocol IA H MA) (b : Protocol IB H MB) (c : Protocol IC H MC) :
    ∃ ar : Protocol IA H0 RA, ∃ br : Protocol IB H0 RB, ∃ cr : Protocol IC H0 RC,
      outputDensity a b c (productVectors s σ τ υ hσ hτ hυ η) = outputDensity ar br cr η := by
  obtain ⟨ar,har⟩ := A.forward_protocol a (Classical.choice inferInstance)
    s.b_gram s.A_fixes_b σ hσ htrσ
  obtain ⟨br,hbr⟩ := B.forward_protocol b (Classical.choice inferInstance)
    s.b_gram s.B_fixes_b τ hτ htrτ
  obtain ⟨cr,hcr⟩ := C.forward_protocol c (Classical.choice inferInstance)
    s.b_gram s.C_fixes_b υ hυ htrυ
  refine ⟨ar,br,cr,?_⟩
  ext p q
  rw [outputDensity_pairing hMAB hMAC hMBC,
    productVectors_state, outputDensity_pairing hRAB hRAC hRBC, har, hbr, hcr]
  exact s.productState_pairing σ τ υ hσ hτ hυ (C124Represented.vectorState η) _ _ _
    (A.localY ⟨_,a.map_mem _⟩) (A.localZ ⟨_,a.map_mem _⟩)
    (B.localY ⟨_,b.map_mem _⟩) (B.localZ ⟨_,b.map_mem _⟩)
    (C.localY ⟨_,c.map_mem _⟩) (C.localZ ⟨_,c.map_mem _⟩)

theorem reverse_output (s : C124Represented.Corner D E F H H0)
    (A : Bridge s.A s.B s.C s.b s.W MA RA)
    (B : Bridge s.B s.A s.C s.b s.W MB RB)
    (C : Bridge s.C s.A s.B s.b s.W MC RC)
    (hMAB : Commutes MA MB) (hMAC : Commutes MA MC) (hMBC : Commutes MB MC)
    (hRAB : Commutes RA RB) (hRAC : Commutes RA RC) (hRBC : Commutes RB RC)
    (σ : CStarMatrix D D ℂ) (τ : CStarMatrix E E ℂ) (υ : CStarMatrix F F ℂ)
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hυ : 0 ≤ υ)
    (htrσ : (∑ a, σ a a) = 1) (htrτ : (∑ b, τ b b) = 1) (htrυ : (∑ c, υ c c) = 1)
    (η : L → H0) (a : Protocol IA H0 RA) (b : Protocol IB H0 RB)
    (c : Protocol IC H0 RC) :
    outputDensity (a.lift A.j) (b.lift B.j) (c.lift C.j)
      (productVectors s σ τ υ hσ hτ hυ η) = outputDensity a b c η := by
  ext p q
  rw [outputDensity_pairing hMAB hMAC hMBC, productVectors_state,
    outputDensity_pairing hRAB hRAC hRBC]
  apply productState_intertwined s σ τ υ hσ hτ hυ htrσ htrτ htrυ
  intro r
  exact intertwines_mul _ _ _ _ _
    (intertwines_mul _ _ _ _ _ (A.lift_intertwines a _ _ r) (B.lift_intertwines b _ _ r))
    (C.lift_intertwines c _ _ r)
end BothDirections

end C124Operational
