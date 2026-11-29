module

public import C124FunctionalOutput

@[expose] public section

noncomputable section
open scoped BigOperators CStarAlgebra ComplexOrder InnerProductSpace
open ContinuousLinearMap

namespace C124Operational
variable {D E F H H0 : Type*}
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  [Fintype F] [DecidableEq F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]

section BothDirections
variable {IA IB IC : Type*}
  [Fintype IA] [DecidableEq IA] [Nonempty IA]
  [Fintype IB] [DecidableEq IB] [Nonempty IB]
  [Fintype IC] [DecidableEq IC] [Nonempty IC]
  {MA MB MC : StarSubalgebra ℂ (H →L[ℂ] H)}
  {RA RB RC : StarSubalgebra ℂ (H0 →L[ℂ] H0)}
  [IsClosed (RA : Set (H0 →L[ℂ] H0))] [IsClosed (RB : Set (H0 →L[ℂ] H0))]
  [IsClosed (RC : Set (H0 →L[ℂ] H0))]

theorem functional_forward_output (s : C124Represented.Corner D E F H H0)
    (A : Bridge s.A s.B s.C s.b s.W MA RA)
    (B : Bridge s.B s.A s.C s.b s.W MB RB)
    (C : Bridge s.C s.A s.B s.b s.W MC RC)
    (hMAB : Commutes MA MB) (hMAC : Commutes MA MC) (hMBC : Commutes MB MC)
    (hRAB : Commutes RA RB) (hRAC : Commutes RA RC) (hRBC : Commutes RB RC)
    (σ : CStarMatrix D D ℂ) (τ : CStarMatrix E E ℂ) (υ : CStarMatrix F F ℂ)
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hυ : 0 ≤ υ)
    (htrσ : (∑ a, σ a a) = 1) (htrτ : (∑ b, τ b b) = 1) (htrυ : (∑ c, υ c c) = 1)
    (ζ : (H0 →L[ℂ] H0) →P[ℂ] ℂ) (a : Protocol IA H MA) (b : Protocol IB H MB) (c : Protocol IC H MC) :
    ∃ ar : Protocol IA H0 RA, ∃ br : Protocol IB H0 RB, ∃ cr : Protocol IC H0 RC,
      functionalOutputDensity a b c (s.productState σ τ υ hσ hτ hυ ζ) = functionalOutputDensity ar br cr ζ := by
  obtain ⟨ar,har⟩ := A.forward_protocol a (Classical.choice inferInstance)
    s.b_gram s.A_fixes_b σ hσ htrσ
  obtain ⟨br,hbr⟩ := B.forward_protocol b (Classical.choice inferInstance)
    s.b_gram s.B_fixes_b τ hτ htrτ
  obtain ⟨cr,hcr⟩ := C.forward_protocol c (Classical.choice inferInstance)
    s.b_gram s.C_fixes_b υ hυ htrυ
  refine ⟨ar,br,cr,?_⟩
  ext p q
  rw [functionalOutputDensity_pairing hMAB hMAC hMBC,
    functionalOutputDensity_pairing hRAB hRAC hRBC, har, hbr, hcr]
  exact s.productState_pairing σ τ υ hσ hτ hυ ζ _ _ _
    (A.localY ⟨_,a.map_mem _⟩) (A.localZ ⟨_,a.map_mem _⟩)
    (B.localY ⟨_,b.map_mem _⟩) (B.localZ ⟨_,b.map_mem _⟩)
    (C.localY ⟨_,c.map_mem _⟩) (C.localZ ⟨_,c.map_mem _⟩)

theorem functional_reverse_output (s : C124Represented.Corner D E F H H0)
    (A : Bridge s.A s.B s.C s.b s.W MA RA)
    (B : Bridge s.B s.A s.C s.b s.W MB RB)
    (C : Bridge s.C s.A s.B s.b s.W MC RC)
    (hMAB : Commutes MA MB) (hMAC : Commutes MA MC) (hMBC : Commutes MB MC)
    (hRAB : Commutes RA RB) (hRAC : Commutes RA RC) (hRBC : Commutes RB RC)
    (σ : CStarMatrix D D ℂ) (τ : CStarMatrix E E ℂ) (υ : CStarMatrix F F ℂ)
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hυ : 0 ≤ υ)
    (htrσ : (∑ a, σ a a) = 1) (htrτ : (∑ b, τ b b) = 1) (htrυ : (∑ c, υ c c) = 1)
    (ζ : (H0 →L[ℂ] H0) →P[ℂ] ℂ) (a : Protocol IA H0 RA) (b : Protocol IB H0 RB)
    (c : Protocol IC H0 RC) :
    functionalOutputDensity (a.lift A.j) (b.lift B.j) (c.lift C.j)
      (s.productState σ τ υ hσ hτ hυ ζ) = functionalOutputDensity a b c ζ := by
  ext p q
  rw [functionalOutputDensity_pairing hMAB hMAC hMBC,
    functionalOutputDensity_pairing hRAB hRAC hRBC]
  apply productState_intertwined s σ τ υ hσ hτ hυ htrσ htrτ htrυ
  intro r
  exact intertwines_mul _ _ _ _ _
    (intertwines_mul _ _ _ _ _ (A.lift_intertwines a _ _ r) (B.lift_intertwines b _ _ r))
    (C.lift_intertwines c _ _ r)
end BothDirections

section FunctionalProductCore
variable {I D E F H H0 : Type*}
  [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  [Fintype F] [DecidableEq F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
  {MA MB MC : StarSubalgebra ℂ (H →L[ℂ] H)}
  {RA RB RC : StarSubalgebra ℂ (H0 →L[ℂ] H0)}
  [IsClosed (RA : Set (H0 →L[ℂ] H0))] [IsClosed (RB : Set (H0 →L[ℂ] H0))]
  [IsClosed (RC : Set (H0 →L[ℂ] H0))]

/-- Arbitrary normalized positive residual functional: actual whole-output witnesses
precede both independent supremum inequalities. All fixed structural bridges remain. -/
theorem product_core_functional_operational_equality (s : C124Represented.Corner D E F H H0)
    (A : Bridge s.A s.B s.C s.b s.W MA RA)
    (B : Bridge s.B s.A s.C s.b s.W MB RB)
    (C : Bridge s.C s.A s.B s.b s.W MC RC)
    (hMAB : Commutes MA MB) (hMAC : Commutes MA MC) (hMBC : Commutes MB MC)
    (hRAB : Commutes RA RB) (hRAC : Commutes RA RC) (hRBC : Commutes RB RC)
    (σ : CStarMatrix D D ℂ) (τ : CStarMatrix E E ℂ) (υ : CStarMatrix F F ℂ)
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hυ : 0 ≤ υ)
    (htrσ : (∑ a, σ a a) = 1) (htrτ : (∑ b, τ b b) = 1) (htrυ : (∑ c, υ c c) = 1)
    (ζ : (H0 →L[ℂ] H0) →P[ℂ] ℂ) (hζ : ζ 1 = 1) :
    functionalOperationalQ (I := I) MA MB MC (s.productState σ τ υ hσ hτ hυ ζ) ≤
        functionalOperationalQ (I := I) RA RB RC ζ ∧
      functionalOperationalQ (I := I) RA RB RC ζ ≤
        functionalOperationalQ (I := I) MA MB MC (s.productState σ τ υ hσ hτ hυ ζ) ∧
      functionalOperationalQ (I := I) MA MB MC (s.productState σ τ υ hσ hτ hυ ζ) =
        functionalOperationalQ (I := I) RA RB RC ζ := by
  have horiginal := s.productState_one σ τ υ hσ hτ hυ htrσ htrτ htrυ ζ hζ
  have hMbdd := functionalOperationalValues_bounded (I := I) hMAB hMAC hMBC _ horiginal
  have hRbdd := functionalOperationalValues_bounded (I := I) hRAB hRAC hRBC ζ hζ
  have hforward : functionalOperationalQ (I := I) MA MB MC (s.productState σ τ υ hσ hτ hυ ζ) ≤
      functionalOperationalQ (I := I) RA RB RC ζ := by
    unfold functionalOperationalQ
    apply csSup_le (functionalOperationalValues_nonempty MA MB MC _)
    rintro x ⟨⟨a,b,c⟩,rfl⟩
    obtain ⟨ar,br,cr,hout⟩ := functional_forward_output s A B C hMAB hMAC hMBC hRAB hRAC hRBC
      σ τ υ hσ hτ hυ htrσ htrτ htrυ ζ a b c
    have hf : functionalFidelity a b c (s.productState σ τ υ hσ hτ hυ ζ) = functionalFidelity ar br cr ζ :=
      congrArg (ghzFidelity (I := I)) hout
    exact hf.trans_le (le_csSup hRbdd ⟨(ar,br,cr),rfl⟩)
  have hreverse : functionalOperationalQ (I := I) RA RB RC ζ ≤
      functionalOperationalQ (I := I) MA MB MC (s.productState σ τ υ hσ hτ hυ ζ) := by
    unfold functionalOperationalQ
    apply csSup_le (functionalOperationalValues_nonempty RA RB RC ζ)
    rintro x ⟨⟨a,b,c⟩,rfl⟩
    have hout := functional_reverse_output s A B C hMAB hMAC hMBC hRAB hRAC hRBC
      σ τ υ hσ hτ hυ htrσ htrτ htrυ ζ a b c
    have hf : functionalFidelity (a.lift A.j) (b.lift B.j) (c.lift C.j)
        (s.productState σ τ υ hσ hτ hυ ζ) = functionalFidelity a b c ζ :=
      congrArg (ghzFidelity (I := I)) hout
    exact hf.symm.trans_le (le_csSup hMbdd ⟨(a.lift A.j,b.lift B.j,c.lift C.j),rfl⟩)
  exact ⟨hforward,hreverse,le_antisymm hforward hreverse⟩

end FunctionalProductCore

end C124Operational
