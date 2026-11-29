module

public import C124GHZTarget
public import C124MixedBlank
public import C124ProtocolLocality

@[expose] public section

noncomputable section
open scoped BigOperators CStarAlgebra ComplexOrder InnerProductSpace

namespace C124Operational

variable {I D E F L H H0 : Type*}
  [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  [Fintype F] [DecidableEq F] [Fintype L]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
  {MA MB MC : StarSubalgebra ℂ (H →L[ℂ] H)}
  {RA RB RC : StarSubalgebra ℂ (H0 →L[ℂ] H0)}
  [IsClosed (RA : Set (H0 →L[ℂ] H0))] [IsClosed (RB : Set (H0 →L[ℂ] H0))]
  [IsClosed (RC : Set (H0 →L[ℂ] H0))]

/-- Connected finite-vector represented product-core averaging. Each inequality
uses its actual coefficient-preserving physical protocol construction before
the real supremum argument. Original controllers remain unrestricted on H. -/
theorem product_core_operational_equality (s : C124Represented.Corner D E F H H0)
    (A : Bridge s.A s.B s.C s.b s.W MA RA)
    (B : Bridge s.B s.A s.C s.b s.W MB RB)
    (C : Bridge s.C s.A s.B s.b s.W MC RC)
    (hMAB : Commutes MA MB) (hMAC : Commutes MA MC) (hMBC : Commutes MB MC)
    (hRAB : Commutes RA RB) (hRAC : Commutes RA RC) (hRBC : Commutes RB RC)
    (σ : CStarMatrix D D ℂ) (τ : CStarMatrix E E ℂ) (υ : CStarMatrix F F ℂ)
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hυ : 0 ≤ υ)
    (htrσ : (∑ a, σ a a) = 1) (htrτ : (∑ b, τ b b) = 1) (htrυ : (∑ c, υ c c) = 1)
    (η : L → H0) (hη : ∑ l, ‖η l‖ ^ 2 = 1) :
    operationalQ (I := I) MA MB MC (productVectors s σ τ υ hσ hτ hυ η) ≤
        operationalQ (I := I) RA RB RC η ∧
      operationalQ (I := I) RA RB RC η ≤
        operationalQ (I := I) MA MB MC (productVectors s σ τ υ hσ hτ hυ η) ∧
      operationalQ (I := I) MA MB MC (productVectors s σ τ υ hσ hτ hυ η) =
        operationalQ (I := I) RA RB RC η := by
  have horiginal := productVectors_normalized s σ τ υ hσ hτ hυ htrσ htrτ htrυ η hη
  have hMbdd := operationalValues_bounded (I := I) hMAB hMAC hMBC _ horiginal
  have hRbdd := operationalValues_bounded (I := I) hRAB hRAC hRBC η hη
  have hforward : operationalQ (I := I) MA MB MC (productVectors s σ τ υ hσ hτ hυ η) ≤
      operationalQ (I := I) RA RB RC η := by
    unfold operationalQ
    apply csSup_le (operationalValues_nonempty MA MB MC _)
    rintro x ⟨⟨a,b,c⟩,rfl⟩
    obtain ⟨ar,br,cr,hout⟩ := forward_output s A B C hMAB hMAC hMBC hRAB hRAC hRBC
      σ τ υ hσ hτ hυ htrσ htrτ htrυ η a b c
    have hf : fidelity a b c (productVectors s σ τ υ hσ hτ hυ η) = fidelity ar br cr η :=
      congrArg (ghzFidelity (I := I)) hout
    exact hf.trans_le (le_csSup hRbdd ⟨(ar,br,cr),rfl⟩)
  have hreverse : operationalQ (I := I) RA RB RC η ≤
      operationalQ (I := I) MA MB MC (productVectors s σ τ υ hσ hτ hυ η) := by
    unfold operationalQ
    apply csSup_le (operationalValues_nonempty RA RB RC η)
    rintro x ⟨⟨a,b,c⟩,rfl⟩
    have hout := reverse_output s A B C hMAB hMAC hMBC hRAB hRAC hRBC
      σ τ υ hσ hτ hυ htrσ htrτ htrυ η a b c
    have hf : fidelity (a.lift A.j) (b.lift B.j) (c.lift C.j)
        (productVectors s σ τ υ hσ hτ hυ η) = fidelity a b c η :=
      congrArg (ghzFidelity (I := I)) hout
    exact hf.symm.trans_le (le_csSup hMbdd ⟨(a.lift A.j,b.lift B.j,c.lift C.j),rfl⟩)
  exact ⟨hforward,hreverse,le_antisymm hforward hreverse⟩

end C124Operational
