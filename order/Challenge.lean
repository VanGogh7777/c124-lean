module

public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Algebra.Order.Chebyshev

/-! The bounded-operator and normalized forms of the finite-core domination inequality. -/

@[expose] public section
noncomputable section
open scoped BigOperators InnerProductSpace InnerProduct
open ContinuousLinearMap

namespace C124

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

theorem finite_core_domination (T : Core I H →L[ℂ] Core I H) (hT : 0 ≤ T) :
    T ≤ (Fintype.card I : ℂ) • coreLift (corePartialTrace T) := by sorry

theorem finite_core_domination_normalized [Nonempty I]
    (T : Core I H →L[ℂ] Core I H) (hT : 0 ≤ T) :
    T ≤ (Fintype.card I : ℂ) ^ 2 • normalizedCoreLift (corePartialTrace T) := by sorry

end C124
