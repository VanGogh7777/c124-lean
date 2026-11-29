module

public import C124OriginalProductState
public import OperationalModel

@[expose] public section

noncomputable section
open scoped BigOperators CStarAlgebra ComplexOrder InnerProductSpace
open ContinuousLinearMap

namespace C124Operational

variable {I K H : Type*} [Fintype I] [DecidableEq I]
  [Fintype K] [DecidableEq K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The designated output matrix, with identity on every finite work coordinate. -/
def outputMatrix (x : CStarMatrix I I ℂ) :
    CStarMatrix (I × K) (I × K) (H →L[ℂ] H) :=
  CStarMatrix.ofMatrix fun a b => if a.2 = b.2 then x a.1 b.1 • 1 else 0

@[simp] theorem outputMatrix_apply (x : CStarMatrix I I ℂ) (a b : I × K) :
    outputMatrix (H := H) x a b = if a.2 = b.2 then x a.1 b.1 • 1 else 0 := rfl

theorem outputMatrix_mul (x y : CStarMatrix I I ℂ) :
    outputMatrix (K := K) (H := H) (x * y) = outputMatrix x * outputMatrix y := by
  apply CStarMatrix.ext
  rintro ⟨i,k⟩ ⟨j,l⟩
  simp only [outputMatrix_apply, CStarMatrix.mul_apply, Fintype.sum_prod_type]
  by_cases h : k = l
  · subst l
    simp [smul_mul_assoc, mul_smul_comm, smul_smul, Finset.sum_smul, mul_comm]
  · simp [h, show ∀ t : K, k = t → t ≠ l by intro t ht; simpa [← ht] using h]

theorem outputMatrix_star (x : CStarMatrix I I ℂ) :
    outputMatrix (K := K) (H := H) (star x) = star (outputMatrix x) := by
  apply CStarMatrix.ext
  rintro ⟨i,k⟩ ⟨j,l⟩
  by_cases h : k = l <;> simp [CStarMatrix.star_apply, h, eq_comm, star_smul]

theorem outputMatrix_one :
    outputMatrix (I := I) (K := K) (H := H) 1 = 1 := by
  apply CStarMatrix.ext
  rintro ⟨i,k⟩ ⟨j,l⟩
  by_cases hi : i = j <;> by_cases hk : k = l <;>
    simp [CStarMatrix.one_apply, hi, hk, Prod.ext_iff]

/-- The actual finite output representation on the physical direct sum. -/
def outputHom : CStarMatrix I I ℂ →⋆ₐ[ℂ]
    (C124.Core (I × K) H →L[ℂ] C124.Core (I × K) H) where
  toFun x := C124Block.blockOperator (outputMatrix x)
  map_zero' := by
    ext v a
    rw [C124Block.blockOperator_apply]
    change (∑ b : I × K,
      (if a.2 = b.2 then (0 : ℂ) • (1 : H →L[ℂ] H) else 0) (v b)) = 0
    simp
  map_one' := by rw [outputMatrix_one, C124Block.blockOperator_one]
  map_add' x y := by
    change (C124Block.blockHom (D := I × K) (H := H)) (outputMatrix (x + y)) =
      (C124Block.blockHom (D := I × K) (H := H)) (outputMatrix x) +
        (C124Block.blockHom (D := I × K) (H := H)) (outputMatrix y)
    rw [← map_add]
    congr 1
    apply CStarMatrix.ext
    intro a b
    by_cases h : a.2 = b.2 <;> simp [h, CStarMatrix.add_apply, add_smul]
  map_mul' x y := by rw [outputMatrix_mul, C124Block.blockOperator_mul]
  commutes' r := by
    have h : outputMatrix (I := I) (K := K) (H := H) (algebraMap ℂ _ r) =
        r • 1 := by
      rw [Algebra.algebraMap_eq_smul_one]
      apply CStarMatrix.ext
      intro a b
      by_cases hi : a.1 = b.1 <;> by_cases hk : a.2 = b.2 <;>
        simp [CStarMatrix.smul_apply, CStarMatrix.one_apply, hi, hk, Prod.ext_iff]
    change (C124Block.blockHom (D := I × K) (H := H)) _ = _
    rw [h, map_smul]
    change r • C124Block.blockOperator (1 : CStarMatrix (I × K) (I × K)
      (H →L[ℂ] H)) = _
    rw [C124Block.blockOperator_one, Algebra.algebraMap_eq_smul_one]
  map_star' x := by rw [outputMatrix_star, C124Block.blockOperator_star]

theorem outputHom_apply (x : CStarMatrix I I ℂ)
    (v : C124.Core (I × K) H) (i : I) (k : K) :
    (outputHom (I := I) (K := K) (H := H)) x v (i,k) = ∑ j, x i j • v (j,k) := by
  change C124Block.blockOperator (outputMatrix x) v (i,k) = _
  rw [C124Block.blockOperator_apply]
  simp only [Fintype.sum_prod_type, outputMatrix_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single k]
  · simp
  · intro t _ htk
    simp [Ne.symm htk]
  · simp

theorem outputHom_matrixUnit (i j : I) :
    outputHom (K := K) (H := H) (C124UCP.matrixUnit i j) =
      ∑ k : K, C124.coreInj (i,k) ∘L (C124.coreInj (j,k)).adjoint := by
  ext v a
  rcases a with ⟨a,k⟩
  rw [outputHom_apply]
  change (∑ b, (if a = i ∧ b = j then (1 : ℂ) else 0) • v (b,k)) = _
  by_cases h : a = i <;>
    simp [h, C124.coreInj_apply, PiLp.single_apply, Pi.single_apply, Prod.ext_iff]

/-- Scalar normalized local blank, independent of the input state. -/
def blankColumn (β : I × K → ℂ) : H →L[ℂ] C124.Core (I × K) H :=
  C124.finiteColumn fun t => β t • 1

@[simp] theorem blankColumn_apply (β : I × K → ℂ) (v : H) (t : I × K) :
    blankColumn β v t = β t • v := by simp [blankColumn]

theorem blankColumn_gram (β : I × K → ℂ)
    (hβ : ∑ t, star (β t) * β t = 1) :
    (blankColumn (H := H) β).adjoint ∘L blankColumn β = 1 := by
  rw [blankColumn, C124.finiteColumn_adjoint_mul]
  simp only [star_smul, star_one, smul_mul_assoc, mul_smul_comm, one_mul,
    smul_smul, ← Finset.sum_smul]
  simp only [mul_comm (β _) (star (β _)), hβ, one_smul]

def blankIsometry (β : I × K → ℂ) (hβ : ∑ t, star (β t) * β t = 1) :
    H →ₗᵢ[ℂ] C124.Core (I × K) H :=
  (blankColumn (H := H) β).toLinearMap.toLinearIsometry
    ((blankColumn (H := H) β).isometry_iff_adjoint_comp_self.mpr
      (blankColumn_gram (H := H) β hβ))

@[simp] theorem blankIsometry_clm (β : I × K → ℂ)
    (hβ : ∑ t, star (β t) * β t = 1) :
    (blankIsometry (H := H) β hβ).toContinuousLinearMap = blankColumn β := rfl

variable {R : StarSubalgebra ℂ (H →L[ℂ] H)}

def Protocol.controller (p : Protocol I H R) :
    C124.Core (I × Fin p.work) H →L[ℂ] C124.Core (I × Fin p.work) H :=
  C124Block.blockOperator (p.U.map R.subtype)

theorem subtype_matrix_one (R : StarSubalgebra ℂ (H →L[ℂ] H))
    {T : Type*} [Fintype T] [DecidableEq T] :
    (1 : CStarMatrix T T R).map R.subtype = 1 := by
  apply CStarMatrix.ext
  intro a b
  by_cases h : a = b <;> simp [CStarMatrix.map_apply, CStarMatrix.one_apply, h]

theorem Protocol.controller_unitary (p : Protocol I H R) :
    p.controller.adjoint ∘L p.controller = 1 ∧
      p.controller ∘L p.controller.adjoint = 1 := by
  let f := (C124Block.blockHom (D := I × Fin p.work) (H := H)).comp
    (CStarMatrix.mapₙₐ R.subtype.toNonUnitalStarAlgHom)
  have hf : f (1 : CStarMatrix (I × Fin p.work) (I × Fin p.work) R) = 1 := by
    change C124Block.blockOperator ((1 : CStarMatrix _ _ R).map R.subtype) = 1
    rw [subtype_matrix_one, C124Block.blockOperator_one]
  have hfp : f p.U = p.controller := rfl
  constructor
  · have h := congrArg f p.unit_left
    simpa only [map_mul, map_star, hf, hfp, star_eq_adjoint, mul_def] using h
  · have h := congrArg f p.unit_right
    simpa only [map_mul, map_star, hf, hfp, star_eq_adjoint, mul_def] using h

def Protocol.action (p : Protocol I H R) :
    C124Represented.Action I H (C124.Core (I × Fin p.work) H) where
  blank := blankIsometry (H := H) p.β p.β_unit
  U := p.controller
  unit_left := p.controller_unitary.1
  unit_right := p.controller_unitary.2
  out := outputHom (I := I) (K := Fin p.work) (H := H)

def Protocol.map (p : Protocol I H R) : CStarMatrix I I ℂ →CP (H →L[ℂ] H) :=
  p.action.map

theorem Protocol.controller_blank (p : Protocol I H R) :
    p.controller ∘L blankColumn p.β =
      C124.finiteColumn (fun t => (p.coefficient t.2 t.1 : H →L[ℂ] H)) := by
  ext v t
  simp [Protocol.controller, C124Block.blockOperator_apply,
    Protocol.coefficient, map_sum, map_smul]

theorem Protocol.map_matrixUnit (p : Protocol I H R) (i j : I) :
    p.map (C124UCP.matrixUnit i j) =
      ∑ k, star (p.coefficient k i : H →L[ℂ] H) * p.coefficient k j := by
  change (p.controller ∘L (blankIsometry (H := H) p.β p.β_unit).toContinuousLinearMap).adjoint ∘L
    (outputHom (I := I) (K := Fin p.work) (H := H)) (C124UCP.matrixUnit i j) ∘L
      (p.controller ∘L (blankIsometry (H := H) p.β p.β_unit).toContinuousLinearMap) = _
  rw [blankIsometry_clm, p.controller_blank, outputHom_matrixUnit]
  ext v
  simp [C124.finiteColumn_adjoint_apply, Fintype.sum_prod_type,
    star_eq_adjoint, mul_apply_eq_comp, apply_ite]

theorem Protocol.coefficient_normalized (p : Protocol I H R) :
    (∑ i, ∑ k, star (p.coefficient k i) * p.coefficient k i) = 1 := by
  apply Subtype.ext
  have h := p.action.map_one
  rw [← C124UCP.matrixUnit_diagonal_sum, map_sum] at h
  change (∑ i, p.map (C124UCP.matrixUnit i i)) = 1 at h
  simp_rw [p.map_matrixUnit] at h
  change R.subtype (∑ i, ∑ k, star (p.coefficient k i) * p.coefficient k i) =
    R.subtype 1
  simpa only [map_sum, map_mul, map_star, map_one, StarSubalgebra.subtype_apply] using h

theorem matrixUnit_expansion (x : CStarMatrix I I ℂ) :
    x = ∑ i, ∑ j, x i j • C124UCP.matrixUnit i j := by
  apply CStarMatrix.ext
  intro a b
  simp only [C124UCP.cstar_sum_apply, CStarMatrix.smul_apply]
  change x a b = ∑ i, ∑ j, x i j * (if a = i ∧ b = j then (1 : ℂ) else 0)
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

/-- All observables of the literal physical expression belong to the fixed local
algebra, derived from its unitary entries rather than stipulated as a protocol field. -/
theorem Protocol.map_mem (p : Protocol I H R) (x : CStarMatrix I I ℂ) : p.map x ∈ R := by
  rw [matrixUnit_expansion x, map_sum]
  apply R.sum_mem
  intro i _
  rw [map_sum]
  apply R.sum_mem
  intro j _
  rw [map_smul, p.map_matrixUnit]
  apply R.smul_mem
  apply R.sum_mem
  intro k _
  exact R.mul_mem (R.star_mem' (p.coefficient k i).property) (p.coefficient k j).property

end C124Operational
