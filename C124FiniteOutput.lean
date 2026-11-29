module

public import C124FiniteCoreOrder

@[expose] public section

noncomputable section
open scoped BigOperators InnerProductSpace InnerProduct
open ContinuousLinearMap

namespace C124

variable {A I K H : Type*} [Fintype A] [DecidableEq A]
  [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An actual finite column of bounded operators, on an unrestricted residual H. -/
def finiteColumn (c : A → H →L[ℂ] H) : H →L[ℂ] Core A H :=
  ∑ a, coreInj a ∘L c a

@[simp] theorem finiteColumn_apply (c : A → H →L[ℂ] H) (x : H) (a : A) :
    finiteColumn c x a = c a x := by
  change (PiLp.proj (𝕜 := ℂ) 2 (fun _ : A => H) a) (finiteColumn c x) = _
  simp [finiteColumn, PiLp.single_apply]

@[simp] theorem finiteColumn_adjoint_apply (c : A → H →L[ℂ] H)
    (x : Core A H) : (finiteColumn c).adjoint x = ∑ a, (c a).adjoint (x a) := by
  simp [finiteColumn, map_sum, adjoint_comp]

theorem finiteColumn_adjoint_mul (c : A → H →L[ℂ] H) :
    (finiteColumn c).adjoint ∘L finiteColumn c = ∑ a, star (c a) * c a := by
  ext x
  simp [star_eq_adjoint, mul_apply_eq_comp]

@[simp] theorem coreInj_adjoint_mul_coreInj (a z : A) :
    (coreInj a : H →L[ℂ] Core A H).adjoint ∘L coreInj z =
      if a = z then 1 else 0 := by
  ext x
  by_cases h : a = z <;> simp [coreInj_apply, PiLp.single_apply, h, eq_comm]

@[simp] theorem inj_adjoint_column (c : A → H →L[ℂ] H) (a : A) :
    (coreInj a).adjoint ∘L finiteColumn c = c a := by
  ext x
  simp

@[simp] theorem column_adjoint_inj (c : A → H →L[ℂ] H) (a : A) :
    (finiteColumn c).adjoint ∘L coreInj a = (c a).adjoint := by
  simpa only [adjoint_comp, adjoint_adjoint] using
    congrArg ContinuousLinearMap.adjoint (inj_adjoint_column c a)

/-- Swap the two orthogonal copies of H and fix their joint orthogonal complement. -/
def columnSwap (E W : H →L[ℂ] Core A H) : Core A H →L[ℂ] Core A H :=
  ContinuousLinearMap.id ℂ _ - E ∘L E.adjoint - W ∘L W.adjoint + W ∘L E.adjoint + E ∘L W.adjoint

 theorem columnSwap_adjoint (E W : H →L[ℂ] Core A H) :
    (columnSwap E W).adjoint = columnSwap E W := by
  simp only [columnSwap, map_add, map_sub, adjoint_id, adjoint_comp,
    adjoint_adjoint]
  abel

 theorem columnSwap_inj (E W : H →L[ℂ] Core A H)
    (hE : E.adjoint ∘L E = ContinuousLinearMap.id ℂ H)
    (hWE : W.adjoint ∘L E = 0) :
    columnSwap E W ∘L E = W := by
  have he (x : H) : E.adjoint (E x) = x := congrArg (fun f => f x) hE
  have hw (x : H) : W.adjoint (E x) = 0 := congrArg (fun f => f x) hWE
  ext x
  simp [columnSwap, he, hw]

 theorem columnSwap_square (E W : H →L[ℂ] Core A H)
    (hE : E.adjoint ∘L E = ContinuousLinearMap.id ℂ H)
    (hW : W.adjoint ∘L W = ContinuousLinearMap.id ℂ H)
    (hEW : E.adjoint ∘L W = 0) (hWE : W.adjoint ∘L E = 0) :
    columnSwap E W ∘L columnSwap E W = ContinuousLinearMap.id ℂ _ := by
  have he (x : H) : E.adjoint (E x) = x := congrArg (fun f => f x) hE
  have hw (x : H) : W.adjoint (W x) = x := congrArg (fun f => f x) hW
  have hew (x : H) : E.adjoint (W x) = 0 := congrArg (fun f => f x) hEW
  have hwe (x : H) : W.adjoint (E x) = 0 := congrArg (fun f => f x) hWE
  ext x
  simp only [columnSwap, comp_apply, add_apply, sub_apply, id_apply,
    map_add, map_sub, he, hw, hew, hwe, map_zero]
  abel

/-- The output factor is I; the finite environment is Option K, including the blank. -/
def paddedCoefficients (b : K → I → H →L[ℂ] H) : I × Option K → H →L[ℂ] H
  | (_, none) => 0
  | (i, some k) => b k i

def outputMatrixUnit (i j : I) : Core (I × Option K) H →L[ℂ] Core (I × Option K) H :=
  ∑ k : Option K, coreInj (i, k) ∘L (coreInj (j, k)).adjoint

 theorem outputMatrixUnit_apply (i j a : I) (x : Core (I × Option K) H) (k : Option K) :
    outputMatrixUnit i j x (a,k) = if a = i then x (j,k) else 0 := by
  change (PiLp.proj (𝕜 := ℂ) 2 (fun _ : I × Option K => H) (a,k))
    (outputMatrixUnit i j x) = _
  by_cases h : a = i
  · subst a
    cases k <;> simp [outputMatrixUnit, coreInj_apply, PiLp.single_apply,
      Pi.single_apply, Prod.ext_iff]
  · have h' : i ≠ a := Ne.symm h
    cases k <;> simp [outputMatrixUnit, coreInj_apply, PiLp.single_apply,
      Pi.single_apply, Prod.ext_iff, h, h']

/-- Exact finite-output compression by the actual padded operator column. -/
 theorem padded_compression (b : K → I → H →L[ℂ] H) (i j : I) :
    (finiteColumn (paddedCoefficients b)).adjoint ∘L outputMatrixUnit i j ∘L
      finiteColumn (paddedCoefficients b) = ∑ k, star (b k i) * b k j := by
  ext x
  simp [finiteColumn_adjoint_apply, outputMatrixUnit_apply, paddedCoefficients,
    Fintype.sum_prod_type, star_eq_adjoint, mul_apply_eq_comp, apply_ite]

 theorem padded_normalization (b : K → I → H →L[ℂ] H)
    (hb : ∑ i, ∑ k, star (b k i) * b k i = 1) :
    (finiteColumn (paddedCoefficients b)).adjoint ∘L
      finiteColumn (paddedCoefficients b) = ContinuousLinearMap.id ℂ H := by
  rw [finiteColumn_adjoint_mul]
  simpa [paddedCoefficients, Fintype.sum_prod_type, ContinuousLinearMap.one_def] using hb

/-- The actual padded coefficient column preserves the norm/distance on arbitrary H. -/
 theorem padded_isometry (b : K → I → H →L[ℂ] H)
    (hb : ∑ i, ∑ k, star (b k i) * b k i = 1) :
    Isometry (finiteColumn (paddedCoefficients b)) := by
  apply (finiteColumn (paddedCoefficients b)).isometry_iff_adjoint_comp_self.mpr
  simpa only [ContinuousLinearMap.one_def] using padded_normalization b hb

/-- The designated finite-output embedding preserves the matrix-unit involution. -/
 theorem outputMatrixUnit_adjoint (i j : I) :
    (outputMatrixUnit (K := K) (H := H) i j).adjoint = outputMatrixUnit j i := by
  simp only [outputMatrixUnit, map_sum, adjoint_comp, adjoint_adjoint]

/-- The output acts on I and leaves the whole finite Option K environment untouched. -/
 theorem outputMatrixUnit_mul (i j k l : I) :
    outputMatrixUnit (K := K) (H := H) i j ∘L outputMatrixUnit k l =
      if j = k then outputMatrixUnit i l else 0 := by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  rintro ⟨a,t⟩
  by_cases hjk : j = k <;> by_cases hai : a = i <;>
    simp [comp_apply, outputMatrixUnit_apply, hjk, hai]

 theorem outputMatrixUnit_unital :
    (∑ i : I, outputMatrixUnit (K := K) (H := H) i i) =
      ContinuousLinearMap.id ℂ _ := by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  rintro ⟨a,t⟩
  change (PiLp.proj (𝕜 := ℂ) 2 (fun _ : I × Option K => H) (a,t))
    ((∑ i : I, outputMatrixUnit i i) x) = x (a,t)
  simp [outputMatrixUnit_apply]

 theorem padded_blank_orthogonal (b : K → I → H →L[ℂ] H) (i₀ : I) :
    (coreInj (i₀, none)).adjoint ∘L finiteColumn (paddedCoefficients b) = 0 ∧
    (finiteColumn (paddedCoefficients b)).adjoint ∘L coreInj (i₀, none) = 0 := by
  simp [paddedCoefficients]

def finiteOutputUnitary (b : K → I → H →L[ℂ] H) (i₀ : I) :
    Core (I × Option K) H →L[ℂ] Core (I × Option K) H :=
  columnSwap (coreInj (i₀, none)) (finiteColumn (paddedCoefficients b))

/-- Two-sided bounded-operator unitarity, derived from coefficient normalization. -/
 theorem finiteOutputUnitary_unitary (b : K → I → H →L[ℂ] H) (i₀ : I)
    (hb : ∑ i, ∑ k, star (b k i) * b k i = 1) :
    (finiteOutputUnitary b i₀).adjoint ∘L finiteOutputUnitary b i₀ =
      ContinuousLinearMap.id ℂ _ ∧
    finiteOutputUnitary b i₀ ∘L (finiteOutputUnitary b i₀).adjoint =
      ContinuousLinearMap.id ℂ _ := by
  have he : (coreInj (i₀, none) : H →L[ℂ] Core (I × Option K) H).adjoint ∘L
      coreInj (i₀, none) = ContinuousLinearMap.id ℂ H := by simp [ContinuousLinearMap.one_def]
  have hs := columnSwap_square (coreInj (i₀, none))
    (finiteColumn (paddedCoefficients b)) he (padded_normalization b hb)
    (padded_blank_orthogonal b i₀).1 (padded_blank_orthogonal b i₀).2
  simp only [finiteOutputUnitary, columnSwap_adjoint]
  exact ⟨hs, hs⟩

 theorem finiteOutputUnitary_blank (b : K → I → H →L[ℂ] H) (i₀ : I) :
    finiteOutputUnitary b i₀ ∘L coreInj (i₀, none) =
      finiteColumn (paddedCoefficients b) := by
  apply columnSwap_inj
  · simp [ContinuousLinearMap.one_def]
  · exact (padded_blank_orthogonal b i₀).2

/-- Actual unitary-blank compression realizes every output matrix unit coefficient. -/
 theorem finiteOutputUnitary_compression (b : K → I → H →L[ℂ] H) (i₀ i j : I) :
    (coreInj (i₀, none)).adjoint ∘L (finiteOutputUnitary b i₀).adjoint ∘L
      outputMatrixUnit i j ∘L finiteOutputUnitary b i₀ ∘L coreInj (i₀, none) =
        ∑ k, star (b k i) * b k j := by
  have ha := congrArg ContinuousLinearMap.adjoint (finiteOutputUnitary_blank b i₀)
  simp only [adjoint_comp] at ha
  rw [← comp_assoc (coreInj (i₀, none)).adjoint (finiteOutputUnitary b i₀).adjoint, ha]
  simp only [comp_assoc, finiteOutputUnitary_blank]
  exact padded_compression b i j

/-- Explicit matrix entries of the finite swap, in the original operator algebra. -/
 theorem columnSwap_coefficient (c : A → H →L[ℂ] H) (e a z : A) :
    (coreInj a).adjoint ∘L columnSwap (coreInj e) (finiteColumn c) ∘L coreInj z =
      (if a = z then 1 else 0) -
      (if a = e then (if z = e then 1 else 0) else 0) -
      c a * star (c z) + (if z = e then c a else 0) +
      (if a = e then star (c z) else 0) := by
  ext x
  by_cases hae : a = e <;> by_cases hze : z = e <;> by_cases haz : a = z <;>
    simp [columnSwap, finiteColumn_adjoint_apply, coreInj_apply,
      PiLp.single_apply, Pi.single_apply, hae, hze, haz, eq_comm,
      star_eq_adjoint, mul_apply_eq_comp, apply_ite]

/-- Each entry of the unitary lies in the same residual algebra as the supplied b.
There is no ambient-factorization assertion in this statement. -/
 theorem finiteOutputUnitary_mem (R : StarSubalgebra ℂ (H →L[ℂ] H))
    (b : K → I → H →L[ℂ] H) (i₀ : I) (hbR : ∀ k i, b k i ∈ R)
    (a z : I × Option K) :
    (coreInj a).adjoint ∘L finiteOutputUnitary b i₀ ∘L coreInj z ∈ R := by
  have hc (t : I × Option K) : paddedCoefficients b t ∈ R := by
    rcases t with ⟨i,k⟩
    cases k with
    | none => exact R.zero_mem
    | some k => exact hbR k i
  have hd (p : Prop) [Decidable p] : (if p then (1 : H →L[ℂ] H) else 0) ∈ R := by
    split_ifs <;> simp
  have hdd : (if a = (i₀,none) then
      (if z = (i₀,none) then (1 : H →L[ℂ] H) else 0) else 0) ∈ R := by
    split_ifs <;> simp
  rw [finiteOutputUnitary, columnSwap_coefficient]
  apply R.add_mem
  · apply R.add_mem
    · exact R.sub_mem (R.sub_mem (hd (a = z)) hdd)
        (R.mul_mem (hc a) (R.star_mem' (hc z)))
    · split_ifs
      · exact hc a
      · exact R.zero_mem
  · split_ifs
    · exact R.star_mem' (hc z)
    · exact R.zero_mem

/-- Connected coefficient-form realization: same-algebra finite unitary and exact
matrix-unit compression; complete positivity/Choi production of b is a separate interface. -/
 theorem coefficient_finite_output_realization
    (R : StarSubalgebra ℂ (H →L[ℂ] H)) (b : K → I → H →L[ℂ] H)
    (i₀ : I) (hbR : ∀ k i, b k i ∈ R)
    (hb : ∑ i, ∑ k, star (b k i) * b k i = 1) :
    ∃ U : Core (I × Option K) H →L[ℂ] Core (I × Option K) H,
      (U.adjoint ∘L U = ContinuousLinearMap.id ℂ _ ∧
        U ∘L U.adjoint = ContinuousLinearMap.id ℂ _) ∧
      (∀ a z, (coreInj a).adjoint ∘L U ∘L coreInj z ∈ R) ∧
      (∀ i j, (coreInj (i₀,none)).adjoint ∘L U.adjoint ∘L
        outputMatrixUnit i j ∘L U ∘L coreInj (i₀,none) =
          ∑ k, star (b k i) * b k j) := by
  exact ⟨finiteOutputUnitary b i₀, finiteOutputUnitary_unitary b i₀ hb,
    finiteOutputUnitary_mem R b i₀ hbR, finiteOutputUnitary_compression b i₀⟩

end C124
