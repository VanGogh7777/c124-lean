module

public import C124ProtocolTransport

@[expose] public section

noncomputable section
open scoped BigOperators CStarAlgebra ComplexOrder InnerProductSpace
open ContinuousLinearMap

namespace C124Operational
variable {I K J H : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype K] [DecidableEq K] [Nonempty K] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R : StarSubalgebra ℂ (H →L[ℂ] H)}

theorem scalar_star_norm (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  calc
    _ = ⟪z,z⟫_ℂ := (RCLike.inner_apply' z z).symm
    _ = (‖z‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K z
    _ = _ := (Complex.ofReal_pow ‖z‖ 2).symm

theorem scalar_blank_unit_iff {A : Type*} [Fintype A] (β : A → ℂ) :
    (∑ t, star (β t) * β t) = 1 ↔ (∑ t, ‖β t‖ ^ 2) = 1 := by
  have hs : (∑ t, star (β t) * β t) = ((∑ t, ‖β t‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [scalar_star_norm]
    exact (Complex.ofReal_sum _ _).symm
  rw [hs]
  constructor <;> intro h
  · exact_mod_cast h
  · rw [h]
    rfl

/-- Every arbitrary finite normalized local pure blank and finite local unitary
has the identical coefficient map in the Nat-indexed operational class. -/
theorem pure_protocol_realization (β : I × K → ℂ) (hβ : ∑ t, ‖β t‖ ^ 2 = 1)
    (U : CStarMatrix (I × K) (I × K) R)
    (hU : star U * U = 1 ∧ U * star U = 1) :
    ∃ p : Protocol I H R, ∀ i j, p.map (C124UCP.matrixUnit i j) =
      ∑ k : K, star (R.subtype (∑ t : I × K, β t • U (i,k) t)) *
        R.subtype (∑ t : I × K, β t • U (j,k) t) := by
  have hb := (scalar_blank_unit_iff β).mpr hβ
  exact ⟨Protocol.ofFinite β hb U hU, Protocol.ofFinite_map β hb U hU⟩

/-- The original local unitary with identity on a discarded finite purifier. -/
def workAmplify (U : CStarMatrix (I × K) (I × K) R) :
    CStarMatrix (I × (K × J)) (I × (K × J)) R :=
  CStarMatrix.ofMatrix fun a b => if a.2.2 = b.2.2 then U (a.1,a.2.1) (b.1,b.2.1) else 0

theorem workAmplify_mul (U V : CStarMatrix (I × K) (I × K) R) :
    workAmplify (J := J) (U * V) = workAmplify U * workAmplify V := by
  apply CStarMatrix.ext
  rintro ⟨i,k,r⟩ ⟨j,l,s⟩
  rw [CStarMatrix.mul_apply]
  change (if r = s then (U * V) (i,k) (j,l) else 0) =
    ∑ t : I × (K × J),
      (if r = t.2.2 then U (i,k) (t.1,t.2.1) else 0) *
        (if t.2.2 = s then V (t.1,t.2.1) (j,l) else 0)
  simp only [Fintype.sum_prod_type]
  by_cases h : r = s
  · subst s
    simp [CStarMatrix.mul_apply, Fintype.sum_prod_type]
  · simp [h]

theorem workAmplify_star (U : CStarMatrix (I × K) (I × K) R) :
    workAmplify (J := J) (star U) = star (workAmplify U) := by
  apply CStarMatrix.ext
  rintro ⟨i,k,r⟩ ⟨j,l,s⟩
  change (if r = s then star (U (j,l) (i,k)) else 0) =
    star (if s = r then U (j,l) (i,k) else 0)
  by_cases h : r = s <;> simp [h, eq_comm]

theorem workAmplify_one : workAmplify (I := I) (K := K) (J := J) (R := R) 1 = 1 := by
  apply CStarMatrix.ext
  rintro ⟨i,k,r⟩ ⟨j,l,s⟩
  change (if r = s then (1 : CStarMatrix (I × K) (I × K) R) (i,k) (j,l) else 0) =
    (1 : CStarMatrix (I × (K × J)) (I × (K × J)) R) (i,k,r) (j,l,s)
  by_cases hi : i = j <;> by_cases hk : k = l <;> by_cases hr : r = s <;>
    simp [CStarMatrix.one_apply, Prod.ext_iff, hi, hk, hr]

theorem workAmplify_unitary (U : CStarMatrix (I × K) (I × K) R)
    (hU : star U * U = 1 ∧ U * star U = 1) :
    star (workAmplify (J := J) U) * workAmplify U = 1 ∧
      workAmplify (J := J) U * star (workAmplify U) = 1 := by
  constructor
  · rw [← workAmplify_star, ← workAmplify_mul, hU.1, workAmplify_one]
  · rw [← workAmplify_star, ← workAmplify_mul, hU.2, workAmplify_one]

def purifiedBlank (α : CStarMatrix (I × K) (I × K) ℂ) (hα : 0 ≤ α) :
    I × (K × (I × K)) → ℂ := fun t => C124Density.densityFactor α hα (t.1,t.2.1) t.2.2

theorem purifiedBlank_normalized (α : CStarMatrix (I × K) (I × K) ℂ) (hα : 0 ≤ α)
    (htr : (∑ t, α t t) = 1) :
    (∑ t, star (purifiedBlank α hα t) * purifiedBlank α hα t) = 1 := by
  let B := C124Density.densityFactor α hα
  have he (t : I × K) : (∑ r : I × K, star (B t r) * B t r) = α t t := by
    have h := congrArg (fun M : CStarMatrix (I × K) (I × K) ℂ => M t t)
      (C124Density.densityFactor_gram α hα)
    simpa only [CStarMatrix.mul_apply, CStarMatrix.star_apply, B, mul_comm] using h
  calc
    _ = ∑ t : I × K, ∑ r : I × K, star (B t r) * B t r := by
      simp only [purifiedBlank, B, Fintype.sum_prod_type]
    _ = ∑ t : I × K, α t t := by simp_rw [he]
    _ = 1 := htr

def purificationColumn (α : CStarMatrix (I × K) (I × K) ℂ) (hα : 0 ≤ α)
    (U : CStarMatrix (I × K) (I × K) R) (k : K) (r : I × K) (i : I) : R :=
  ∑ t : I × K, C124Density.densityFactor α hα t r • U (i,k) t

theorem purified_column (α : CStarMatrix (I × K) (I × K) ℂ) (hα : 0 ≤ α)
    (U : CStarMatrix (I × K) (I × K) R) (k : K) (r : I × K) (i : I) :
    (∑ t : I × (K × (I × K)), purifiedBlank α hα t •
      workAmplify U (i,k,r) t) = purificationColumn α hα U k r i := by
  let e := Equiv.prodAssoc I K (I × K)
  calc
    _ = ∑ t : (I × K) × (I × K), purifiedBlank α hα (e t) •
        workAmplify U (i,k,r) (e t) :=
      (e.sum_comp (fun t : I × (K × (I × K)) =>
        purifiedBlank α hα t • workAmplify U (i,k,r) t)).symm
    _ = ∑ s : I × K, ∑ q : I × K, purifiedBlank α hα (e (s,q)) •
        workAmplify U (i,k,r) (e (s,q)) := Fintype.sum_prod_type _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      change (∑ q : I × K, C124Density.densityFactor α hα s q •
        (if r = q then U (i,k) s else 0)) = C124Density.densityFactor α hα s r • U (i,k) s
      rw [Finset.sum_eq_single r]
      · simp
      · intro q _ hqr
        simp [Ne.symm hqr]
      · simp

/-- Literal finite local mixed-blank Heisenberg matrix coefficient, with the
same reversed density pairing as the original product state. -/
def mixedObservable (α : CStarMatrix (I × K) (I × K) ℂ)
    (U : CStarMatrix (I × K) (I × K) R) (i j : I) : R :=
  ∑ s : I × K, ∑ t : I × K, α t s • ∑ k : K, star (U (i,k) s) * U (j,k) t

theorem purification_gram (α : CStarMatrix (I × K) (I × K) ℂ) (hα : 0 ≤ α)
    (U : CStarMatrix (I × K) (I × K) R) (i j : I) :
    (∑ k : K, ∑ r : I × K, star (purificationColumn α hα U k r i) *
      purificationColumn α hα U k r j) = mixedObservable α U i j := by
  let B := C124Density.densityFactor α hα
  have he (s t : I × K) : (∑ r : I × K, B t r * star (B s r)) = α t s := by
    have h := congrArg (fun M : CStarMatrix (I × K) (I × K) ℂ => M t s)
      (C124Density.densityFactor_gram α hα)
    exact h
  have hc (k : K) (r : I × K) :
      star (purificationColumn α hα U k r i) * purificationColumn α hα U k r j =
        ∑ s : I × K, ∑ t : I × K,
          (B t r * star (B s r)) • (star (U (i,k) s) * U (j,k) t) := by
    simp only [purificationColumn, star_sum, Finset.sum_mul, Finset.mul_sum,
      star_smul, smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul, B]
    exact Finset.sum_comm
  simp_rw [hc]
  rw [C124Slice.sum_rotate4]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum, ← Finset.sum_smul, he, mixedObservable]

/-- A finite mixed local blank is purified locally, with unchanged U acting as
identity on the discarded purifier, then reindexed into the same protocol class. -/
theorem mixed_protocol_realization (α : CStarMatrix (I × K) (I × K) ℂ) (hα : 0 ≤ α)
    (htr : (∑ t, α t t) = 1) (U : CStarMatrix (I × K) (I × K) R)
    (hU : star U * U = 1 ∧ U * star U = 1) :
    ∃ p : Protocol I H R, ∀ i j,
      p.map (C124UCP.matrixUnit i j) = R.subtype (mixedObservable α U i j) := by
  let β := purifiedBlank α hα
  have hβ := purifiedBlank_normalized α hα htr
  let V : CStarMatrix (I × (K × (I × K))) (I × (K × (I × K))) R := workAmplify U
  have hV := workAmplify_unitary (J := I × K) U hU
  let p : Protocol I H R := Protocol.ofFinite β hβ V hV
  refine ⟨p,fun i j => ?_⟩
  have hm := Protocol.ofFinite_map β hβ V hV i j
  have hcol (k : K) (r : I × K) :
      (∑ t, β t • V (i,k,r) t) = purificationColumn α hα U k r i :=
    purified_column α hα U k r i
  have hcol' (k : K) (r : I × K) :
      (∑ t, β t • V (j,k,r) t) = purificationColumn α hα U k r j :=
    purified_column α hα U k r j
  calc
    _ = ∑ k : K × (I × K), star (R.subtype (∑ t, β t • V (i,k) t)) *
        R.subtype (∑ t, β t • V (j,k) t) := hm
    _ = ∑ k : K, ∑ r : I × K,
        star (R.subtype (purificationColumn α hα U k r i)) *
          R.subtype (purificationColumn α hα U k r j) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro r _
      exact congrArg₂ (fun x y : H →L[ℂ] H => star x * y)
        (congrArg R.subtype (hcol k r)) (congrArg R.subtype (hcol' k r))
    _ = R.subtype (∑ k : K, ∑ r : I × K,
        star (purificationColumn α hα U k r i) * purificationColumn α hα U k r j) := by
      simp only [map_sum, map_star, map_mul]
    _ = _ := congrArg R.subtype (purification_gram α hα U i j)

theorem operator_output_pair
    (V : C124.Core (I × K) H →L[ℂ] C124.Core (I × K) H)
    (s t : I × K) (i j : I) :
    (C124.coreInj s).adjoint ∘L V.adjoint ∘L
        (outputHom (I := I) (K := K) (H := H)) (C124UCP.matrixUnit i j) ∘L V ∘L C124.coreInj t =
      ∑ k : K, star ((C124.coreInj (i,k)).adjoint ∘L V ∘L C124.coreInj s) *
        ((C124.coreInj (j,k)).adjoint ∘L V ∘L C124.coreInj t) := by
  rw [outputHom_matrixUnit]
  calc
    _ = ∑ k : K, ((C124.coreInj s).adjoint ∘L V.adjoint ∘L C124.coreInj (i,k)) ∘L
        ((C124.coreInj (j,k)).adjoint ∘L V ∘L C124.coreInj t) := by
      ext x
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sum_apply, map_sum]
    _ = _ := by
      simp only [star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_assoc]

/-- The mixed coefficient is the actual finite-ancilla density trace pairing of
the full physical U* out(e_ij) U, before purifying or discarding any work. -/
theorem mixedObservable_physical (α : CStarMatrix (I × K) (I × K) ℂ)
    (U : CStarMatrix (I × K) (I × K) R) (i j : I) :
    R.subtype (mixedObservable α U i j) =
      ∑ s : I × K, ∑ t : I × K, α t s •
        ((C124.coreInj s).adjoint ∘L
          (C124Block.blockOperator (U.map R.subtype)).adjoint ∘L
            (outputHom (I := I) (K := K) (H := H)) (C124UCP.matrixUnit i j) ∘L
              C124Block.blockOperator (U.map R.subtype) ∘L C124.coreInj t) := by
  simp only [mixedObservable, map_sum, map_smul, map_mul, map_star,
    operator_output_pair, C124Block.blockOperator_blocks, CStarMatrix.map_apply]

end C124Operational
