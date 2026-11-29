module

public import C124ProductCoreComparison
public import OperationalModel

@[expose] public section

noncomputable section
open scoped BigOperators CStarAlgebra ComplexOrder InnerProductSpace
open ContinuousLinearMap

namespace C124Operational
variable {I H : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem ghzFidelity_column {K L : Type*} [Fintype K] [Fintype L]
    (v : K → (I × I × I) → H →L[ℂ] H) (η : L → H) :
    ghzFidelity (columnDensity v η) = (Fintype.card I : ℝ)⁻¹ *
      ∑ k, ∑ l, ‖∑ i : I, v k (i,i,i) (η l)‖ ^ 2 := by
  have he : (∑ i : I, ∑ j : I, columnDensity v η (i,i,i) (j,j,j)) =
      ∑ k, ∑ l, ⟪∑ i : I, v k (i,i,i) (η l), ∑ i : I, v k (i,i,i) (η l)⟫_ℂ := by
    simp only [columnDensity, sum_inner, inner_sum]
    rw [C124Slice.sum_rotate4]
  rw [ghzFidelity, he]
  congr 1
  simp only [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  convert (norm_sq_eq_re_inner (𝕜 := ℂ) (∑ i : I, v k (i,i,i) (η l))).symm using 1 <;> rfl

theorem column_norm_total {P K L : Type*} [Fintype P] [DecidableEq P]
    [Fintype K] [Fintype L] (v : K → P → H →L[ℂ] H) (η : L → H)
    (hv : (∑ p, ∑ k, star (v k p) * v k p) = 1)
    (hη : ∑ l, ‖η l‖ ^ 2 = 1) : (∑ p, ∑ k, ∑ l, ‖v k p (η l)‖ ^ 2) = 1 := by
  have h := congrArg Complex.re (columnDensity_trace v η hv hη)
  change (∑ p, ∑ k, ∑ l, ⟪v k p (η l), v k p (η l)⟫_ℂ).re = 1 at h
  calc
    _ = ∑ p, ∑ k, ∑ l, (⟪v k p (η l), v k p (η l)⟫_ℂ).re := by
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      convert norm_sq_eq_re_inner (𝕜 := ℂ) (v k p (η l)) using 1 <;> rfl
    _ = 1 := by simpa only [Complex.re_sum] using h

theorem diagonal_sum_le (f : I × I × I → ℝ) (hf : ∀ p, 0 ≤ f p) :
    (∑ i : I, f (i,i,i)) ≤ ∑ p, f p := by
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro i _
  calc
    f (i,i,i) ≤ ∑ j : I, f (i,i,j) :=
      Finset.single_le_sum (fun j _ => hf (i,i,j)) (Finset.mem_univ i)
    _ ≤ ∑ j : I, ∑ n : I, f (i,j,n) :=
      Finset.single_le_sum
        (fun j _ => Finset.sum_nonneg (fun n _ => hf (i,j,n))) (Finset.mem_univ i)

theorem ghzFidelity_bounds {K L : Type*} [Fintype K] [Fintype L]
    (v : K → (I × I × I) → H →L[ℂ] H) (η : L → H)
    (hv : (∑ p, ∑ k, star (v k p) * v k p) = 1)
    (hη : ∑ l, ‖η l‖ ^ 2 = 1) : 0 ≤ ghzFidelity (columnDensity v η) ∧
      ghzFidelity (columnDensity v η) ≤ 1 := by
  have hn := column_norm_total v η hv hη
  have hd : (∑ i : I, ∑ k, ∑ l, ‖v k (i,i,i) (η l)‖ ^ 2) ≤ 1 := by
    have h := diagonal_sum_le (fun p => ∑ k, ∑ l, ‖v k p (η l)‖ ^ 2)
      (fun p => Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun l _ => sq_nonneg _)))
    exact h.trans_eq hn
  have hcard : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have hN : (∑ k, ∑ l, ‖∑ i : I, v k (i,i,i) (η l)‖ ^ 2) ≤ (Fintype.card I : ℝ) := by
    calc
      _ ≤ ∑ k, ∑ l, (Fintype.card I : ℝ) * ∑ i : I, ‖v k (i,i,i) (η l)‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro k _
        apply Finset.sum_le_sum
        intro l _
        exact C124.norm_sum_sq_le _
      _ = (Fintype.card I : ℝ) * ∑ i : I, ∑ k, ∑ l, ‖v k (i,i,i) (η l)‖ ^ 2 := by
        simp only [Finset.mul_sum]
        calc
          _ = ∑ k, ∑ i : I, ∑ l, (Fintype.card I : ℝ) * ‖v k (i,i,i) (η l)‖ ^ 2 := by
            apply Finset.sum_congr rfl
            intro k _
            exact Finset.sum_comm
          _ = _ := Finset.sum_comm
      _ ≤ (Fintype.card I : ℝ) * 1 := mul_le_mul_of_nonneg_left hd hcard.le
      _ = _ := mul_one _
  rw [ghzFidelity_column]
  constructor
  · exact mul_nonneg (inv_nonneg.mpr hcard.le)
      (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  · calc
      _ ≤ (Fintype.card I : ℝ)⁻¹ * (Fintype.card I : ℝ) :=
        mul_le_mul_of_nonneg_left hN (inv_nonneg.mpr hcard.le)
      _ = 1 := inv_mul_cancel₀ hcard.ne'

variable {RA RB RC : StarSubalgebra ℂ (H →L[ℂ] H)}

def fidelity {L : Type*} [Fintype L] (a : Protocol I H RA) (b : Protocol I H RB)
    (c : Protocol I H RC) (η : L → H) : ℝ := ghzFidelity (outputDensity a b c η)

theorem fidelity_bounds {L : Type*} [Fintype L]
    (hAB : Commutes RA RB) (hAC : Commutes RA RC) (hBC : Commutes RB RC)
    (a : Protocol I H RA) (b : Protocol I H RB) (c : Protocol I H RC)
    (η : L → H) (hη : ∑ l, ‖η l‖ ^ 2 = 1) :
    0 ≤ fidelity a b c η ∧ fidelity a b c η ≤ 1 :=
  ghzFidelity_bounds _ η (jointCoefficient_normalized hAB hAC hBC a b c) hη

def Protocol.identity (R : StarSubalgebra ℂ (H →L[ℂ] H)) : Protocol I H R where
  work := 1
  work_pos := by decide
  β t := if t = (Classical.choice inferInstance,(0 : Fin 1)) then 1 else 0
  β_unit := by simp
  U := 1
  unit_left := by simp
  unit_right := by simp

/-- Independently defined values of all concrete finite local protocol triples. -/
def operationalValues {L : Type*} [Fintype L]
    (RA RB RC : StarSubalgebra ℂ (H →L[ℂ] H)) (η : L → H) : Set ℝ :=
  Set.range (fun t : Protocol I H RA × Protocol I H RB × Protocol I H RC =>
    fidelity t.1 t.2.1 t.2.2 η)

theorem operationalValues_nonempty {L : Type*} [Fintype L]
    (RA RB RC : StarSubalgebra ℂ (H →L[ℂ] H)) (η : L → H) :
    (operationalValues (I := I) RA RB RC η).Nonempty := by
  exact ⟨_, ⟨(Protocol.identity RA,Protocol.identity RB,Protocol.identity RC),rfl⟩⟩

theorem operationalValues_bounded {L : Type*} [Fintype L]
    (hAB : Commutes RA RB) (hAC : Commutes RA RC) (hBC : Commutes RB RC)
    (η : L → H) (hη : ∑ l, ‖η l‖ ^ 2 = 1) :
    BddAbove (operationalValues (I := I) RA RB RC η) := by
  refine ⟨1,?_⟩
  rintro x ⟨⟨a,b,c⟩,rfl⟩
  exact (fidelity_bounds hAB hAC hBC a b c η hη).2

def operationalQ {L : Type*} [Fintype L]
    (RA RB RC : StarSubalgebra ℂ (H →L[ℂ] H)) (η : L → H) : ℝ :=
  sSup (operationalValues (I := I) RA RB RC η)

end C124Operational
