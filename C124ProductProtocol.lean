module

public import C124JointOutput

@[expose] public section

noncomputable section
open scoped BigOperators CStarAlgebra ComplexOrder InnerProductSpace
open ContinuousLinearMap

namespace C124Operational
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section Tensor
variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem tensor_left_unit (U : CStarMatrix A A (H →L[ℂ] H))
    (V : CStarMatrix B B (H →L[ℂ] H))
    (hc : ∀ a b c d, Commute (U a b) (V c d))
    (hcs : ∀ a b c d, Commute (U a b) (star (V c d)))
    (hU : star U * U = 1) (hV : star V * V = 1) :
    star (C124Density.tensorOrdered U V) * C124Density.tensorOrdered U V = 1 := by
  have hu (a b : A) : (∑ k, star (U k a) * U k b) = if a = b then 1 else 0 := by
    have h := congrArg (fun M : CStarMatrix A A (H →L[ℂ] H) => M a b) hU
    simpa only [CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.one_apply] using h
  have hv (a b : B) : (∑ k, star (V k a) * V k b) = if a = b then 1 else 0 := by
    have h := congrArg (fun M : CStarMatrix B B (H →L[ℂ] H) => M a b) hV
    simpa only [CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.one_apply] using h
  apply CStarMatrix.ext
  rintro ⟨a,c⟩ ⟨b,d⟩
  simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, C124Density.tensorOrdered_apply,
    Fintype.sum_prod_type]
  have hg (k : A) (l : B) :
      star (U k a * V l c) * (U k b * V l d) =
        (star (U k a) * U k b) * (star (V l c) * V l d) :=
    gram_mul _ _ _ _ (commute_star_star.mpr (hc k a l c)).symm (hcs k b l c).symm
  simp_rw [hg]
  calc
    _ = (∑ k, star (U k a) * U k b) * (∑ l, star (V l c) * V l d) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    _ = (1 : CStarMatrix (A × B) (A × B) (H →L[ℂ] H)) (a,c) (b,d) := by
      rw [hu, hv]
      by_cases hab : a = b <;> by_cases hcd : c = d <;>
        simp [CStarMatrix.one_apply, hab, hcd, Prod.ext_iff]

theorem tensor_star (U : CStarMatrix A A (H →L[ℂ] H))
    (V : CStarMatrix B B (H →L[ℂ] H))
    (hc : ∀ a b c d, Commute (U a b) (V c d)) :
    C124Density.tensorOrdered (star U) (star V) = star (C124Density.tensorOrdered U V) := by
  apply CStarMatrix.ext
  rintro ⟨a,c⟩ ⟨b,d⟩
  simp only [C124Density.tensorOrdered_apply, CStarMatrix.star_apply, star_mul]
  exact (commute_star_star.mpr (hc b a d c)).eq

theorem tensor_unitary (U : CStarMatrix A A (H →L[ℂ] H))
    (V : CStarMatrix B B (H →L[ℂ] H))
    (hc : ∀ a b c d, Commute (U a b) (V c d))
    (hcs : ∀ a b c d, Commute (U a b) (star (V c d)))
    (hU : star U * U = 1 ∧ U * star U = 1)
    (hV : star V * V = 1 ∧ V * star V = 1) :
    star (C124Density.tensorOrdered U V) * C124Density.tensorOrdered U V = 1 ∧
      C124Density.tensorOrdered U V * star (C124Density.tensorOrdered U V) = 1 := by
  refine ⟨tensor_left_unit U V hc hcs hU.1 hV.1, ?_⟩
  have h := tensor_left_unit (star U) (star V)
    (fun a b c d => commute_star_star.mpr (hc b a d c))
    (fun a b c d => by
      simpa only [CStarMatrix.star_apply, star_star] using
        (commute_star_comm.mpr (hcs b a d c)))
    (by simpa using hU.2) (by simpa using hV.2)
  rw [tensor_star U V hc, star_star] at h
  exact h

theorem tensor_column (U : CStarMatrix A A (H →L[ℂ] H))
    (V : CStarMatrix B B (H →L[ℂ] H)) (β : A → ℂ) (γ : B → ℂ) (a : A) (b : B) :
    (∑ t : A × B, (β t.1 * γ t.2) • C124Density.tensorOrdered U V (a,b) t) =
      (∑ t, β t • U a t) * (∑ t, γ t • V b t) := by
  simp only [Fintype.sum_prod_type, C124Density.tensorOrdered_apply,
    Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro s _
  rw [mul_comm (β s) (γ t)]
end Tensor

section Physical
variable {IA IB IC : Type*}
  [Fintype IA] [DecidableEq IA] [Fintype IB] [DecidableEq IB]
  [Fintype IC] [DecidableEq IC]
  {RA RB RC : StarSubalgebra ℂ (H →L[ℂ] H)}

def Protocol.ambientMatrix {I : Type*} [Fintype I] [DecidableEq I]
    {R : StarSubalgebra ℂ (H →L[ℂ] H)} (p : Protocol I H R) :
    CStarMatrix (I × Fin p.work) (I × Fin p.work) (H →L[ℂ] H) := p.U.map R.subtype

theorem Protocol.coefficient_ambient {I : Type*} [Fintype I] [DecidableEq I]
    {R : StarSubalgebra ℂ (H →L[ℂ] H)} (p : Protocol I H R) (k : Fin p.work) (i : I) :
    (p.coefficient k i : H →L[ℂ] H) = ∑ t, p.β t • p.ambientMatrix (i,k) t := by
  change R.subtype (∑ t, p.β t • p.U (i,k) t) = _
  simp only [map_sum, map_smul, Protocol.ambientMatrix, CStarMatrix.map_apply,
    StarSubalgebra.subtype_apply]

theorem Protocol.ambientMatrix_unitary {I : Type*} [Fintype I] [DecidableEq I]
    {R : StarSubalgebra ℂ (H →L[ℂ] H)} (p : Protocol I H R) :
    star p.ambientMatrix * p.ambientMatrix = 1 ∧
      p.ambientMatrix * star p.ambientMatrix = 1 := by
  constructor
  · apply C124Block.blockOperator_injective
    rw [C124Block.blockOperator_mul, C124Block.blockOperator_star,
      C124Block.blockOperator_one]
    exact p.controller_unitary.1
  · apply C124Block.blockOperator_injective
    rw [C124Block.blockOperator_mul, C124Block.blockOperator_star,
      C124Block.blockOperator_one]
    exact p.controller_unitary.2

abbrev Ancillas (a : Protocol IA H RA) (b : Protocol IB H RB) (c : Protocol IC H RC) :=
  (IA × Fin a.work) × (IB × Fin b.work) × (IC × Fin c.work)

def jointMatrix (a : Protocol IA H RA) (b : Protocol IB H RB) (c : Protocol IC H RC) :
    CStarMatrix (Ancillas a b c) (Ancillas a b c) (H →L[ℂ] H) :=
  C124Density.tensorOrdered a.ambientMatrix
    (C124Density.tensorOrdered b.ambientMatrix c.ambientMatrix)

def jointBlank (a : Protocol IA H RA) (b : Protocol IB H RB) (c : Protocol IC H RC) :
    Ancillas a b c → ℂ := fun t => a.β t.1 * (b.β t.2.1 * c.β t.2.2)

def jointController (a : Protocol IA H RA) (b : Protocol IB H RB) (c : Protocol IC H RC) :=
  C124Block.blockOperator (jointMatrix a b c)

theorem jointMatrix_amplifications (a : Protocol IA H RA) (b : Protocol IB H RB)
    (c : Protocol IC H RC) :
    jointMatrix a b c = C124Density.liftA a.ambientMatrix *
      C124Density.liftB b.ambientMatrix * C124Density.liftC c.ambientMatrix := by
  apply CStarMatrix.ext
  intro p q
  rw [C124Density.liftABC_entries]
  simp only [jointMatrix, C124Density.tensorOrdered_apply, mul_assoc]

theorem jointController_unitary (hAB : Commutes RA RB) (hAC : Commutes RA RC)
    (hBC : Commutes RB RC) (a : Protocol IA H RA) (b : Protocol IB H RB)
    (c : Protocol IC H RC) :
    (jointController a b c).adjoint ∘L jointController a b c = 1 ∧
      jointController a b c ∘L (jointController a b c).adjoint = 1 := by
  have hbc := tensor_unitary b.ambientMatrix c.ambientMatrix
    (fun i j k l => hBC (b.U i j) (c.U k l))
    (fun i j k l => hBC (b.U i j) (star (c.U k l)))
    b.ambientMatrix_unitary c.ambientMatrix_unitary
  have habc := tensor_unitary a.ambientMatrix
    (C124Density.tensorOrdered b.ambientMatrix c.ambientMatrix)
    (fun i j k l => (hAB (a.U i j) (b.U k.1 l.1)).mul_right
      (hAC (a.U i j) (c.U k.2 l.2)))
    (fun i j k l => by
      rw [C124Density.tensorOrdered_apply, star_mul]
      exact (hAC (a.U i j) (star (c.U k.2 l.2))).mul_right
        (hAB (a.U i j) (star (b.U k.1 l.1))))
    a.ambientMatrix_unitary hbc
  constructor
  · have h := congrArg C124Block.blockOperator habc.1
    simpa only [C124Block.blockOperator_mul, C124Block.blockOperator_star,
      C124Block.blockOperator_one, jointController, jointMatrix, star_eq_adjoint, mul_def] using h
  · have h := congrArg C124Block.blockOperator habc.2
    simpa only [C124Block.blockOperator_mul, C124Block.blockOperator_star,
      C124Block.blockOperator_one, jointController, jointMatrix, star_eq_adjoint, mul_def] using h

def ancillaEntry (a : Protocol IA H RA) (b : Protocol IB H RB) (c : Protocol IC H RC)
    (p : IA × IB × IC) (k : Fin a.work × Fin b.work × Fin c.work) : Ancillas a b c :=
  ((p.1,k.1),(p.2.1,k.2.1),(p.2.2,k.2.2))

theorem jointMatrix_column (a : Protocol IA H RA) (b : Protocol IB H RB)
    (c : Protocol IC H RC) (p : IA × IB × IC)
    (k : Fin a.work × Fin b.work × Fin c.work) :
    (∑ t, jointBlank a b c t • jointMatrix a b c (ancillaEntry a b c p k) t) =
      jointCoefficient a b c k p := by
  rw [show jointBlank a b c =
    (fun t : Ancillas a b c => a.β t.1 * (b.β t.2.1 * c.β t.2.2)) from rfl]
  change (∑ t, (a.β t.1 * (b.β t.2.1 * c.β t.2.2)) •
    C124Density.tensorOrdered a.ambientMatrix
      (C124Density.tensorOrdered b.ambientMatrix c.ambientMatrix)
      ((p.1,k.1),(p.2.1,k.2.1),(p.2.2,k.2.2)) t) = _
  rw [tensor_column a.ambientMatrix (C124Density.tensorOrdered b.ambientMatrix c.ambientMatrix)
    a.β (fun t => b.β t.1 * c.β t.2) (p.1,k.1) ((p.2.1,k.2.1),(p.2.2,k.2.2)),
    tensor_column b.ambientMatrix c.ambientMatrix b.β c.β (p.2.1,k.2.1) (p.2.2,k.2.2)]
  rw [jointCoefficient, a.coefficient_ambient, b.coefficient_ambient, c.coefficient_ambient]
  exact (mul_assoc _ _ _).symm

theorem scalar_product_normalized {A B : Type*} [Fintype A] [Fintype B]
    (β : A → ℂ) (γ : B → ℂ)
    (hβ : ∑ t, star (β t) * β t = 1) (hγ : ∑ t, star (γ t) * γ t = 1) :
    (∑ t : A × B, star (β t.1 * γ t.2) * (β t.1 * γ t.2)) = 1 := by
  have he (a : A) (b : B) :
      star (β a * γ b) * (β a * γ b) = (star (β a) * β a) * (star (γ b) * γ b) := by
    rw [star_mul]
    ring
  simp only [Fintype.sum_prod_type, he]
  calc
    _ = (∑ a, star (β a) * β a) * (∑ b, star (γ b) * γ b) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    _ = 1 := by rw [hβ, hγ]; simp

theorem jointBlank_normalized (a : Protocol IA H RA) (b : Protocol IB H RB)
    (c : Protocol IC H RC) : (∑ t, star (jointBlank a b c t) * jointBlank a b c t) = 1 := by
  have hbc : (∑ t : (IB × Fin b.work) × (IC × Fin c.work),
      star (b.β t.1 * c.β t.2) * (b.β t.1 * c.β t.2)) = 1 :=
    scalar_product_normalized b.β c.β b.β_unit c.β_unit
  change (∑ t : (IA × Fin a.work) × ((IB × Fin b.work) × (IC × Fin c.work)),
    star (a.β t.1 * (b.β t.2.1 * c.β t.2.2)) *
      (a.β t.1 * (b.β t.2.1 * c.β t.2.2))) = 1
  exact scalar_product_normalized a.β
    (fun t : (IB × Fin b.work) × (IC × Fin c.work) => b.β t.1 * c.β t.2) a.β_unit hbc

def jointBlankEmbedding (a : Protocol IA H RA) (b : Protocol IB H RB)
    (c : Protocol IC H RC) : H →L[ℂ] C124.Core (Ancillas a b c) H :=
  C124.finiteColumn fun t => jointBlank a b c t • 1

theorem jointBlankEmbedding_gram (a : Protocol IA H RA) (b : Protocol IB H RB)
    (c : Protocol IC H RC) :
    (jointBlankEmbedding a b c).adjoint ∘L jointBlankEmbedding a b c = 1 := by
  rw [jointBlankEmbedding, C124.finiteColumn_adjoint_mul]
  simp only [star_smul, star_one, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul,
    mul_comm (jointBlank a b c _) (star (jointBlank a b c _)), ← Finset.sum_smul,
    jointBlank_normalized a b c, one_smul]

theorem jointController_blank (a : Protocol IA H RA) (b : Protocol IB H RB)
    (c : Protocol IC H RC) :
    jointController a b c ∘L jointBlankEmbedding a b c = C124.finiteColumn
      (fun t : Ancillas a b c => jointCoefficient a b c
        (t.1.2,t.2.1.2,t.2.2.2) (t.1.1,t.2.1.1,t.2.2.1)) := by
  ext x t
  rcases t with ⟨⟨i,k⟩,⟨j,l⟩,⟨m,n⟩⟩
  have h := congrArg (fun f : H →L[ℂ] H => f x)
    (jointMatrix_column a b c (i,j,m) (k,l,n))
  simpa only [jointController, comp_apply, C124Block.blockOperator_apply,
    jointBlankEmbedding, C124.finiteColumn_apply, map_smul, sum_apply, smul_apply,
    ancillaEntry, ContinuousLinearMap.one_def, id_apply] using h

/-- The designated joint output, with every local work register discarded. -/
def jointOutputUnit (a : Protocol IA H RA) (b : Protocol IB H RB)
    (c : Protocol IC H RC) (p q : IA × IB × IC) :
    C124.Core (Ancillas a b c) H →L[ℂ] C124.Core (Ancillas a b c) H :=
  ∑ k : Fin a.work × Fin b.work × Fin c.work,
    C124.coreInj (ancillaEntry a b c p k) ∘L (C124.coreInj (ancillaEntry a b c q k)).adjoint

theorem finiteColumn_output_compression {A K : Type*} [Fintype A] [DecidableEq A]
    [Fintype K] (v : A → H →L[ℂ] H) (f g : K → A) :
    (C124.finiteColumn v).adjoint ∘L
      (∑ k, C124.coreInj (f k) ∘L (C124.coreInj (g k)).adjoint) ∘L C124.finiteColumn v =
        ∑ k, star (v (f k)) * v (g k) := by
  calc
    _ = ∑ k, ((C124.finiteColumn v).adjoint ∘L C124.coreInj (f k)) ∘L
        ((C124.coreInj (g k)).adjoint ∘L C124.finiteColumn v) := by
      ext x
      simp only [comp_apply, sum_apply, map_sum]
    _ = _ := by
      simp only [C124.column_adjoint_inj, C124.inj_adjoint_column, star_eq_adjoint, mul_def]

theorem jointOutput_compression (a : Protocol IA H RA) (b : Protocol IB H RB)
    (c : Protocol IC H RC) (p q : IA × IB × IC) :
    (jointBlankEmbedding a b c).adjoint ∘L (jointController a b c).adjoint ∘L
      jointOutputUnit a b c p q ∘L jointController a b c ∘L jointBlankEmbedding a b c =
        ∑ k, star (jointCoefficient a b c k p) * jointCoefficient a b c k q := by
  calc
    _ = (jointController a b c ∘L jointBlankEmbedding a b c).adjoint ∘L
        jointOutputUnit a b c p q ∘L
          (jointController a b c ∘L jointBlankEmbedding a b c) := by
      simp only [adjoint_comp, comp_assoc]
    _ = _ := by
      rw [jointController_blank]
      rw [jointOutputUnit, finiteColumn_output_compression]
      apply Finset.sum_congr rfl
      rintro ⟨ka,kb,kc⟩ _
      rcases p with ⟨pa,pb,pc⟩
      rcases q with ⟨qa,qb,qc⟩
      rfl

/-- Identification with the physical product blank and the full joint unitary;
no target-density identity was assumed. -/
theorem outputDensity_physical {L : Type*} [Fintype L]
    (a : Protocol IA H RA) (b : Protocol IB H RB) (c : Protocol IC H RC)
    (η : L → H) (p q : IA × IB × IC) :
    outputDensity a b c η p q = C124Represented.vectorState η
      ((jointBlankEmbedding a b c).adjoint ∘L (jointController a b c).adjoint ∘L
        jointOutputUnit a b c q p ∘L jointController a b c ∘L jointBlankEmbedding a b c) := by
  rw [jointOutput_compression]
  exact columnDensity_pairing _ _ _ _

end Physical
end C124Operational
