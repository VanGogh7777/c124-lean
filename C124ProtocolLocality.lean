module

public import C124ProductProtocol

@[expose] public section

noncomputable section
open scoped BigOperators CStarAlgebra ComplexOrder

namespace C124Operational
variable {A B C H : Type*} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem amplified_AB_commute (U : CStarMatrix A A (H →L[ℂ] H))
    (V : CStarMatrix B B (H →L[ℂ] H))
    (h : ∀ i j k l, Commute (U i j) (V k l)) :
    Commute (C124Density.liftA (F := C) U) (C124Density.liftB (F := C) V) := by
  apply CStarMatrix.ext
  rintro ⟨i,j,k⟩ ⟨a,b,c⟩
  simp only [CStarMatrix.mul_apply, C124Density.liftA_apply, C124Density.liftB_apply,
    Fintype.sum_prod_type]
  by_cases hk : k = c
  · subst c
    simpa [Prod.ext_iff, ite_and] using (h i a j b).eq
  · simp [Prod.ext_iff, ite_and, hk]

theorem amplified_AC_commute (U : CStarMatrix A A (H →L[ℂ] H))
    (V : CStarMatrix C C (H →L[ℂ] H))
    (h : ∀ i j k l, Commute (U i j) (V k l)) :
    Commute (C124Density.liftA (E := B) U) (C124Density.liftC (E := B) V) := by
  apply CStarMatrix.ext
  rintro ⟨i,j,k⟩ ⟨a,b,c⟩
  simp only [CStarMatrix.mul_apply, C124Density.liftA_apply, C124Density.liftC_apply,
    Fintype.sum_prod_type]
  by_cases hj : j = b
  · subst b
    simpa [Prod.ext_iff, ite_and] using (h i a k c).eq
  · simp [Prod.ext_iff, ite_and, hj]

theorem amplified_BC_commute (U : CStarMatrix B B (H →L[ℂ] H))
    (V : CStarMatrix C C (H →L[ℂ] H))
    (h : ∀ i j k l, Commute (U i j) (V k l)) :
    Commute (C124Density.liftB (D := A) U) (C124Density.liftC (D := A) V) := by
  apply CStarMatrix.ext
  rintro ⟨i,j,k⟩ ⟨a,b,c⟩
  simp only [CStarMatrix.mul_apply, C124Density.liftB_apply, C124Density.liftC_apply,
    Fintype.sum_prod_type]
  by_cases hi : i = a
  · subst a
    simpa [Prod.ext_iff, ite_and] using (h j b k c).eq
  · simp [Prod.ext_iff, ite_and, hi]

theorem block_commute {T : Type*} [Fintype T] [DecidableEq T]
    (U V : CStarMatrix T T (H →L[ℂ] H)) (h : Commute U V) :
    Commute (C124Block.blockOperator U) (C124Block.blockOperator V) := by
  change C124Block.blockOperator U * C124Block.blockOperator V =
    C124Block.blockOperator V * C124Block.blockOperator U
  rw [← C124Block.blockOperator_mul, ← C124Block.blockOperator_mul, h.eq]

/-- The three actual finite-ancilla local unitary amplifications commute on the
one physical direct sum. Their ordered product is jointController. -/
theorem protocol_amplifications_commute
    {RA RB RC : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hAB : Commutes RA RB) (hAC : Commutes RA RC) (hBC : Commutes RB RC)
    (a : Protocol A H RA) (b : Protocol B H RB) (c : Protocol C H RC) :
    Commute (C124Block.blockOperator (C124Density.liftA (F := C × Fin c.work) a.ambientMatrix))
      (C124Block.blockOperator (C124Density.liftB (F := C × Fin c.work) b.ambientMatrix)) ∧
    Commute (C124Block.blockOperator (C124Density.liftA (E := B × Fin b.work) a.ambientMatrix))
      (C124Block.blockOperator (C124Density.liftC (E := B × Fin b.work) c.ambientMatrix)) ∧
    Commute (C124Block.blockOperator (C124Density.liftB (D := A × Fin a.work) b.ambientMatrix))
      (C124Block.blockOperator (C124Density.liftC (D := A × Fin a.work) c.ambientMatrix)) := by
  refine ⟨block_commute _ _ (amplified_AB_commute _ _ ?_),
    block_commute _ _ (amplified_AC_commute _ _ ?_),
    block_commute _ _ (amplified_BC_commute _ _ ?_)⟩
  · intro i j k l
    exact hAB (a.U i j) (b.U k l)
  · intro i j k l
    exact hAC (a.U i j) (c.U k l)
  · intro i j k l
    exact hBC (b.U i j) (c.U k l)

end C124Operational
