module

public import C124RepresentedGeometry

@[expose] public section

noncomputable section
open scoped BigOperators CStarAlgebra ComplexOrder InnerProductSpace
open ContinuousLinearMap

namespace C124Represented
variable {D E F H H0 : Type*} [Fintype D] [DecidableEq D]
  [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]

def Corner.swapAB (s : Corner D E F H H0) : Corner E D F H H0 where
  A := s.B
  B := s.A
  C := s.C
  AB := s.AB.symm
  AC := s.BC
  BC := s.AC
  base := s.base
  range_base := by
    rw [s.range_base]
    congr 1
    exact congrArg (fun T : H →L[ℂ] H => T.toLinearMap) (s.AB.qq.left_comm s.C.q)

def Corner.rotate (s : Corner D E F H H0) : Corner F D E H H0 where
  A := s.C
  B := s.A
  C := s.B
  AB := s.AC.symm
  AC := s.BC.symm
  BC := s.AB
  base := s.base
  range_base := by
    rw [s.range_base]
    congr 1
    rw [s.AC.qq.symm.left_comm, s.BC.qq.symm.eq]

theorem Corner.swapAB_W (s : Corner D E F H H0) (p : D × E × F) :
    s.swapAB.W (p.2.1, p.1, p.2.2) = s.W p := by
  change (s.B.v p.2.1 * (s.A.v p.1 * s.C.v p.2.2)) ∘L s.b = _
  rw [(s.AB.vv p.1 p.2.1).symm.left_comm]
  rfl

theorem Corner.rotate_W (s : Corner D E F H H0) (p : D × E × F) :
    s.rotate.W (p.2.2, p.1, p.2.1) = s.W p := by
  change (s.C.v p.2.2 * (s.A.v p.1 * s.B.v p.2.1)) ∘L s.b = _
  rw [(s.AC.vv p.1 p.2.2).symm.left_comm, (s.BC.vv p.2.1 p.2.2).symm.eq]
  rfl

theorem Corner.blockB (s : Corner D E F H H0) (T : H →L[ℂ] H)
    (hA : Local s.A T) (hC : Local s.C T) (p r : D × E × F) :
    (s.W p).adjoint ∘L T ∘L s.W r =
      C124Density.liftB (D := D) (F := F) (localBlocks s.B s.b T) p r := by
  have h := s.swapAB.blockA T hA hC (p.2.1,p.1,p.2.2) (r.2.1,r.1,r.2.2)
  rw [s.swapAB_W, s.swapAB_W] at h
  simpa only [C124Density.liftA_apply, C124Density.liftB_apply, Prod.mk.injEq,
    Corner.swapAB, Corner.b] using h

theorem Corner.blockC (s : Corner D E F H H0) (T : H →L[ℂ] H)
    (hA : Local s.A T) (hB : Local s.B T) (p r : D × E × F) :
    (s.W p).adjoint ∘L T ∘L s.W r =
      C124Density.liftC (D := D) (E := E) (localBlocks s.C s.b T) p r := by
  have h := s.rotate.blockA T hA hB (p.2.2,p.1,p.2.1) (r.2.2,r.1,r.2.1)
  rw [s.rotate_W, s.rotate_W] at h
  simpa only [C124Density.liftA_apply, C124Density.liftC_apply, Prod.mk.injEq,
    Corner.rotate, Corner.b] using h

theorem Corner.compression_blocks (s : Corner D E F H H0) (T : H →L[ℂ] H)
    (M : CStarMatrix (D × E × F) (D × E × F) (H0 →L[ℂ] H0))
    (hM : ∀ p r, (s.W p).adjoint ∘L T ∘L s.W r = M p r) :
    s.J.adjoint ∘L T ∘L s.J = C124Block.blockOperator M := by
  have hm : C124Compression.operatorMatrix (s.J.adjoint ∘L T ∘L s.J) = M := by
    apply CStarMatrix.ext
    intro p r
    change (C124.coreInj p).adjoint ∘L (s.J.adjoint ∘L T ∘L s.J) ∘L
      C124.coreInj r = M p r
    have he : (C124.coreInj p).adjoint ∘L (s.J.adjoint ∘L T ∘L s.J) ∘L
        C124.coreInj r = (s.J ∘L C124.coreInj p).adjoint ∘L T ∘L
          (s.J ∘L C124.coreInj r) := by simp only [adjoint_comp, comp_assoc]
    rw [he, s.J_inj, s.J_inj, hM]
  rw [← C124Compression.blockOperator_operatorMatrix (s.J.adjoint ∘L T ∘L s.J), hm]

theorem Corner.compressionA (s : Corner D E F H H0) (T : H →L[ℂ] H)
    (hB : Local s.B T) (hC : Local s.C T) :
    s.J.adjoint ∘L T ∘L s.J = C124Block.blockOperator
      (C124Density.liftA (E := E) (F := F) (localBlocks s.A s.b T)) :=
  s.compression_blocks T _ (s.blockA T hB hC)
theorem Corner.compressionB (s : Corner D E F H H0) (T : H →L[ℂ] H)
    (hA : Local s.A T) (hC : Local s.C T) :
    s.J.adjoint ∘L T ∘L s.J = C124Block.blockOperator
      (C124Density.liftB (D := D) (F := F) (localBlocks s.B s.b T)) :=
  s.compression_blocks T _ (s.blockB T hA hC)
theorem Corner.compressionC (s : Corner D E F H H0) (T : H →L[ℂ] H)
    (hA : Local s.A T) (hB : Local s.B T) :
    s.J.adjoint ∘L T ∘L s.J = C124Block.blockOperator
      (C124Density.liftC (D := D) (E := E) (localBlocks s.C s.b T)) :=
  s.compression_blocks T _ (s.blockC T hA hB)

/-- Two commuting cuts: the operators may escape their OWN input supports. -/
theorem cut_pair {R : Type*} [Ring R] (p r x y : R)
    (hp : p * p = p) (hr : r * r = r) (hpr : Commute p r)
    (hrx : Commute r x) (hpy : Commute p y) :
    (p * r) * x * (p * r) * y * (p * r) = (p * r) * x * y * (p * r) := by
  calc
    _ = p * x * p * r * r * y * p * r := by
      simp only [mul_assoc, hrx.left_comm, hpr.symm.left_comm]
    _ = p * x * p * r * y * p * r := by
      simp only [mul_assoc, ← mul_assoc r r, hr]
    _ = p * x * r * y * (p * p) * r := by
      simp only [mul_assoc, hpr.left_comm, hpy.left_comm]
    _ = p * x * r * y * p * r := by rw [hp]
    _ = _ := by simp only [mul_assoc, hrx.left_comm]

theorem ordered_cuts {R : Type*} [Ring R] (p r t A B C : R)
    (hp : p * p = p) (hr : r * r = r) (ht : t * t = t)
    (hpr : Commute p r) (hpt : Commute p t) (hrt : Commute r t)
    (Ar : Commute A r) (At : Commute A t) (Bp : Commute B p)
    (Bt : Commute B t) (Cp : Commute C p) (Cr : Commute C r) :
    (p*r*t)*A*(p*r*t)*B*(p*r*t)*C*(p*r*t) = (p*r*t)*A*B*C*(p*r*t) := by
  let Q := p*r*t
  have hQ : Q = r * (p*t) := by dsimp [Q]; rw [hpr.eq, mul_assoc]
  have hpt2 : (p*t)*(p*t) = p*t := by
    rw [hpt.symm.mul_mul_mul_comm, hp, ht]
  have hBC : Q * B * Q * C * Q = Q * B * C * Q := by
    rw [hQ]
    exact cut_pair r (p*t) B C hr hpt2 (hpr.symm.mul_right hrt)
      (Bp.symm.mul_left Bt.symm) Cr.symm
  have hrt2 : (r*t)*(r*t) = r*t := by
    rw [hrt.symm.mul_mul_mul_comm, hr, ht]
  have hABC : Q * A * Q * (B*C) * Q = Q * A * (B*C) * Q := by
    simpa only [Q, mul_assoc] using cut_pair p (r*t) A (B*C) hp hrt2
      (hpr.mul_right hpt) (Ar.symm.mul_left At.symm) (Bp.symm.mul_right Cp.symm)
  calc
    _ = Q * A * (Q * B * Q * C * Q) := by simp only [Q, mul_assoc]
    _ = Q * A * (Q * B * C * Q) := by rw [hBC]
    _ = Q * A * Q * (B*C) * Q := by simp only [mul_assoc]
    _ = _ := by rw [hABC]; simp only [Q, mul_assoc]

theorem Corner.original_ordered_product_compression (s : Corner D E F H H0)
    (TA TB TC : H →L[ℂ] H)
    (hAB : Local s.B TA) (hAC : Local s.C TA)
    (hBA : Local s.A TB) (hBC : Local s.C TB)
    (hCA : Local s.A TC) (hCB : Local s.B TC) :
    s.J.adjoint ∘L (TA * TB * TC) ∘L s.J = C124Block.blockOperator
      (C124Density.liftA (E := E) (F := F) (localBlocks s.A s.b TA) *
       C124Density.liftB (D := D) (F := F) (localBlocks s.B s.b TB) *
       C124Density.liftC (D := D) (E := E) (localBlocks s.C s.b TC)) := by
  let Q := s.A.support * s.B.support * s.C.support
  have hQ : s.J ∘L s.J.adjoint = Q := s.J_support
  have hQJ : Q ∘L s.J = s.J := by
    rw [← hQ]; simp only [comp_assoc, s.J_gram, one_def, comp_id]
  have hJQ : s.J.adjoint ∘L Q = s.J.adjoint := by
    rw [← hQ, ← comp_assoc, s.J_gram, one_def, id_comp]
  have hc := ordered_cuts s.A.support s.B.support s.C.support TA TB TC
    s.A.support_sq s.B.support_sq s.C.support_sq s.AB.support s.AC.support s.BC.support
    hAB.support hAC.support hBA.support hBC.support hCA.support hCB.support
  have he : (s.J.adjoint ∘L TA ∘L s.J) * (s.J.adjoint ∘L TB ∘L s.J) *
      (s.J.adjoint ∘L TC ∘L s.J) = s.J.adjoint ∘L (TA * TB * TC) ∘L s.J := by
    have hj : (s.J.adjoint ∘L TA ∘L s.J) * (s.J.adjoint ∘L TB ∘L s.J) *
        (s.J.adjoint ∘L TC ∘L s.J) =
        s.J.adjoint ∘L (Q * TA * Q * TB * Q * TC * Q) ∘L s.J := by
      simp only [mul_def, comp_assoc, hQJ, ← hQ]
      simp only [← comp_assoc, s.J_gram, one_def, id_comp, comp_id]
    have hc' : Q*TA*Q*TB*Q*TC*Q = Q*TA*TB*TC*Q := hc
    rw [hj, hc']
    change s.J.adjoint ∘L (((Q ∘L TA) ∘L TB) ∘L TC) ∘L (Q ∘L s.J) = _
    rw [hQJ]
    simp only [← comp_assoc, hJQ, mul_def]
  rw [← he, s.compressionA TA hAB hAC, s.compressionB TB hBA hBC,
    s.compressionC TC hCA hCB, ← C124Block.blockOperator_mul, ← C124Block.blockOperator_mul]

end C124Represented
