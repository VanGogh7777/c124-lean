module

public import C124RepresentedColumns
public import OperationalModel

@[expose] public section

noncomputable section
open scoped BigOperators CStarAlgebra ComplexOrder InnerProductSpace
open ContinuousLinearMap

namespace C124Represented
variable {D E F H H0 : Type*} [Fintype D] [DecidableEq D]
  [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]

def Corner.all (s : Corner D E F H H0) : Columns (D × E × F) H :=
  s.A.tensor (s.B.tensor s.C s.BC) (s.AB.tensor_right s.AC s.BC)

theorem Corner.b_gram (s : Corner D E F H H0) : s.b.adjoint ∘L s.b = 1 :=
  (ContinuousLinearMap.isometry_iff_adjoint_comp_self _).mp s.base.isometry

theorem Corner.b_projection (s : Corner D E F H H0) :
    s.b ∘L s.b.adjoint = s.all.q :=
  base_projection s.base s.all.q s.all.q_star s.all.q_sq s.range_base

theorem Corner.factor_fixes_b (s : Corner D E F H H0) (p : H →L[ℂ] H)
    (hp : p * s.all.q = s.all.q) : p ∘L s.b = s.b := by
  ext x
  change p (s.b x) = s.b x
  have hx : s.b x ∈ s.all.q.toLinearMap.range := s.range_base ▸ ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := hx
  rw [← hy]
  exact congrArg (fun T : H →L[ℂ] H => T y) hp

theorem Corner.A_fixes_b (s : Corner D E F H H0) : s.A.q ∘L s.b = s.b := by
  apply s.factor_fixes_b
  change s.A.q * (s.A.q * (s.B.q * s.C.q)) = _
  rw [← mul_assoc, s.A.q_sq]
  rfl

theorem Corner.B_fixes_b (s : Corner D E F H H0) : s.B.q ∘L s.b = s.b := by
  apply s.factor_fixes_b
  change s.B.q * (s.A.q * (s.B.q * s.C.q)) = _
  rw [s.AB.qq.symm.left_comm, ← mul_assoc s.B.q, s.B.q_sq]
  rfl

theorem Corner.C_fixes_b (s : Corner D E F H H0) : s.C.q ∘L s.b = s.b := by
  apply s.factor_fixes_b
  change s.C.q * (s.A.q * (s.B.q * s.C.q)) = _
  rw [s.AC.qq.symm.left_comm, s.BC.qq.symm.left_comm, s.C.q_sq]
  rfl

theorem columnsAtBase_gram (X : Columns D H) (b : H0 →L[ℂ] H)
    (hb : b.adjoint ∘L b = 1) (hq : X.q ∘L b = b) (a r : D) :
    (columnsAtBase X b a).adjoint ∘L columnsAtBase X b r =
      if a = r then 1 else 0 := by
  have he : (columnsAtBase X b a).adjoint ∘L columnsAtBase X b r =
      b.adjoint ∘L (star (X.v a) * X.v r) ∘L b := by
    simp only [columnsAtBase, adjoint_comp, star_eq_adjoint, mul_def, comp_assoc]
  rw [he, X.gram]
  split_ifs
  · simp only [comp_assoc, hq, hb]
  · simp

def Corner.EA (s : Corner D E F H H0) : C124.Core D H0 →L[ℂ] H :=
  synthesis (columnsAtBase s.A s.b)
def Corner.EB (s : Corner D E F H H0) : C124.Core E H0 →L[ℂ] H :=
  synthesis (columnsAtBase s.B s.b)
def Corner.EC (s : Corner D E F H H0) : C124.Core F H0 →L[ℂ] H :=
  synthesis (columnsAtBase s.C s.b)
def Corner.W (s : Corner D E F H H0) : (D × E × F) → H0 →L[ℂ] H :=
  columnsAtBase s.all s.b
def Corner.J (s : Corner D E F H H0) : C124.Core (D × E × F) H0 →L[ℂ] H :=
  synthesis s.W

theorem Corner.EA_gram (s : Corner D E F H H0) : s.EA.adjoint ∘L s.EA = 1 :=
  synthesis_adjoint_self _ (columnsAtBase_gram s.A s.b s.b_gram s.A_fixes_b)
theorem Corner.EB_gram (s : Corner D E F H H0) : s.EB.adjoint ∘L s.EB = 1 :=
  synthesis_adjoint_self _ (columnsAtBase_gram s.B s.b s.b_gram s.B_fixes_b)
theorem Corner.EC_gram (s : Corner D E F H H0) : s.EC.adjoint ∘L s.EC = 1 :=
  synthesis_adjoint_self _ (columnsAtBase_gram s.C s.b s.b_gram s.C_fixes_b)

theorem Corner.W_gram (s : Corner D E F H H0) (p r) :
    (s.W p).adjoint ∘L s.W r = if p = r then 1 else 0 := by
  apply columnsAtBase_gram _ _ s.b_gram
  apply s.factor_fixes_b
  exact s.all.q_sq

theorem Corner.J_gram (s : Corner D E F H H0) : s.J.adjoint ∘L s.J = 1 :=
  synthesis_adjoint_self _ s.W_gram

theorem Corner.J_support (s : Corner D E F H H0) :
    s.J ∘L s.J.adjoint = s.A.support * s.B.support * s.C.support := by
  rw [Corner.J, synthesis_self_adjoint]
  have he : (∑ a, s.W a ∘L (s.W a).adjoint) = s.all.support := by
    apply Finset.sum_congr rfl
    intro a _
    change (s.all.v a ∘L s.b) ∘L (s.all.v a ∘L s.b).adjoint = _
    rw [adjoint_comp]
    calc
      _ = s.all.v a ∘L (s.b ∘L s.b.adjoint) ∘L (s.all.v a).adjoint := by
        simp only [comp_assoc]
      _ = s.all.v a * s.all.q * star (s.all.v a) := by rw [s.b_projection]; rfl
      _ = s.all.v a * star (s.all.v a) := by rw [s.all.right_q]
  rw [he]
  change (s.A.tensor (s.B.tensor s.C s.BC) _).support = _
  rw [Columns.tensor_support, Columns.tensor_support, mul_assoc]

@[simp] theorem Corner.J_inj (s : Corner D E F H H0) (p) :
    s.J ∘L C124.coreInj p = s.W p := synthesis_inj _ _

theorem Local.support {X : Columns D H} {T : H →L[ℂ] H} (h : Local X T) :
    Commute T X.support := by
  apply Commute.sum_right
  intro a _
  exact (h.2 a).1.mul_right (h.2 a).2

theorem Local.tensor {X : Columns D H} {Y : Columns E H} (hXY : Cross X Y)
    {T : H →L[ℂ] H} (hX : Local X T) (hY : Local Y T) :
    Local (X.tensor Y hXY) T := by
  refine ⟨hX.1.mul_right hY.1, fun p => ⟨(hX.2 p.1).1.mul_right (hY.2 p.2).1, ?_⟩⟩
  change Commute T (star (X.v p.1 * Y.v p.2))
  rw [star_mul]
  exact (hY.2 p.2).2.mul_right (hX.2 p.1).2

/-- Spectator columns can be deleted around any operator commuting with them. -/
theorem spectator_reduction (Y : Columns E H) (M : H →L[ℂ] H)
    (hM : ∀ a, Commute M (star (Y.v a))) (p r : E) :
    star (Y.v p) * M * Y.v r = M * (if p = r then Y.q else 0) := by
  rw [(hM p).symm.eq, mul_assoc, Y.gram]

/-- The A-coefficients of the joint compression are literal local coefficients. -/
theorem Corner.blockA (s : Corner D E F H H0) (T : H →L[ℂ] H)
    (hB : Local s.B T) (hC : Local s.C T) (p r : D × E × F) :
    (s.W p).adjoint ∘L T ∘L s.W r =
      C124Density.liftA (E := E) (F := F) (localBlocks s.A s.b T) p r := by
  let Y := s.B.tensor s.C s.BC
  have hAY : Cross s.A Y := s.AB.tensor_right s.AC s.BC
  have hTY : Local Y T := hB.tensor s.BC hC
  have hm (a r : D) (j) : Commute (star (s.A.v a) * T * s.A.v r) (star (Y.v j)) :=
    ((hAY.ss a j).mul_left (hTY.2 j).2).mul_left (hAY.vs r j)
  have he : (s.W p).adjoint ∘L T ∘L s.W r =
      s.b.adjoint ∘L
        (star (Y.v p.2) * (star (s.A.v p.1) * T * s.A.v r.1) * Y.v r.2) ∘L s.b := by
    simp only [Corner.W, columnsAtBase, Corner.all, Columns.tensor,
      adjoint_comp, star_mul, star_eq_adjoint, mul_def, comp_assoc, Y]
  rw [he, spectator_reduction Y _ (hm p.1 r.1)]
  by_cases hpr : p.2 = r.2
  · simp only [hpr, ite_true, C124Density.liftA_apply]
    change s.b.adjoint ∘L (_ * Y.q) ∘L s.b = _
    have hy : Y.q ∘L s.b = s.b := by
      change (s.B.q * s.C.q) ∘L s.b = _
      change s.B.q ∘L s.C.q ∘L s.b = _
      simp only [comp_assoc, s.C_fixes_b, s.B_fixes_b]
    simp only [localBlocks, columnsAtBase, adjoint_comp, star_eq_adjoint,
      mul_def, comp_assoc, hy]
    rfl
  · simp [hpr]

end C124Represented
