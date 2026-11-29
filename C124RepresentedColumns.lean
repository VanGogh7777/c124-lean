module

public import C124OriginalCompression
public import C124ProductDensity
public import Mathlib.Tactic.NoncommRing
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

theorem Cross.vs {X : Columns D H} {Y : Columns E H} (h : Cross X Y) (a b) :
    Commute (X.v a) (star (Y.v b)) := (commute_star_comm.mp (h.sv a b))

theorem Cross.ss {X : Columns D H} {Y : Columns E H} (h : Cross X Y) (a b) :
    Commute (star (X.v a)) (star (Y.v b)) := (commute_star_star.mpr (h.vv a b))

theorem Cross.sq {X : Columns D H} {Y : Columns E H} (h : Cross X Y) (a) :
    Commute (star (X.v a)) Y.q := by
  simpa only [Y.q_star] using (commute_star_star.mpr (h.vq a))

theorem Cross.qs {X : Columns D H} {Y : Columns E H} (h : Cross X Y) (b) :
    Commute X.q (star (Y.v b)) := by
  simpa only [X.q_star] using (commute_star_star.mpr (h.qv b))

theorem Cross.symm {X : Columns D H} {Y : Columns E H} (h : Cross X Y) :
    Cross Y X := ⟨h.qq.symm, fun a => (h.vq a).symm, fun b => (h.qv b).symm,
      fun b a => (h.vv a b).symm, fun b a => (h.vs a b).symm⟩

def Columns.support (X : Columns D H) : H →L[ℂ] H := ∑ a, X.v a * star (X.v a)

theorem Columns.support_star (X : Columns D H) : star X.support = X.support := by
  simp only [Columns.support, star_sum, star_mul, star_star]

theorem Columns.support_v (X : Columns D H) (a : D) : X.support * X.v a = X.v a := by
  simp only [Columns.support, Finset.sum_mul, mul_assoc, X.gram]
  rw [Finset.sum_eq_single a]
  · simp [X.right_q]
  · intro b _ hba
    simp [hba]
  · simp

theorem Columns.support_sq (X : Columns D H) : X.support * X.support = X.support := by
  change X.support * (∑ a, X.v a * star (X.v a)) = _
  simp only [Finset.mul_sum, ← mul_assoc, X.support_v]
  rfl

theorem Cross.support {X : Columns D H} {Y : Columns E H} (h : Cross X Y) :
    Commute X.support Y.support := by
  unfold Columns.support
  apply Commute.sum_left
  intro a _
  apply Commute.sum_right
  intro b _
  exact ((h.vv a b).mul_right (h.vs a b)).mul_left
    ((h.sv a b).mul_right (h.ss a b))

/-- Products are actual products of represented columns, with proved matrix-unit laws. -/
def Columns.tensor (X : Columns D H) (Y : Columns E H) (h : Cross X Y) :
    Columns (D × E) H where
  q := X.q * Y.q
  q_star := by rw [star_mul, X.q_star, Y.q_star, h.qq.eq]
  q_sq := by
    calc
      X.q * Y.q * (X.q * Y.q) = X.q * X.q * (Y.q * Y.q) :=
        (h.qq.symm).mul_mul_mul_comm _ _
      _ = X.q * Y.q := by rw [X.q_sq, Y.q_sq]
  v p := X.v p.1 * Y.v p.2
  gram p r := by
    simp only [star_mul]
    calc
      star (Y.v p.2) * star (X.v p.1) * (X.v r.1 * Y.v r.2) =
          (star (X.v p.1) * X.v r.1) * (star (Y.v p.2) * Y.v r.2) := by
        rw [(h.ss p.1 p.2).symm.eq, mul_assoc,
          (h.vs r.1 p.2).symm.left_comm]
        simp only [mul_assoc]
      _ = if p = r then X.q * Y.q else 0 := by
        rw [X.gram, Y.gram]
        by_cases h1 : p.1 = r.1 <;> by_cases h2 : p.2 = r.2 <;>
          simp [h1, h2, Prod.ext_iff]
  right_q p := by
    calc
      X.v p.1 * Y.v p.2 * (X.q * Y.q) =
          (X.v p.1 * X.q) * (Y.v p.2 * Y.q) :=
        (h.qv p.2).symm.mul_mul_mul_comm _ _
      _ = X.v p.1 * Y.v p.2 := by rw [X.right_q, Y.right_q]

theorem Cross.tensor_right {X : Columns D H} {Y : Columns E H} {Z : Columns F H}
    (hXY : Cross X Y) (hXZ : Cross X Z) (hYZ : Cross Y Z) :
    Cross X (Y.tensor Z hYZ) where
  qq := hXY.qq.mul_right hXZ.qq
  qv p := (hXY.qv p.1).mul_right (hXZ.qv p.2)
  vq a := (hXY.vq a).mul_right (hXZ.vq a)
  vv a p := (hXY.vv a p.1).mul_right (hXZ.vv a p.2)
  sv a p := (hXY.sv a p.1).mul_right (hXZ.sv a p.2)

theorem Columns.tensor_support (X : Columns D H) (Y : Columns E H) (h : Cross X Y) :
    (X.tensor Y h).support = X.support * Y.support := by
  simp only [Columns.support, Columns.tensor, Fintype.sum_prod_type, star_mul,
    Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have hc := (h.sv a b).mul_right (h.ss a b)
  simpa only [mul_assoc] using congrArg (fun T => X.v a * T) hc.symm.eq

/-- Synthesis from the actual bounded columns; the domain is only the input-state support. -/
def synthesis (W : D → H0 →L[ℂ] H) : C124.Core D H0 →L[ℂ] H :=
  ∑ a, W a ∘L (C124.coreInj a).adjoint

@[simp] theorem synthesis_inj (W : D → H0 →L[ℂ] H) (a : D) :
    synthesis W ∘L C124.coreInj a = W a := by
  ext x
  simp [synthesis, C124.coreInj_apply, PiLp.single_apply, apply_ite, eq_comm]

theorem synthesis_adjoint_self (W : D → H0 →L[ℂ] H)
    (hW : ∀ a b, (W a).adjoint ∘L W b = if a = b then 1 else 0) :
    (synthesis W).adjoint ∘L synthesis W = 1 := by
  have hm : C124Compression.operatorMatrix ((synthesis W).adjoint ∘L synthesis W) =
      (1 : CStarMatrix D D (H0 →L[ℂ] H0)) := by
    apply CStarMatrix.ext
    intro a b
    change (C124.coreInj a).adjoint ∘L
      ((synthesis W).adjoint ∘L synthesis W) ∘L C124.coreInj b = _
    have he : (C124.coreInj a).adjoint ∘L
        ((synthesis W).adjoint ∘L synthesis W) ∘L C124.coreInj b =
        (synthesis W ∘L C124.coreInj a).adjoint ∘L
          (synthesis W ∘L C124.coreInj b) := by
      simp only [adjoint_comp, comp_assoc]
    rw [he, synthesis_inj, synthesis_inj, hW]
    simp [CStarMatrix.one_apply]
  rw [← C124Compression.blockOperator_operatorMatrix
    ((synthesis W).adjoint ∘L synthesis W), hm, C124Block.blockOperator_one]

theorem synthesis_self_adjoint (W : D → H0 →L[ℂ] H) :
    synthesis W ∘L (synthesis W).adjoint = ∑ a, W a ∘L (W a).adjoint := by
  calc
    _ = ∑ a, W a ∘L ((C124.coreInj a).adjoint ∘L (synthesis W).adjoint) := by
      ext x
      simp only [synthesis, sum_apply, comp_apply]
    _ = _ := by simp only [← adjoint_comp, synthesis_inj]

/-- The structural base corner supplies a range, never the desired projection identity. -/
theorem base_projection (b : H0 →ₗᵢ[ℂ] H) (q : H →L[ℂ] H)
    (hq : star q = q) (hqq : q * q = q)
    (hrange : LinearMap.range b.toContinuousLinearMap.toLinearMap = q.toLinearMap.range) :
    b.toContinuousLinearMap ∘L b.toContinuousLinearMap.adjoint = q := by
  let c := b.toContinuousLinearMap
  have hc : c.adjoint ∘L c = 1 :=
    (ContinuousLinearMap.isometry_iff_adjoint_comp_self c).mp b.isometry
  have hfix : q ∘L c = c := by
    ext x
    change q (c x) = c x
    have hx : c x ∈ q.toLinearMap.range := hrange ▸ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hx
    rw [← hy]
    exact congrArg (fun T : H →L[ℂ] H => T y) hqq
  have hp : (c ∘L c.adjoint) ∘L q = q := by
    ext y
    have hy : q y ∈ LinearMap.range c.toLinearMap := hrange.symm ▸ ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := hy
    simp only [comp_apply]
    rw [← hx]
    exact congrArg c (congrArg (fun T : H0 →L[ℂ] H0 => T x) hc)
  have hl : q ∘L (c ∘L c.adjoint) = c ∘L c.adjoint := by
    rw [← comp_assoc, hfix]
  have hs : (c ∘L c.adjoint) ∘L q = c ∘L c.adjoint := by
    have hqa : q.adjoint = q := hq
    simpa only [adjoint_comp, adjoint_adjoint, hqa] using
      congrArg (fun T : H →L[ℂ] H => T.adjoint) hl
  exact hs.symm.trans hp

end C124Represented
