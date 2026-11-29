module

public import C124DensitySlice

@[expose] public section

noncomputable section
open scoped BigOperators CStarAlgebra ComplexOrder

namespace C124Density

variable {D E F : Type*} [Fintype D] [DecidableEq D]
  [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Ordered tensor entries; no commutation assumption on residual entries. -/
def tensorOrdered (M : CStarMatrix D D A) (N : CStarMatrix E E A) :
    CStarMatrix (D × E) (D × E) A :=
  CStarMatrix.ofMatrix fun p q => M p.1 q.1 * N p.2 q.2

def tensorDensity (σ : CStarMatrix D D ℂ) (τ : CStarMatrix E E ℂ) :
    CStarMatrix (D × E) (D × E) ℂ := tensorOrdered σ τ

@[simp] theorem tensorOrdered_apply (M : CStarMatrix D D A) (N : CStarMatrix E E A)
    (p q : D × E) : tensorOrdered M N p q = M p.1 q.1 * N p.2 q.2 := rfl

@[simp] theorem tensorDensity_apply (σ : CStarMatrix D D ℂ) (τ : CStarMatrix E E ℂ)
    (p q : D × E) : tensorDensity σ τ p q = σ p.1 q.1 * τ p.2 q.2 := rfl

theorem tensorDensity_gram (B : CStarMatrix D D ℂ) (C : CStarMatrix E E ℂ) :
    tensorDensity (B * star B) (C * star C) =
      tensorDensity B C * star (tensorDensity B C) := by
  apply CStarMatrix.ext
  intro p q
  simp only [tensorDensity_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply,
    star_mul, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro e he
  ring

theorem tensorDensity_nonneg (σ : CStarMatrix D D ℂ) (τ : CStarMatrix E E ℂ)
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) : 0 ≤ tensorDensity σ τ := by
  rw [← densityFactor_gram σ hσ, ← densityFactor_gram τ hτ, tensorDensity_gram]
  exact mul_star_self_nonneg _

theorem tensorDensity_trace (σ : CStarMatrix D D ℂ) (τ : CStarMatrix E E ℂ) :
    (∑ p, tensorDensity σ τ p p) = (∑ a, σ a a) * (∑ b, τ b b) := by
  simp only [Fintype.sum_prod_type, tensorDensity_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_comm

/-- Literal finite trace pairing factors without reordering residual factors. -/
theorem tensor_density_pairing (σ : CStarMatrix D D ℂ) (τ : CStarMatrix E E ℂ)
    (M : CStarMatrix D D A) (N : CStarMatrix E E A) :
    densityLinear (tensorDensity σ τ) (tensorOrdered M N) =
      densityLinear σ M * densityLinear τ N := by
  simp only [densityLinear, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type,
    tensorDensity_apply, tensorOrdered_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_comm]

def liftA (M : CStarMatrix D D A) : CStarMatrix (D × E × F) (D × E × F) A :=
  CStarMatrix.ofMatrix fun p q => if p.2 = q.2 then M p.1 q.1 else 0

def liftB (M : CStarMatrix E E A) : CStarMatrix (D × E × F) (D × E × F) A :=
  CStarMatrix.ofMatrix fun p q => if p.1 = q.1 ∧ p.2.2 = q.2.2 then M p.2.1 q.2.1 else 0

def liftC (M : CStarMatrix F F A) : CStarMatrix (D × E × F) (D × E × F) A :=
  CStarMatrix.ofMatrix fun p q => if p.1 = q.1 ∧ p.2.1 = q.2.1 then M p.2.2 q.2.2 else 0

@[simp] theorem liftA_apply (M : CStarMatrix D D A) (p q : D × E × F) :
    liftA M p q = if p.2 = q.2 then M p.1 q.1 else 0 := rfl

@[simp] theorem liftB_apply (M : CStarMatrix E E A) (p q : D × E × F) :
    liftB M p q = if p.1 = q.1 ∧ p.2.2 = q.2.2 then M p.2.1 q.2.1 else 0 := rfl

@[simp] theorem liftC_apply (M : CStarMatrix F F A) (p q : D × E × F) :
    liftC M p q = if p.1 = q.1 ∧ p.2.1 = q.2.1 then M p.2.2 q.2.2 else 0 := rfl

theorem liftAB_entries (M : CStarMatrix D D A) (N : CStarMatrix E E A)
    (p q : D × E × F) :
    (liftA (E := E) (F := F) M * liftB (D := D) (F := F) N) p q =
      if p.2.2 = q.2.2 then M p.1 q.1 * N p.2.1 q.2.1 else 0 := by
  rw [CStarMatrix.mul_apply, Finset.sum_eq_single (q.1, p.2)]
  · by_cases h : p.2.2 = q.2.2 <;> simp [h]
  · intro k hk hne
    by_cases hA : p.2 = k.2
    · by_cases hB : k.1 = q.1 ∧ k.2.2 = q.2.2
      · exact False.elim (hne (Prod.ext hB.1 hA.symm))
      · simp [hB]
    · simp [hA]
  · simp

theorem liftABC_entries (M : CStarMatrix D D A) (N : CStarMatrix E E A)
    (P : CStarMatrix F F A) (p q : D × E × F) :
    (liftA (E := E) (F := F) M * liftB (D := D) (F := F) N * liftC (D := D) (E := E) P) p q =
      M p.1 q.1 * N p.2.1 q.2.1 * P p.2.2 q.2.2 := by
  rw [CStarMatrix.mul_apply]
  simp_rw [liftAB_entries]
  rw [Finset.sum_eq_single (q.1, q.2.1, p.2.2)]
  · simp
  · intro k hk hne
    by_cases h1 : p.2.2 = k.2.2
    · by_cases h2 : k.1 = q.1 ∧ k.2.1 = q.2.1
      · exact False.elim (hne (Prod.ext h2.1 (Prod.ext h2.2 h1.symm)))
      · simp [h2]
    · simp [h1]
  · simp

def productDensity (σ : CStarMatrix D D ℂ) (τ : CStarMatrix E E ℂ)
    (υ : CStarMatrix F F ℂ) : CStarMatrix (D × E × F) (D × E × F) ℂ :=
  tensorDensity σ (tensorDensity τ υ)

theorem productDensity_nonneg (σ : CStarMatrix D D ℂ) (τ : CStarMatrix E E ℂ)
    (υ : CStarMatrix F F ℂ) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hυ : 0 ≤ υ) :
    0 ≤ productDensity σ τ υ :=
  tensorDensity_nonneg σ (tensorDensity τ υ) hσ (tensorDensity_nonneg τ υ hτ hυ)

theorem productDensity_trace_one (σ : CStarMatrix D D ℂ) (τ : CStarMatrix E E ℂ)
    (υ : CStarMatrix F F ℂ) (hσ : (∑ a, σ a a) = 1)
    (hτ : (∑ b, τ b b) = 1) (hυ : (∑ c, υ c c) = 1) :
    (∑ p, productDensity σ τ υ p p) = 1 := by
  rw [productDensity, tensorDensity_trace, tensorDensity_trace, hσ, hτ, hυ]
  simp

/-- Original A,B,C order, actual core lifts, actual product density, derived equality. -/
theorem product_output_identity (σ : CStarMatrix D D ℂ) (τ : CStarMatrix E E ℂ)
    (υ : CStarMatrix F F ℂ) (M : CStarMatrix D D A) (N : CStarMatrix E E A)
    (P : CStarMatrix F F A) :
    densityLinear (productDensity σ τ υ) (liftA (E := E) (F := F) M * liftB (D := D) (F := F) N * liftC (D := D) (E := E) P) =
      densityLinear σ M * densityLinear τ N * densityLinear υ P := by
  have h : liftA (E := E) (F := F) M * liftB (D := D) (F := F) N * liftC (D := D) (E := E) P = tensorOrdered M (tensorOrdered N P) := by
    apply CStarMatrix.ext
    intro p q
    rw [liftABC_entries]
    change _ = M p.1 q.1 * (N p.2.1 q.2.1 * P p.2.2 q.2.2)
    exact mul_assoc _ _ _
  rw [h, productDensity, tensor_density_pairing, tensor_density_pairing, mul_assoc]

theorem product_output_functional (ζ : A →ₗ[ℂ] ℂ)
    (σ : CStarMatrix D D ℂ) (τ : CStarMatrix E E ℂ) (υ : CStarMatrix F F ℂ)
    (M : CStarMatrix D D A) (N : CStarMatrix E E A) (P : CStarMatrix F F A) :
    ζ (densityLinear (productDensity σ τ υ) (liftA (E := E) (F := F) M * liftB (D := D) (F := F) N * liftC (D := D) (E := E) P)) =
      ζ (densityLinear σ M * densityLinear τ N * densityLinear υ P) := by
  rw [product_output_identity]

end C124Density
