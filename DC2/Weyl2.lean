import AlgebraicAnalysis.Weyl.Universal
import AlgebraicAnalysis.Weyl.Domain
import AlgebraicAnalysis.Weyl.Simplicity

/-!
# The second Weyl algebra `A₂ = A₂(ℚ)`: generators, relations, algebra maps out of it

Convention of the library (`Matrix.J`): `[∂ᵢ, xⱼ] = δᵢⱼ`, all other generator pairs commute.
-/

noncomputable section

namespace DC2

open AlgebraicAnalysis AlgebraicAnalysis.Weyl

/-- `A₂(ℚ)`. -/
abbrev A2 := WeylAlg ℚ 2

def x1 : A2 := generator ℚ 2 (Sum.inl 0)
def x2 : A2 := generator ℚ 2 (Sum.inl 1)
def d1 : A2 := generator ℚ 2 (Sum.inr 0)
def d2 : A2 := generator ℚ 2 (Sum.inr 1)

theorem gen_comm (i j : PhaseVar 2) :
    generator ℚ 2 i * generator ℚ 2 j - generator ℚ 2 j * generator ℚ 2 i =
      algebraMap ℚ A2 (Matrix.J (Fin 2) ℚ i j) :=
  freeWeylGenerator_commutator (Matrix.J (Fin 2) ℚ) i j

theorem J_inl_inl (a b : Fin 2) : Matrix.J (Fin 2) ℚ (Sum.inl a) (Sum.inl b) = 0 := by
  simp [Matrix.J]
theorem J_inr_inr (a b : Fin 2) : Matrix.J (Fin 2) ℚ (Sum.inr a) (Sum.inr b) = 0 := by
  simp [Matrix.J]
theorem J_inr_inl (a b : Fin 2) :
    Matrix.J (Fin 2) ℚ (Sum.inr a) (Sum.inl b) = if a = b then 1 else 0 := by
  simp [Matrix.J, Matrix.one_apply]
theorem J_inl_inr (a b : Fin 2) :
    Matrix.J (Fin 2) ℚ (Sum.inl a) (Sum.inr b) = if a = b then -1 else 0 := by
  simp [Matrix.J, Matrix.one_apply]; split_ifs <;> simp

private theorem comm_of (u v : A2) (h : u * v - v * u = algebraMap ℚ A2 0) : u * v = v * u := by
  rw [map_zero, sub_eq_zero] at h; exact h

theorem x1_x2 : x1 * x2 = x2 * x1 :=
  comm_of _ _ (by rw [x1, x2, gen_comm, J_inl_inl])
theorem d1_d2 : d1 * d2 = d2 * d1 :=
  comm_of _ _ (by rw [d1, d2, gen_comm, J_inr_inr])
theorem d1_x2 : d1 * x2 = x2 * d1 :=
  comm_of _ _ (by rw [d1, x2, gen_comm, J_inr_inl]; simp)
theorem d2_x1 : d2 * x1 = x1 * d2 :=
  comm_of _ _ (by rw [d2, x1, gen_comm, J_inr_inl]; simp)
theorem d1_x1 : d1 * x1 = x1 * d1 + 1 := by
  have h := gen_comm (Sum.inr 0) (Sum.inl 0)
  rw [J_inr_inl] at h; simp only [ite_true, map_one] at h
  rw [d1, x1, ← h]; abel
theorem d2_x2 : d2 * x2 = x2 * d2 + 1 := by
  have h := gen_comm (Sum.inr 1) (Sum.inl 1)
  rw [J_inr_inl] at h; simp only [ite_true, map_one] at h
  rw [d2, x2, ← h]; abel

/-! ## Algebra maps out of `A₂` -/

variable {R : Type*} [Ring R] [Algebra ℚ R]

/-- The generator family `x₁ ↦ X₁, x₂ ↦ X₂, ∂₁ ↦ P₁, ∂₂ ↦ P₂`. -/
def gen4 (X1 X2 P1 P2 : R) : PhaseVar 2 → R :=
  Sum.elim (fun a => if a = 0 then X1 else X2) (fun a => if a = 0 then P1 else P2)

/-- The six relations of `A₂` for the images `(X₁, X₂, P₁, P₂)` of `(x₁, x₂, ∂₁, ∂₂)`. -/
structure Rels (X1 X2 P1 P2 : R) : Prop where
  xx : X1 * X2 - X2 * X1 = 0
  pp : P1 * P2 - P2 * P1 = 0
  p1x1 : P1 * X1 - X1 * P1 = 1
  p2x2 : P2 * X2 - X2 * P2 = 1
  p1x2 : P1 * X2 - X2 * P1 = 0
  p2x1 : P2 * X1 - X1 * P2 = 0

theorem gen4_comm {X1 X2 P1 P2 : R} (h : Rels X1 X2 P1 P2) (i j : PhaseVar 2) :
    ringCommutator (gen4 X1 X2 P1 P2 i) (gen4 X1 X2 P1 P2 j) =
      algebraMap ℚ R (Matrix.J (Fin 2) ℚ i j) := by
  have neg : ∀ u v : R, u * v - v * u = 1 → v * u - u * v = -1 := fun u v h => by
    rw [← h]; abel
  have neg0 : ∀ u v : R, u * v - v * u = 0 → v * u - u * v = 0 := fun u v h => by
    rw [← neg_sub, h, neg_zero]
  rcases i with a | a <;> rcases j with b | b <;>
    fin_cases a <;> fin_cases b <;>
    simp [gen4, ringCommutator, J_inl_inl, J_inr_inr, J_inr_inl, J_inl_inr, h.xx, h.pp, h.p1x1,
      h.p2x2, h.p1x2, h.p2x1, neg _ _ h.p1x1, neg _ _ h.p2x2, neg0 _ _ h.xx, neg0 _ _ h.pp,
      neg0 _ _ h.p1x2, neg0 _ _ h.p2x1]

/-- The algebra map `A₂ → R` given by four images satisfying the six relations. -/
def liftA2 (X1 X2 P1 P2 : R) (h : Rels X1 X2 P1 P2) : A2 →ₐ[ℚ] R :=
  Universal.freeWeylLift (Matrix.J (Fin 2) ℚ) (gen4 X1 X2 P1 P2) (gen4_comm h)

variable (X1 X2 P1 P2 : R) (h : Rels X1 X2 P1 P2)

@[simp] theorem liftA2_x1 : liftA2 X1 X2 P1 P2 h x1 = X1 :=
  Universal.freeWeylLift_generator _ _ _ _
@[simp] theorem liftA2_x2 : liftA2 X1 X2 P1 P2 h x2 = X2 :=
  Universal.freeWeylLift_generator _ _ _ _
@[simp] theorem liftA2_d1 : liftA2 X1 X2 P1 P2 h d1 = P1 :=
  Universal.freeWeylLift_generator _ _ _ _
@[simp] theorem liftA2_d2 : liftA2 X1 X2 P1 P2 h d2 = P2 :=
  Universal.freeWeylLift_generator _ _ _ _

/-- Algebra maps out of `A₂` agreeing on the four generators are equal. -/
theorem algHom_ext_A2 (f g : A2 →ₐ[ℚ] R) (h1 : f x1 = g x1) (h2 : f x2 = g x2)
    (h3 : f d1 = g d1) (h4 : f d2 = g d2) : f = g := by
  apply Universal.freeWeyl_algHom_ext
  rintro (a | a) <;> fin_cases a
  exacts [h1, h2, h3, h4]

end DC2
