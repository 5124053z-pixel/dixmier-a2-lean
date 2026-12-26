import DC2.Relations
import DC2.NonSurj

/-!
# The Dixmier conjecture fails for `A₂(ℚ)`

The endomorphism of the paper (doi:10.5281/zenodo.25389946, §"Endomorphisms of the second
Weyl algebra", table line `d = 2`, `g = s + 3s²`, `(v, s₁, z₀) = (1, 0, 2)`, `λ₀ = 1`):

    x₁ ↦ f = x₁(2 + x₁x₂),   x₂ ↦ b,   ∂₁ ↦ D = σ + ĉ,   ∂₂ ↦ a,

with `a, b, ĉ ∈ ℚ[x₁,x₂]⟨V⟩` given explicitly in `DC2/Data.lean`
(orders `0, 6, 10, 4` as differential operators).
-/

noncomputable section

namespace DC2

open AlgebraicAnalysis AlgebraicAnalysis.Weyl

/-- The endomorphism `φ` of `A₂(ℚ)`. -/
def phi : A2 →ₐ[ℚ] A2 := liftA2 fE bE DE aE rels

theorem phi_x1 : phi x1 = x1 * (2 + x1 * x2) := by rw [phi, liftA2_x1, fE_eq]
theorem phi_x2 : phi x2 = bE := liftA2_x2 _ _ _ _ _
theorem phi_d1 : phi d1 = DE := liftA2_d1 _ _ _ _ _
theorem phi_d2 : phi d2 = aE := liftA2_d2 _ _ _ _ _

/-- **The Dixmier conjecture fails for the second Weyl algebra over `ℚ`.** -/
theorem dixmier_two_false :
    ∃ φ : WeylAlg ℚ 2 →ₐ[ℚ] WeylAlg ℚ 2, Function.Injective φ ∧ ¬ Function.Surjective φ :=
  ⟨phi, injective_of_algHom phi, not_surjective_of phi phi_x1⟩

end DC2
