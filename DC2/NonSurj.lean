import DC2.Weyl2
import AlgebraicAnalysis.Weyl.BernsteinSymbol
import AlgebraicAnalysis.Filtration.SymbolDomain

/-!
# Injectivity and non-surjectivity

* Every `ℚ`-algebra endomorphism of `A₂` is injective (`A₂` is simple).
* `x₁` is irreducible in `A₂`: if `u w = x₁` then `u` or `w` is a scalar (the Bernstein order is
  additive because the symbol ring is a domain, and the elements of order `0` are the scalars).
* Hence an injective endomorphism with `x₁ ↦ x₁ (2 + x₁x₂)` is not surjective: otherwise
  `φ u = x₁`, `φ w = 2 + x₁x₂` give `φ (u w) = φ x₁`, so `u w = x₁`, and `x₁` or `2 + x₁x₂`
  would be a scalar.
-/

noncomputable section

namespace DC2

open AlgebraicAnalysis AlgebraicAnalysis.Weyl

/-- Every `ℚ`-algebra endomorphism of `A₂` is injective. -/
theorem injective_of_algHom (φ : A2 →ₐ[ℚ] A2) : Function.Injective φ := by
  have := Simplicity.isSimpleRing_weylAlg ℚ 2
  exact RingHom.injective (φ : A2 →+* A2)

theorem x1_ne_zero : x1 ≠ 0 := by
  intro h
  have := d1_x1
  rw [h, mul_zero, zero_mul, zero_add] at this
  exact zero_ne_one this

/-- The Bernstein filtration of `A₂`. -/
abbrev BF : RingFiltration ℚ A2 := BernsteinSymbol.filtration ℚ 2

theorem x1_mem_F1 : x1 ∈ BF.F 1 := by
  change x1 ∈ Filtration.presentedWeightPiece ℚ Filtration.bernsteinWeight 1
  rw [Filtration.mem_presentedWeightPiece]
  intro m hm
  rw [x1, generator, PBW.presentedNormalFormLinearEquiv_generator] at hm
  classical
  by_cases h : m = Finsupp.single (Sum.inl 0) 1
  · subst h; simp [Filtration.monomialWeight, Filtration.bernsteinWeight]
  · simp only [MvPolynomial.coeff_X, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hm
    exact absurd hm.symm h

theorem mem_F0 {u : A2} (hu : u ∈ BF.F 0) : ∃ c : ℚ, u = algebraMap ℚ A2 c := by
  change u ∈ Filtration.presentedWeightPiece ℚ Filtration.bernsteinWeight 0 at hu
  rw [Filtration.mem_presentedWeightPiece] at hu
  set p := PBW.presentedNormalFormLinearEquiv ℚ 2 u with hp
  have hC : p = MvPolynomial.C (p.coeff 0) := by
    ext m
    rw [MvPolynomial.coeff_C]
    split_ifs with h
    · rw [h]
    · by_contra hne
      have hw := hu m hne
      apply h
      ext i
      rw [Finsupp.coe_zero, Pi.zero_apply]
      by_contra hi
      have : 1 ≤ Filtration.monomialWeight Filtration.bernsteinWeight m := by
        unfold Filtration.monomialWeight Finsupp.sum
        calc 1 ≤ m i * Filtration.bernsteinWeight i := by
              simp [Filtration.bernsteinWeight]; omega
          _ ≤ ∑ j ∈ m.support, m j * Filtration.bernsteinWeight j :=
              Finset.single_le_sum (f := fun j => m j * Filtration.bernsteinWeight j)
                (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr (Ne.symm hi))
      omega
  refine ⟨p.coeff 0, ?_⟩
  apply (PBW.presentedNormalFormLinearEquiv ℚ 2).injective
  rw [Algebra.algebraMap_eq_smul_one, LinearEquiv.map_smul,
    PBW.presentedNormalFormLinearEquiv_one, MvPolynomial.smul_eq_C_mul, mul_one]
  exact hC

/-- `x₁` is irreducible: in a factorization one factor is a scalar. -/
theorem factor_x1 {u w : A2} (h : u * w = x1) :
    (∃ c : ℚ, u = algebraMap ℚ A2 c) ∨ (∃ c : ℚ, w = algebraMap ℚ A2 c) := by
  have hu : u ≠ 0 := by rintro rfl; rw [zero_mul] at h; exact x1_ne_zero h.symm
  have hw : w ≠ 0 := by rintro rfl; rw [mul_zero] at h; exact x1_ne_zero h.symm
  by_cases h0 : BF.order hu = 0
  · exact Or.inl (mem_F0 (h0 ▸ BF.mem_order hu))
  by_cases h0' : BF.order hw = 0
  · exact Or.inr (mem_F0 (h0' ▸ BF.mem_order hw))
  exfalso
  have hne : (BernsteinSymbol.symbol ℚ 2).grAt (BF.order hu + BF.order hw) (u * w) ≠ 0 := by
    rw [(BernsteinSymbol.symbol ℚ 2).grAt_mul (BF.mem_order hu) (BF.mem_order hw)]
    exact mul_ne_zero ((BernsteinSymbol.symbol ℚ 2).grAt_order_ne_zero hu)
      ((BernsteinSymbol.symbol ℚ 2).grAt_order_ne_zero hw)
  apply hne
  rw [(BernsteinSymbol.symbol ℚ 2).grAt_eq_zero_iff (BF.mul_mem_add (BF.mem_order hu)
    (BF.mem_order hw))]
  obtain ⟨k, hk⟩ : ∃ k, BF.order hu + BF.order hw = k + 1 :=
    ⟨BF.order hu + BF.order hw - 1, by omega⟩
  rw [hk, RingFiltration.below_succ, h]
  exact BF.mono (by omega : 1 ≤ k) x1_mem_F1

theorem x1_ne_scalar (c : ℚ) : x1 ≠ algebraMap ℚ A2 c := by
  intro h
  have := d1_x1
  rw [h, Algebra.commutes] at this
  have h' := sub_eq_zero.mpr this.symm
  rw [add_sub_cancel_left] at h'
  exact one_ne_zero h'

theorem Z_ne_scalar (c : ℚ) : (2 : A2) + x1 * x2 ≠ algebraMap ℚ A2 c := by
  intro h
  have hs : x1 * x2 = algebraMap ℚ A2 (c - 2) := by
    rw [map_sub, ← h, map_ofNat]; abel
  have hd : d1 * (x1 * x2) = x1 * x2 * d1 + x2 := by
    rw [← mul_assoc, d1_x1, add_mul, one_mul, mul_assoc, d1_x2, mul_assoc]
  rw [hs, Algebra.commutes] at hd
  have hd' := sub_eq_zero.mpr hd.symm
  rw [add_sub_cancel_left] at hd'
  have := d2_x2
  rw [hd', mul_zero, zero_mul, zero_add] at this
  exact zero_ne_one this

/-- An injective endomorphism with `x₁ ↦ x₁ (2 + x₁ x₂)` is not surjective. -/
theorem not_surjective_of (φ : A2 →ₐ[ℚ] A2) (hφ : φ x1 = x1 * (2 + x1 * x2)) :
    ¬ Function.Surjective φ := by
  intro hs
  obtain ⟨u, hu⟩ := hs x1
  obtain ⟨w, hw⟩ := hs (2 + x1 * x2)
  have huw : u * w = x1 := injective_of_algHom φ (by rw [map_mul, hu, hw, hφ])
  rcases factor_x1 huw with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · exact x1_ne_scalar c (by rw [← hu, AlgHom.commutes])
  · exact Z_ne_scalar c (by rw [← hw, AlgHom.commutes])

end DC2
