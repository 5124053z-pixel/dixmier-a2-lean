import DC2.Sem
import DC2.Data
import Mathlib.Tactic.Module

/-!
# The six relations for the images `x₁ ↦ f`, `x₂ ↦ b`, `∂₁ ↦ D`, `∂₂ ↦ a`

`f = x₁(2 + x₁x₂)`, `a = aData/aDen`, `b = bData/bDen`, `D = σ + ĉ`, `ĉ = cData/cDen`
(paper: table line `d = 2`, `g = s + 3s²`, `(v, s₁, z₀) = (1, 0, 2)`, `λ₀ = 1`).

* `[f, a] = [f, b] = 0`: `f` commutes with `x₁, x₂` and with `V` (`δf = 0`), hence with
  `ℚ[x₁,x₂]⟨V⟩`;
* `[D, f] = 1`: `(2σ)(f) = 2` and `[ĉ, f] = 0`;
* `[a, b] = 1`, `[D, a] = 0`, `[D, b] = 0`: Kronecker checks evaluated by the kernel
  (`decide +kernel`; no `native_decide`).
-/

noncomputable section

namespace DC2

/-- `f = 2x₁ + x₁²x₂`. -/
def fP : DP := [[], [2], [0, 1]]

def fE : A2 := dpSem fP
def aE : A2 := (aDen : ℚ)⁻¹ • opSem aData
def bE : A2 := (bDen : ℚ)⁻¹ • opSem bData
def cE : A2 := (cDen : ℚ)⁻¹ • opSem cData
/-- `D = σ + ĉ`. -/
def DE : A2 := (2 : ℚ)⁻¹ • sig2 + cE

theorem fE_eq : fE = x1 * (2 + x1 * x2) := by
  simp only [fE, dpSem, fP, dpEv, rowEv, Int.cast_zero, Int.cast_one, Int.cast_ofNat, mul_zero,
    add_zero, zero_add, mul_one, mul_add]

def allZero (P : DP) : Bool := P.all fun r => r.all fun c => c == 0

theorem rowEv_allZero (r : Row) (h : r.all (fun c => c == 0) = true) : rowEv x2 r = 0 := by
  induction r with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [rowEv, h.1, ih h.2]

theorem dpSem_allZero (P : DP) (h : allZero P = true) : dpSem P = 0 := by
  unfold dpSem
  induction P with
  | nil => rfl
  | cons r rs ih =>
    simp only [allZero, List.all_cons, Bool.and_eq_true] at h ih
    simp [dpEv, rowEv_allZero r h.1, ih h.2]

/-! ## Structural relations -/

theorem V_fE : Commute V fE := by
  have h := delta_sem fP
  rw [dpSem_allZero (delta fP) (by decide)] at h
  exact sub_eq_zero.mp h

theorem fE_commute_opSem (A : List (ℕ × DP)) : Commute fE (opSem A) := by
  unfold opSem
  induction A with
  | nil => exact Commute.zero_right _
  | cons t A ih =>
    rw [List.map_cons, List.sum_cons]
    exact ((dpSem_comm fP t.2).mul_right (V_fE.symm.pow_right t.1)).add_right ih

theorem fE_commute_smul_opSem (c : ℚ) (A : List (ℕ × DP)) : Commute fE (c • opSem A) :=
  (fE_commute_opSem A).smul_right c

theorem sig2_fE : sig2 * fE - fE * sig2 = 2 := by
  rw [fE, sig_sem]
  have h := dpSem_dpAdd (sig fP) [[-2]]
  rw [dpSem_allZero (dpAdd (sig fP) [[-2]]) (by decide)] at h
  have h2 : dpSem [[-2]] = -2 := by simp [dpSem, dpEv, rowEv]
  rw [h2] at h
  rw [← sub_eq_zero, sub_eq_add_neg]
  exact h.symm

/-! ## The Kronecker checks -/

def scaleL (c : Int) (L : List Lin) : List Lin := L.map fun l => (l.1, c * l.2.1, l.2.2)

theorem linEv_scale (c : ℤ) (L : List Lin) :
    ((scaleL c L).map (linEv x1 x2 V)).sum = (c : A2) * (L.map (linEv x1 x2 V)).sum := by
  rw [scaleL, List.map_map, ← List.sum_map_mul_left]
  congr 1; apply List.map_congr_left; intro l _
  simp [linEv, mul_assoc]

theorem lin_one (c : ℤ) : (([(0, c, [[1]])] : List Lin).map (linEv x1 x2 V)).sum = (c : A2) := by
  simp [linEv, dpEv, rowEv]

theorem check_ab :
    check 12 (commTerms aData bData) [(0, -((aDen * bDen : ℕ) : ℤ), [[1]])] = true := by
  decide +kernel

theorem check_da :
    check 14 (scaleT cDen (sigTerms aData) ++ scaleT 2 (commTerms cData aData))
      (scaleL cDen (sigLin aData)) = true := by
  decide +kernel

theorem check_db :
    check 16 (scaleT cDen (sigTerms bData) ++ scaleT 2 (commTerms cData bData))
      (scaleL cDen (sigLin bData)) = true := by
  decide +kernel

theorem den_ne (n : ℕ) (h : n ≠ 0) : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h

theorem aDen_ne : aDen ≠ 0 := by decide +kernel
theorem bDen_ne : bDen ≠ 0 := by decide +kernel
theorem cDen_ne : cDen ≠ 0 := by decide +kernel

/-- `[A, B] = aDen · bDen` for `A = aData`, `B = bData`. -/
theorem AB_comm : opSem aData * opSem bData - opSem bData * opSem aData =
    ((aDen * bDen : ℕ) : A2) := by
  have h := (congrArg₂ (· + ·) (commTerms_sem aData bData)
    (lin_one (-((aDen * bDen : ℕ) : ℤ))).symm).trans
    (check_sound c_x1x2 V check_ab)
  rw [Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg, sub_eq_zero] at h
  exact h

/-- `cDen · [2σ, A] + 2 · [C, A] = 0` from a successful check. -/
theorem D_comm_of_check (A : List (ℕ × DP)) (maxM : ℕ)
    (h : check maxM (scaleT cDen (sigTerms A) ++ scaleT 2 (commTerms cData A))
      (scaleL cDen (sigLin A)) = true) :
    DE * ((cDen : ℚ)⁻¹ • opSem A) - ((cDen : ℚ)⁻¹ • opSem A) * DE = 0 ∧
      ((cDen : ℤ) : A2) * (sig2 * opSem A - opSem A * sig2) +
        ((2 : ℤ) : A2) * (opSem cData * opSem A - opSem A * opSem cData) = 0 := by
  have hs := check_sound c_x1x2 V h
  rw [List.map_append, List.sum_append, termEv_scale, termEv_scale, linEv_scale,
    ← commTerms_sem] at hs
  have key : ((cDen : ℤ) : A2) * (sig2 * opSem A - opSem A * sig2) +
      ((2 : ℤ) : A2) * (opSem cData * opSem A - opSem A * opSem cData) = 0 := by
    rw [sigTerms_sem, ← hs]; ring_nc
  refine ⟨?_, key⟩
  set X := sig2 * opSem A - opSem A * sig2
  set Y := opSem cData * opSem A - opSem A * opSem cData
  have hX : DE * ((cDen : ℚ)⁻¹ • opSem A) - ((cDen : ℚ)⁻¹ • opSem A) * DE =
      (cDen : ℚ)⁻¹ • ((2 : ℚ)⁻¹ • X + (cDen : ℚ)⁻¹ • Y) := by
    simp only [DE, cE, X, Y, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add]
    module
  have key' : (cDen : ℚ) • X + (2 : ℚ) • Y = 0 := by
    rw [← zsmul_eq_mul, ← zsmul_eq_mul] at key
    rw [← key, ← Int.cast_smul_eq_zsmul ℚ (cDen : ℤ), ← Int.cast_smul_eq_zsmul ℚ (2 : ℤ)]
    push_cast; rfl
  rw [hX]
  have hc := den_ne _ cDen_ne
  have : (2 : ℚ)⁻¹ • X + (cDen : ℚ)⁻¹ • Y = ((2 : ℚ) * cDen)⁻¹ • ((cDen : ℚ) • X + (2 : ℚ) • Y) := by
    rw [smul_add, smul_smul, smul_smul]
    congr 2 <;> field_simp
  rw [this, key', smul_zero, smul_zero]

/-! ## The six relations -/

theorem rel_xx : fE * bE - bE * fE = 0 := sub_eq_zero.mpr (fE_commute_smul_opSem _ _).eq
theorem rel_p2x1 : aE * fE - fE * aE = 0 := sub_eq_zero.mpr (fE_commute_smul_opSem _ _).eq.symm

theorem rel_p1x1 : DE * fE - fE * DE = 1 := by
  have hc : cE * fE - fE * cE = 0 := sub_eq_zero.mpr (fE_commute_smul_opSem _ _).eq.symm
  calc DE * fE - fE * DE = (2 : ℚ)⁻¹ • (sig2 * fE - fE * sig2) + (cE * fE - fE * cE) := by
        simp only [DE, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
    _ = 1 := by
      rw [sig2_fE, hc, add_zero, show (2 : A2) = (2 : ℚ) • (1 : A2) by
        rw [Algebra.smul_def, mul_one, map_ofNat], smul_smul]
      norm_num

theorem rel_p2x2 : aE * bE - bE * aE = 1 := by
  have h : aE * bE - bE * aE =
      ((aDen : ℚ)⁻¹ * (bDen : ℚ)⁻¹) • (opSem aData * opSem bData - opSem bData * opSem aData) := by
    simp only [aE, bE, smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub]; ring_nf
  rw [h, AB_comm, ← map_natCast (algebraMap ℚ A2), Algebra.smul_def, ← map_mul, Nat.cast_mul]
  rw [show (aDen : ℚ)⁻¹ * (bDen : ℚ)⁻¹ * ((aDen : ℚ) * (bDen : ℚ)) = 1 by
    field_simp [den_ne _ aDen_ne, den_ne _ bDen_ne]]
  rw [map_one]

theorem rel_pp : DE * aE - aE * DE = 0 := by
  have h := (D_comm_of_check aData 14 check_da).1
  have e : aE = ((aDen : ℚ)⁻¹ * cDen) • ((cDen : ℚ)⁻¹ • opSem aData) := by
    rw [aE, smul_smul, mul_assoc, mul_inv_cancel₀ (den_ne _ cDen_ne), mul_one]
  rw [e, mul_smul_comm, smul_mul_assoc, ← smul_sub _ (DE * _), h, smul_zero]

theorem rel_p1x2 : DE * bE - bE * DE = 0 := by
  have h := (D_comm_of_check bData 16 check_db).1
  have e : bE = ((bDen : ℚ)⁻¹ * cDen) • ((cDen : ℚ)⁻¹ • opSem bData) := by
    rw [bE, smul_smul, mul_assoc, mul_inv_cancel₀ (den_ne _ cDen_ne), mul_one]
  rw [e, mul_smul_comm, smul_mul_assoc, ← smul_sub _ (DE * _), h, smul_zero]

theorem rels : Rels fE bE DE aE :=
  ⟨rel_xx, rel_pp, rel_p1x1, rel_p2x2, rel_p1x2, rel_p2x1⟩

end DC2
