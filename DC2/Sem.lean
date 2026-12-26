import DC2.Kron
import DC2.Weyl2
import Mathlib.Tactic.NoncommRing

/-!
# Semantics of dense polynomials and of `ℚ[x₁,x₂]⟨V⟩` inside `A₂`

* `dpSem P = P(x₁, x₂) ∈ A₂`;
* `[∂ᵢ, P] = ∂P/∂xᵢ`, `[V, P] = δP`, `[2σ, P] = (2σ)(P)`, `[2σ, V] = -3x₂ V`;
* the Leibniz rule `Vⁱ q = Σ C(i,k) δᵏ(q) V^{i-k}`;
* soundness of the product-term lists `prodTerms`, `sigTerms`.
-/

noncomputable section

namespace DC2

open AlgebraicAnalysis AlgebraicAnalysis.Weyl

/-- Noncommutative ring normalization with integer scalars written as `•`. -/
macro "ring_nc" : tactic => `(tactic| (simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc,
  mul_neg, neg_mul, ← zsmul_eq_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_add,
  smul_sub, smul_neg, smul_smul] <;> abel))

/-- `P(x₁, x₂)`. -/
def dpSem (P : DP) : A2 := dpEv x1 x2 P

/-- The vector field `V = x₁²∂₁ - (2 + 2x₁x₂)∂₂`. -/
def V : A2 := x1 * x1 * d1 - (2 : ℤ) • d2 - (2 : ℤ) • (x1 * x2 * d2)

/-- `2σ = (1 - x₁x₂)∂₁ + 2x₂²∂₂`. -/
def sig2 : A2 := d1 - x1 * x2 * d1 + (2 : ℤ) • (x2 * x2 * d2)

/-- `Σ pᵢ Vⁱ`. -/
def opSem (A : List (ℕ × DP)) : A2 := (A.map fun t => dpSem t.2 * V ^ t.1).sum

/-! ## Commutation -/

theorem rowEv_commute {a : A2} (h : Commute a x2) (r : Row) : Commute a (rowEv x2 r) := by
  induction r with
  | nil => exact Commute.zero_right a
  | cons c cs ih => exact (Int.cast_commute c a).symm.add_right (h.mul_right ih)

theorem dpSem_commute {a : A2} (h1 : Commute a x1) (h2 : Commute a x2) (P : DP) :
    Commute a (dpSem P) := by
  induction P with
  | nil => exact Commute.zero_right a
  | cons r rs ih => exact (rowEv_commute h2 r).add_right (h1.mul_right ih)

theorem c_x1x2 : Commute x1 x2 := x1_x2
theorem x1_comm (P : DP) : Commute x1 (dpSem P) := dpSem_commute (Commute.refl _) c_x1x2 P
theorem x2_comm (P : DP) : Commute x2 (dpSem P) := dpSem_commute c_x1x2.symm (Commute.refl _) P
theorem dpSem_comm (P Q : DP) : Commute (dpSem P) (dpSem Q) :=
  dpSem_commute (x1_comm P).symm (x2_comm P).symm Q

/-! ## Linear operations -/

theorem rowEv_rowAdd (r s : Row) : rowEv x2 (rowAdd r s) = rowEv x2 r + rowEv x2 s := by
  induction r generalizing s with
  | nil => cases s <;> simp [rowAdd, rowEv]
  | cons a r ih =>
    cases s with
    | nil => simp [rowAdd, rowEv]
    | cons b s => simp only [rowAdd, rowEv, ih, Int.cast_add]; ring_nc

theorem dpSem_dpAdd (P Q : DP) : dpSem (dpAdd P Q) = dpSem P + dpSem Q := by
  unfold dpSem
  induction P generalizing Q with
  | nil => cases Q <;> simp [dpAdd, dpEv]
  | cons a r ih =>
    cases Q with
    | nil => simp [dpAdd, dpEv]
    | cons b s => simp only [dpAdd, dpEv, ih, rowEv_rowAdd]; ring_nc

theorem rowEv_rowSmul (c : ℤ) (r : Row) : rowEv x2 (rowSmul c r) = (c : A2) * rowEv x2 r := by
  induction r with
  | nil => simp [rowSmul, rowEv]
  | cons a r ih =>
    simp only [rowSmul, List.map_cons, rowEv] at ih ⊢
    rw [ih, Int.cast_mul, mul_add, ← mul_assoc, ← mul_assoc, (Int.cast_commute c x2).eq]

theorem dpSem_dpSmul (c : ℤ) (P : DP) : dpSem (dpSmul c P) = (c : A2) * dpSem P := by
  unfold dpSem
  induction P with
  | nil => simp [dpSmul, dpEv]
  | cons a r ih =>
    simp only [dpSmul, List.map_cons, dpEv] at ih ⊢
    rw [ih, rowEv_rowSmul, mul_add, ← mul_assoc, ← mul_assoc, (Int.cast_commute c x1).eq]

theorem dpSem_mulX1 (P : DP) : dpSem (mulX1 P) = x1 * dpSem P := by
  simp [dpSem, mulX1, dpEv, rowEv]

theorem dpSem_mulX2 (P : DP) : dpSem (mulX2 P) = x2 * dpSem P := by
  unfold dpSem
  induction P with
  | nil => simp [mulX2, dpEv]
  | cons a r ih =>
    simp only [mulX2, List.map_cons, dpEv, rowEv, Int.cast_zero, zero_add] at ih ⊢
    rw [ih, mul_add, ← mul_assoc, ← mul_assoc, c_x1x2.eq]

/-! ## Partial derivatives -/

theorem d1_rowEv (r : Row) : d1 * rowEv x2 r = rowEv x2 r * d1 :=
  (rowEv_commute (show Commute d1 x2 from d1_x2) r).eq

theorem d1Aux_sem (k : ℤ) (P : DP) :
    dpSem (d1Aux k P) = (k : A2) * dpSem P + x1 * (d1 * dpSem P - dpSem P * d1) := by
  induction P generalizing k with
  | nil => simp [d1Aux, dpSem, dpEv]
  | cons r rs ih =>
    have e : dpSem (r :: rs) = rowEv x2 r + x1 * dpSem rs := rfl
    have e2 : dpSem (rowSmul k r :: d1Aux (k + 1) rs) =
        rowEv x2 (rowSmul k r) + x1 * dpSem (d1Aux (k + 1) rs) := rfl
    rw [d1Aux, e2, ih, e, rowEv_rowSmul]
    have hk : (k : A2) * x1 = x1 * k := (Int.cast_commute k x1).eq
    have h1 := d1_rowEv r
    have h2 := d1_x1
    push_cast
    calc (k : A2) * rowEv x2 r + x1 * ((k + 1) * dpSem rs + x1 * (d1 * dpSem rs - dpSem rs * d1))
        = (k : A2) * rowEv x2 r + (k : A2) * x1 * dpSem rs + x1 * dpSem rs
          + x1 * (x1 * (d1 * dpSem rs - dpSem rs * d1)) := by rw [hk]; ring_nc
      _ = _ := by
        rw [mul_add d1, add_mul _ _ d1, ← mul_assoc d1 x1, h1, h2]; ring_nc

theorem dd1_sem (P : DP) : d1 * dpSem P - dpSem P * d1 = dpSem (dd1 P) := by
  cases P with
  | nil => simp [dd1, dpSem, dpEv]
  | cons r rs =>
    have e : dpSem (r :: rs) = rowEv x2 r + x1 * dpSem rs := rfl
    rw [dd1, d1Aux_sem, e, mul_add d1, add_mul _ _ d1, ← mul_assoc d1 x1, d1_rowEv, d1_x1]
    push_cast; ring_nc

theorem rowD2Aux_sem (k : ℤ) (r : Row) :
    rowEv x2 (rowD2Aux k r) = (k : A2) * rowEv x2 r + x2 * (d2 * rowEv x2 r - rowEv x2 r * d2) := by
  induction r generalizing k with
  | nil => simp [rowD2Aux, rowEv]
  | cons c cs ih =>
    simp only [rowD2Aux, rowEv, ih, Int.cast_mul, Int.cast_add, Int.cast_one]
    have hk : (k : A2) * x2 = x2 * k := (Int.cast_commute k x2).eq
    have hc : d2 * (c : A2) = c * d2 := (Int.cast_commute c d2).eq.symm
    calc (k : A2) * c + x2 * ((k + 1) * rowEv x2 cs + x2 * (d2 * rowEv x2 cs - rowEv x2 cs * d2))
        = (k : A2) * c + (k : A2) * x2 * rowEv x2 cs + x2 * rowEv x2 cs
          + x2 * (x2 * (d2 * rowEv x2 cs - rowEv x2 cs * d2)) := by rw [hk]; ring_nc
      _ = _ := by
        rw [mul_add d2, add_mul _ _ d2, ← mul_assoc d2 x2, hc, d2_x2]; ring_nc

theorem rowD2_sem (r : Row) : d2 * rowEv x2 r - rowEv x2 r * d2 = rowEv x2 (rowD2 r) := by
  cases r with
  | nil => simp [rowD2, rowEv]
  | cons c cs =>
    have hc : d2 * (c : A2) = c * d2 := (Int.cast_commute c d2).eq.symm
    simp only [rowD2, rowD2Aux_sem, rowEv, Int.cast_one]
    rw [mul_add d2, add_mul _ _ d2, ← mul_assoc d2 x2, hc, d2_x2]; ring_nc

theorem dd2_sem (P : DP) : d2 * dpSem P - dpSem P * d2 = dpSem (dd2 P) := by
  unfold dpSem
  induction P with
  | nil => simp [dd2, dpEv]
  | cons r rs ih =>
    simp only [dd2, List.map_cons, dpEv] at ih ⊢
    rw [← ih, ← rowD2_sem, mul_add d2, add_mul _ _ d2, ← mul_assoc d2 x1, d2_x1]; ring_nc

/-! ## `δ` and `2σ` -/

theorem delta_sem (P : DP) : V * dpSem P - dpSem P * V = dpSem (delta P) := by
  have h1 := (x1_comm P).eq
  have h2 := (x2_comm P).eq
  rw [delta, dpSem_dpAdd, dpSem_mulX1, dpSem_mulX1, dpSem_dpSmul, dpSem_dpAdd, dpSem_mulX1,
    dpSem_mulX2, ← dd1_sem, ← dd2_sem, V]
  have : dpSem P * (x1 * x1 * d1) = x1 * x1 * (dpSem P * d1) := by
    rw [← mul_assoc, ((x1_comm P).mul_left (x1_comm P)).eq.symm, mul_assoc]
  have h' : dpSem P * (x1 * x2 * d2) = x1 * x2 * (dpSem P * d2) := by
    rw [← mul_assoc, ((x1_comm P).mul_left (x2_comm P)).eq.symm, mul_assoc]
  rw [mul_sub, mul_sub, this, mul_smul_comm, mul_smul_comm, h']
  ring_nc

theorem sig_sem (P : DP) : sig2 * dpSem P - dpSem P * sig2 = dpSem (sig P) := by
  rw [sig, dpSem_dpAdd, dpSem_dpAdd, dpSem_dpSmul, dpSem_mulX1, dpSem_mulX2, dpSem_dpSmul,
    dpSem_mulX2, dpSem_mulX2, ← dd1_sem, ← dd2_sem, sig2]
  have h' : dpSem P * (x1 * x2 * d1) = x1 * x2 * (dpSem P * d1) := by
    rw [← mul_assoc, ((x1_comm P).mul_left (x2_comm P)).eq.symm, mul_assoc]
  have h'' : dpSem P * (x2 * x2 * d2) = x2 * x2 * (dpSem P * d2) := by
    rw [← mul_assoc, ((x2_comm P).mul_left (x2_comm P)).eq.symm, mul_assoc]
  rw [mul_add, mul_sub, mul_smul_comm, h', h'']
  ring_nc

/-! ## `[2σ, V] = e V` by normal ordering -/

theorem d1x1' (t : A2) : d1 * (x1 * t) = x1 * (d1 * t) + t := by
  rw [← mul_assoc, d1_x1, add_mul, one_mul, mul_assoc]
theorem d1x2' (t : A2) : d1 * (x2 * t) = x2 * (d1 * t) := by
  rw [← mul_assoc, d1_x2, mul_assoc]
theorem d2x1' (t : A2) : d2 * (x1 * t) = x1 * (d2 * t) := by
  rw [← mul_assoc, d2_x1, mul_assoc]
theorem d2x2' (t : A2) : d2 * (x2 * t) = x2 * (d2 * t) + t := by
  rw [← mul_assoc, d2_x2, add_mul, one_mul, mul_assoc]
theorem x2x1' (t : A2) : x2 * (x1 * t) = x1 * (x2 * t) := by
  rw [← mul_assoc, ← x1_x2, mul_assoc]
theorem d2d1' (t : A2) : d2 * (d1 * t) = d1 * (d2 * t) := by
  rw [← mul_assoc, ← d1_d2, mul_assoc]

theorem eP_sem : dpSem eP = (-3 : ℤ) • x2 := by
  simp only [dpSem, eP, dpEv, rowEv, Int.cast_zero, mul_zero, add_zero, zero_add]
  rw [zsmul_eq_mul, (Int.cast_commute (-3) x2).eq]

theorem sig2_V : sig2 * V - V * sig2 = dpSem eP * V := by
  rw [eP_sem, sig2, V]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm,
    d1x1', d1x2', d2x1', d2x2', x2x1', d2d1', d1_x1, d1_x2, d2_x1, d2_x2, ← x1_x2, ← d1_d2,
    mul_one, one_mul, smul_add, smul_sub, smul_smul]
  abel

/-! ## The Leibniz rule -/

theorem sum_range_list {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem leibniz (W : A2) (q : ℕ → A2) (hq : ∀ k, W * q k = q k * W + q (k + 1)) :
    ∀ i, W ^ i * q 0 = ∑ k ∈ Finset.range (i + 1), (i.choose k : A2) * (q k * W ^ (i - k))
  | 0 => by simp
  | i + 1 => by
    rw [pow_succ', mul_assoc, leibniz W q hq i, Finset.mul_sum]
    have h1 : ∀ k ∈ Finset.range (i + 1), W * ((i.choose k : A2) * (q k * W ^ (i - k))) =
        (i.choose k : A2) * (q k * W ^ (i + 1 - k)) + (i.choose k : A2) * (q (k + 1) * W ^ (i - k)) := by
      intro k hk
      have hk' : i + 1 - k = i - k + 1 := by have := Finset.mem_range.mp hk; omega
      rw [hk', pow_succ', ← mul_assoc W, (Nat.cast_commute _ W).eq.symm, mul_assoc, ← mul_assoc W,
        hq, add_mul, mul_add, mul_assoc]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib,
      Finset.sum_range_succ' (fun k => ((i + 1).choose k : A2) * (q k * W ^ (i + 1 - k))),
      Finset.sum_range_succ' (fun k => (i.choose k : A2) * (q k * W ^ (i + 1 - k)))]
    simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, Finset.sum_add_distrib,
      Nat.add_sub_add_right, Nat.choose_zero_right, Nat.sub_zero]
    rw [Finset.sum_range_succ (fun k => (i.choose (k + 1) : A2) * (q (k + 1) * W ^ (i - k))),
      Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
    abel

/-! ## Iterates of `δ` -/

theorem iter_getD (P : DP) (n k : ℕ) (hk : k ≤ n) : (iter P n).getD k [] = delta^[k] P := by
  induction n generalizing P k with
  | zero => rw [Nat.le_zero.mp hk]; rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [iter, List.getD_cons_succ]
      rw [ih (delta P) k (by omega), Function.iterate_succ_apply]

theorem delta_iter (P : DP) (k : ℕ) :
    V * dpSem (delta^[k] P) = dpSem (delta^[k] P) * V + dpSem (delta^[k + 1] P) := by
  rw [Function.iterate_succ_apply', ← delta_sem]; abel

theorem leibniz_dp (P : DP) (i : ℕ) :
    V ^ i * dpSem P = ∑ k ∈ Finset.range (i + 1), (i.choose k : A2) * (dpSem (delta^[k] P) * V ^ (i - k)) :=
  leibniz V (fun k => dpSem (delta^[k] P)) (delta_iter P) i

theorem le_maxDeg (A : List (ℕ × DP)) : ∀ t ∈ A, t.1 ≤ maxDeg A := by
  induction A with
  | nil => simp
  | cons a A ih =>
    intro t ht
    simp only [maxDeg, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp ht with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih t h) (le_max_right _ _)

/-! ## Soundness of the term lists -/

theorem sum_flatMap' {α β M : Type*} [AddCommMonoid M] (l : List α) (f : α → List β) (g : β → M) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  rw [List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map, List.map_map]; rfl

theorem termEv_scale (c : ℤ) (T : List Term) :
    ((scaleT c T).map (termEv x1 x2 V)).sum = (c : A2) * (T.map (termEv x1 x2 V)).sum := by
  rw [scaleT, List.map_map, ← List.sum_map_mul_left]
  congr 1; apply List.map_congr_left; intro t _
  simp [termEv, mul_assoc]

theorem prodTerms_sem (A B : List (ℕ × DP)) :
    opSem A * opSem B = ((prodTerms A B).map (termEv x1 x2 V)).sum := by
  rw [prodTerms, sum_flatMap', opSem, ← List.sum_map_mul_right]
  congr 1; apply List.map_congr_left; intro t ht
  rw [sum_flatMap', iterOp, List.map_map, opSem, ← List.sum_map_mul_left]
  congr 1; apply List.map_congr_left; intro s _
  simp only [Function.comp, kTerms, List.map_map]
  rw [sum_range_list]
  have hi := le_maxDeg A t ht
  calc dpSem t.2 * V ^ t.1 * (dpSem s.2 * V ^ s.1) = dpSem t.2 * (V ^ t.1 * dpSem s.2) * V ^ s.1 := by
        simp only [mul_assoc]
    _ = _ := by
      rw [leibniz_dp, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro k hk
      have hk' := Finset.mem_range.mp hk
      simp only [Function.comp, termEv, iter_getD _ _ _ (by omega : k ≤ maxDeg A)]
      rw [show dpEv x1 x2 = dpSem from rfl, Int.cast_natCast, pow_add]
      rw [← mul_assoc (dpSem t.2), (Nat.cast_commute _ (dpSem t.2)).eq.symm]
      simp only [mul_assoc]

theorem commTerms_sem (A B : List (ℕ × DP)) :
    opSem A * opSem B - opSem B * opSem A = ((commTerms A B).map (termEv x1 x2 V)).sum := by
  rw [commTerms, List.map_append, List.sum_append, termEv_scale, ← prodTerms_sem, ← prodTerms_sem,
    ← zsmul_eq_mul, neg_one_zsmul, sub_eq_add_neg]

theorem comm_sum {α : Type*} (a : A2) (l : List α) (f : α → A2) :
    a * (l.map f).sum - (l.map f).sum * a = (l.map fun x => a * f x - f x * a).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring_nc

theorem sig2_pow (m : ℕ) : sig2 * V ^ m - V ^ m * sig2 =
    ∑ k ∈ Finset.range m, (m.choose (k + 1) : A2) * (dpSem (delta^[k] eP) * V ^ (m - k)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e1 : sig2 * V ^ (m + 1) - V ^ (m + 1) * sig2 =
        (sig2 * V ^ m - V ^ m * sig2) * V + V ^ m * (sig2 * V - V * sig2) := by
      rw [pow_succ]; ring_nc
    rw [e1, ih, sig2_V, ← mul_assoc, leibniz_dp, Finset.sum_mul, Finset.sum_mul]
    have h2 : ∀ k ∈ Finset.range (m + 1), (m.choose k : A2) * (dpSem (delta^[k] eP) * V ^ (m - k)) * V =
        (m.choose k : A2) * (dpSem (delta^[k] eP) * V ^ (m + 1 - k)) := by
      intro k hk
      have : m + 1 - k = m - k + 1 := by have := Finset.mem_range.mp hk; omega
      rw [this, pow_succ]; simp only [mul_assoc]
    have h3 : ∀ k ∈ Finset.range m, (m.choose (k + 1) : A2) * (dpSem (delta^[k] eP) * V ^ (m - k)) * V =
        (m.choose (k + 1) : A2) * (dpSem (delta^[k] eP) * V ^ (m + 1 - k)) := by
      intro k hk
      have : m + 1 - k = m - k + 1 := by have := Finset.mem_range.mp hk; omega
      rw [this, pow_succ]; simp only [mul_assoc]
    rw [Finset.sum_congr rfl h2, Finset.sum_congr rfl h3]
    simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ (fun k => (m.choose (k + 1) : A2) * (dpSem (delta^[k] eP) * V ^ (m + 1 - k))),
      Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
    abel

theorem sigTerms_sem (A : List (ℕ × DP)) :
    sig2 * opSem A - opSem A * sig2 =
      ((sigLin A).map (linEv x1 x2 V)).sum + ((sigTerms A).map (termEv x1 x2 V)).sum := by
  rw [opSem, comm_sum, sigLin, sigTerms, sum_flatMap', List.map_map, ← List.sum_map_add]
  · congr 1; apply List.map_congr_left; intro t ht
    have hi := le_maxDeg A t ht
    simp only [Function.comp, linEv, List.map_map]
    rw [sum_range_list]
    have e : sig2 * (dpSem t.2 * V ^ t.1) - dpSem t.2 * V ^ t.1 * sig2 =
        (sig2 * dpSem t.2 - dpSem t.2 * sig2) * V ^ t.1 + dpSem t.2 * (sig2 * V ^ t.1 - V ^ t.1 * sig2) := by
      ring_nc
    rw [e, sig_sem, sig2_pow, Finset.mul_sum]
    rw [show dpEv x1 x2 = dpSem from rfl, Int.cast_one, one_mul]
    congr 1
    apply Finset.sum_congr rfl; intro k hk
    have hk' := Finset.mem_range.mp hk
    simp only [Function.comp, termEv]
    rw [iter_getD eP (maxDeg A) k (by omega)]
    rw [show dpEv x1 x2 = dpSem from rfl, Int.cast_natCast, ← mul_assoc (dpSem t.2),
      (Nat.cast_commute _ (dpSem t.2)).eq.symm]
    simp only [mul_assoc]

end DC2
