import DC2.Dense
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.LinearCombination

/-!
# Soundness of the Kronecker check

`check maxM T L = true` implies `Σ_T c u v Vᵐ + Σ_L c w Vᵐ = 0` in every ring in which the two
variables commute (`V` arbitrary). The polynomial identities for each `m` are reduced to the
vanishing of one integer (evaluation at `x₁ = B^M`, `x₂ = B`, `B = 2^200`), which determines the
polynomial because all coefficients are bounded by the ℓ¹ bound `< B` (digit lemma).
-/

namespace DC2

open Polynomial

section Ev

variable {R : Type*} [Ring R]

/-- Evaluation of a row at `x₂ = Y`. -/
def rowEv (Y : R) : Row → R
  | [] => 0
  | c :: cs => (c : R) + Y * rowEv Y cs

/-- Evaluation of a dense polynomial at `x₁ = X`, `x₂ = Y`. -/
def dpEv (X Y : R) : DP → R
  | [] => 0
  | r :: rs => rowEv Y r + X * dpEv X Y rs

theorem rowEnc_eq (B : ℕ) (r : Row) :
    (rowEncP B r : ℤ) - (rowEncN B r : ℤ) = rowEv (B : ℤ) r := by
  induction r with
  | nil => rfl
  | cons c cs ih =>
    simp only [rowEncP, rowEncN, rowEv, Nat.cast_add, Nat.cast_mul, Int.cast_id, ← ih]
    have := Int.toNat_sub_toNat_neg c
    linear_combination this

theorem dpEnc_eq (B BM : ℕ) (P : DP) : dpEnc B BM P = dpEv (BM : ℤ) (B : ℤ) P := by
  induction P with
  | nil => rfl
  | cons r rs ih =>
    simp only [dpEnc, dpEncP, dpEncN, dpEv, Nat.cast_add, Nat.cast_mul, ← ih, ← rowEnc_eq]
    ring

/-! ## Monomial lists -/

def rowMonos : Row → List (ℕ × ℤ)
  | [] => []
  | c :: cs => (0, c) :: (rowMonos cs).map (fun m => (m.1 + 1, m.2))

def dpMonos : DP → List (ℕ × ℕ × ℤ)
  | [] => []
  | r :: rs => (rowMonos r).map (fun m => (0, m.1, m.2)) ++
      (dpMonos rs).map (fun m => (m.1 + 1, m.2.1, m.2.2))

/-- `Σ c X^i Y^j` over a list of monomials `(i, j, c)`. -/
def monoSum (X Y : R) (S : List (ℕ × ℕ × ℤ)) : R :=
  (S.map fun m => (m.2.2 : R) * (X ^ m.1 * Y ^ m.2.1)).sum

theorem rowEv_eq (Y : R) (r : Row) :
    rowEv Y r = ((rowMonos r).map fun m => (m.2 : R) * Y ^ m.1).sum := by
  induction r with
  | nil => rfl
  | cons c cs ih =>
    simp only [rowEv, rowMonos, List.map_cons, List.sum_cons, List.map_map, pow_zero, mul_one, ih,
      ← List.sum_map_mul_left]
    congr 2
    apply List.map_congr_left; intro m _
    simp only [Function.comp, pow_succ']
    rw [← mul_assoc, ← mul_assoc, (Int.cast_commute m.2 Y).eq]

theorem dpEv_eq (X Y : R) (P : DP) : dpEv X Y P = monoSum X Y (dpMonos P) := by
  induction P with
  | nil => rfl
  | cons r rs ih =>
    simp only [dpEv, dpMonos, monoSum, List.map_append, List.sum_append, List.map_map, ih,
      rowEv_eq, ← List.sum_map_mul_left]
    congr 1
    · congr 1; apply List.map_congr_left; intro m _; simp
    · congr 1; apply List.map_congr_left; intro m _
      simp only [Function.comp, pow_succ']
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, (Int.cast_commute m.2.2 X).eq]

theorem rowMonos_norm (r : Row) : ((rowMonos r).map fun m => m.2.natAbs).sum = rowNorm r := by
  induction r with
  | nil => rfl
  | cons c cs ih => simp [rowMonos, rowNorm, List.map_map, Function.comp_def, ← ih]

theorem dpMonos_norm (P : DP) : ((dpMonos P).map fun m => m.2.2.natAbs).sum = dpNorm P := by
  induction P with
  | nil => rfl
  | cons r rs ih =>
    simp [dpMonos, dpNorm, List.map_map, Function.comp_def, ← ih, ← rowMonos_norm]

theorem rowMonos_lt {r : Row} {m : ℕ × ℤ} (h : m ∈ rowMonos r) : m.1 < r.length := by
  induction r generalizing m with
  | nil => simp [rowMonos] at h
  | cons c cs ih =>
    simp only [rowMonos, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨m', hm', rfl⟩
    · simp
    · simpa using ih (m := m') hm'

theorem dpMonos_lt {P : DP} {m : ℕ × ℕ × ℤ} (h : m ∈ dpMonos P) : m.2.1 < dpLen P := by
  induction P generalizing m with
  | nil => simp [dpMonos] at h
  | cons r rs ih =>
    simp only [dpMonos, List.mem_append, List.mem_map] at h
    rcases h with ⟨m', hm', rfl⟩ | ⟨m', hm', rfl⟩
    · exact lt_of_lt_of_le (rowMonos_lt hm') (le_max_left _ _)
    · exact lt_of_lt_of_le (ih (m := m') hm') (le_max_right _ _)

/-- Monomials of `c • u v`. -/
def prodMonos (c : ℤ) (u v : DP) : List (ℕ × ℕ × ℤ) :=
  (dpMonos u).flatMap fun m => (dpMonos v).map fun m' =>
    (m.1 + m'.1, m.2.1 + m'.2.1, c * m.2.2 * m'.2.2)

/-- Monomials of `c • w`. -/
def linMonos (c : ℤ) (w : DP) : List (ℕ × ℕ × ℤ) :=
  (dpMonos w).map fun m => (m.1, m.2.1, c * m.2.2)

theorem mono_mul {X Y : R} (h : Commute X Y) (c a b : ℤ) (i j i' j' : ℕ) :
    (c : R) * ((a : R) * (X ^ i * Y ^ j)) * ((b : R) * (X ^ i' * Y ^ j')) =
      ((c * a * b : ℤ) : R) * (X ^ (i + i') * Y ^ (j + j')) := by
  rw [Int.cast_mul, Int.cast_mul, pow_add, pow_add]
  simp only [mul_assoc]
  rw [(Int.cast_commute b (Y ^ j)).symm.left_comm, (Int.cast_commute b (X ^ i)).symm.left_comm,
    (h.pow_pow i' j).symm.left_comm]

theorem flat_sum {α β γ M : Type*} [AddCommMonoid M] (l1 : List α) (l2 : List β)
    (φ : α → β → γ) (w : γ → M) :
    ((l1.flatMap fun a => l2.map (φ a)).map w).sum = (l1.map fun a => (l2.map fun b => w (φ a b)).sum).sum := by
  induction l1 with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_map,
      Function.comp_def]

theorem prodMonos_sum {X Y : R} (h : Commute X Y) (c : ℤ) (u v : DP) :
    (c : R) * dpEv X Y u * dpEv X Y v = monoSum X Y (prodMonos c u v) := by
  rw [dpEv_eq, dpEv_eq, monoSum, monoSum, monoSum, prodMonos, flat_sum]
  rw [show ∀ (l : List (ℕ × ℕ × ℤ)) (f : ℕ × ℕ × ℤ → R) (G : R),
      (c : R) * (l.map f).sum * G = (l.map fun a => (c : R) * f a * G).sum from
    fun l f G => by rw [List.sum_map_mul_right, List.sum_map_mul_left]]
  congr 1; apply List.map_congr_left; intro a _
  rw [← List.sum_map_mul_left]
  congr 1; apply List.map_congr_left; intro b _
  exact mono_mul h _ _ _ _ _ _ _

theorem linMonos_sum (X Y : R) (c : ℤ) (w : DP) :
    (c : R) * dpEv X Y w = monoSum X Y (linMonos c w) := by
  rw [dpEv_eq, monoSum, monoSum, linMonos, List.map_map, ← List.sum_map_mul_left]
  congr 1; apply List.map_congr_left; intro m _
  simp [mul_assoc]

theorem prodMonos_norm (c : ℤ) (u v : DP) :
    ((prodMonos c u v).map fun m => m.2.2.natAbs).sum = c.natAbs * dpNorm u * dpNorm v := by
  rw [← dpMonos_norm, ← dpMonos_norm, prodMonos, flat_sum]
  rw [show ∀ (l : List (ℕ × ℕ × ℤ)) (f : ℕ × ℕ × ℤ → ℕ) (G : ℕ),
      c.natAbs * (l.map f).sum * G = (l.map fun a => c.natAbs * f a * G).sum from
    fun l f G => by rw [List.sum_map_mul_right, List.sum_map_mul_left]]
  congr 1; apply List.map_congr_left; intro a _
  rw [← List.sum_map_mul_left]
  congr 1; apply List.map_congr_left; intro b _
  simp [Int.natAbs_mul]

theorem linMonos_norm (c : ℤ) (w : DP) :
    ((linMonos c w).map fun m => m.2.2.natAbs).sum = c.natAbs * dpNorm w := by
  rw [← dpMonos_norm, linMonos, List.map_map, ← List.sum_map_mul_left]
  simp [Function.comp_def, Int.natAbs_mul]

theorem prodMonos_lt {c : ℤ} {u v : DP} {m : ℕ × ℕ × ℤ} (h : m ∈ prodMonos c u v) :
    m.2.1 + 2 ≤ dpLen u + dpLen v := by
  simp only [prodMonos, List.mem_flatMap, List.mem_map] at h
  obtain ⟨m1, h1, m2, h2, rfl⟩ := h
  have := dpMonos_lt h1; have := dpMonos_lt h2
  simp only; omega

theorem linMonos_lt {c : ℤ} {w : DP} {m : ℕ × ℕ × ℤ} (h : m ∈ linMonos c w) :
    m.2.1 < dpLen w := by
  simp only [linMonos, List.mem_map] at h
  obtain ⟨m1, h1, rfl⟩ := h
  exact dpMonos_lt (m := m1) h1

end Ev

/-! ## Grouping and the digit lemma -/

theorem sum_group {α M : Type*} [AddCommMonoid M] (key : α → ℕ) (f : α → M) (Nmax : ℕ) :
    ∀ (S : List α), (∀ a ∈ S, key a < Nmax) →
      (S.map f).sum = ∑ N ∈ Finset.range Nmax, ((S.filter (fun a => key a == N)).map f).sum
  | [], _ => by simp
  | a :: S, h => by
    rw [List.map_cons, List.sum_cons, sum_group key f Nmax S (fun b hb => h b (by simp [hb]))]
    have ha : key a ∈ Finset.range Nmax := Finset.mem_range.mpr (h a (by simp))
    have : ∀ N, ((List.filter (fun b => key b == N) (a :: S)).map f).sum =
        (if key a = N then f a else 0) + ((S.filter (fun b => key b == N)).map f).sum := by
      intro N
      by_cases hN : key a = N <;> simp [hN]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, ha, ite_true]

theorem coeff_listSum {α : Type*} (key : α → ℕ) (c : α → ℤ) (S : List α) (N : ℕ) :
    ((S.map fun a => C (c a) * X ^ key a).sum).coeff N =
      ((S.filter (fun a => key a == N)).map c).sum := by
  induction S with
  | nil => simp
  | cons a S ih =>
    rw [List.map_cons, List.sum_cons, coeff_add, ih, coeff_C_mul_X_pow]
    by_cases hN : key a = N
    · simp [hN]
    · simp [hN, Ne.symm hN]

theorem digit (B : ℤ) (hB : 0 < B) :
    ∀ n, ∀ P : ℤ[X], P.natDegree = n → (∀ N, |P.coeff N| < B) → P.eval B = 0 → P = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P hn hc he
  have hsplit := X_mul_divX_add P
  have he' : B * (divX P).eval B + P.coeff 0 = 0 := by
    rw [← he]; conv_rhs => rw [← hsplit]
    simp
  have h0 : P.coeff 0 = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd _ (hc 0)
    exact ⟨-(divX P).eval B, by linarith⟩
  rw [h0, add_zero] at he'
  have hd : (divX P).eval B = 0 := (mul_eq_zero.mp he').resolve_left hB.ne'
  by_cases hn0 : n = 0
  · rw [eq_C_of_natDegree_eq_zero (p := P) (by omega), h0, C_0]
  · have hdiv : divX P = 0 := by
      apply ih (divX P).natDegree _ (divX P) rfl (fun N => by rw [coeff_divX]; exact hc _) hd
      rw [natDegree_divX_eq_natDegree_tsub_one, hn]; omega
    rw [← hsplit, hdiv, h0]; simp

/-- **The digit lemma for monomial lists.** -/
theorem monoSum_eq_zero {R : Type*} [Ring R] (X0 Y0 : R) (Bn M : ℕ) (hB : 0 < Bn)
    (S : List (ℕ × ℕ × ℤ)) (hj : ∀ m ∈ S, m.2.1 < M)
    (hb : (S.map fun m => m.2.2.natAbs).sum < Bn)
    (hz : monoSum ((Bn : ℤ) ^ M) (Bn : ℤ) S = 0) : monoSum X0 Y0 S = 0 := by
  set key : ℕ × ℕ × ℤ → ℕ := fun m => M * m.1 + m.2.1
  set Nmax := (S.map key).sum + 1
  have hkey : ∀ m ∈ S, key m < Nmax := by
    intro m hm
    have : key m ≤ (S.map key).sum := List.le_sum_of_mem (List.mem_map_of_mem hm)
    omega
  -- the univariate polynomial
  set P : ℤ[X] := (S.map fun m => C m.2.2 * (Polynomial.X : ℤ[X]) ^ key m).sum
  have hdm : ∀ m ∈ S, key m / M = m.1 ∧ key m % M = m.2.1 := by
    intro m hm
    have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) (hj m hm)
    constructor
    · simp only [key]; rw [Nat.mul_add_div hM, Nat.div_eq_of_lt (hj m hm), add_zero]
    · simp only [key]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (hj m hm)]
  have hP : P = 0 := by
    apply digit (Bn : ℤ) (by exact_mod_cast hB) _ P rfl
    · intro N
      rw [coeff_listSum]
      calc |((S.filter (fun a => key a == N)).map fun m => m.2.2).sum|
          ≤ ((S.filter (fun a => key a == N)).map fun m => |m.2.2|).sum := by
            have := List.le_sum_of_subadditive (α := ℤ) (β := ℤ) (abs : ℤ → ℤ) abs_zero.le
              abs_add_le ((S.filter fun a => key a == N).map fun m => m.2.2)
            simpa [List.map_map, Function.comp_def] using this
        _ ≤ (S.map fun m => |m.2.2|).sum := by
            apply List.Sublist.sum_le_sum
              (List.Sublist.map (fun m : ℕ × ℕ × ℤ => |m.2.2|) List.filter_sublist)
            intro x hx; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact abs_nonneg _
        _ = (((S.map fun m => m.2.2.natAbs).sum : ℕ) : ℤ) := by
            simp [Nat.cast_list_sum, List.map_map, Function.comp_def]
        _ < Bn := by exact_mod_cast hb
    · rw [← hz, monoSum, eval_listSum, List.map_map]
      congr 1; apply List.map_congr_left; intro m _
      simp [key, pow_add, pow_mul, mul_comm]
  have hcoef : ∀ N, ((S.filter (fun a => key a == N)).map fun m => m.2.2).sum = 0 := by
    intro N
    have := congrArg (fun p => Polynomial.coeff p N) hP
    simpa only [P, coeff_listSum, coeff_zero] using this
  rw [monoSum]
  have : (S.map fun m => (m.2.2 : R) * (X0 ^ m.1 * Y0 ^ m.2.1)) =
      S.map fun m => (m.2.2 : R) * (X0 ^ (key m / M) * Y0 ^ (key m % M)) := by
    apply List.map_congr_left; intro m hm; rw [(hdm m hm).1, (hdm m hm).2]
  rw [this, sum_group key _ Nmax S hkey]
  apply Finset.sum_eq_zero; intro N _
  have : ((S.filter (fun a => key a == N)).map
      fun m => (m.2.2 : R) * (X0 ^ (key m / M) * Y0 ^ (key m % M))) =
      (S.filter (fun a => key a == N)).map fun m => (m.2.2 : R) * (X0 ^ (N / M) * Y0 ^ (N % M)) := by
    apply List.map_congr_left; intro m hm
    rw [List.mem_filter, beq_iff_eq] at hm; rw [hm.2]
  rw [this, List.sum_map_mul_right]
  have hc : ((S.filter (fun a => key a == N)).map fun m => (m.2.2 : R)).sum =
      ((((S.filter (fun a => key a == N)).map fun m => m.2.2).sum : ℤ) : R) := by
    simp [Int.cast_list_sum, List.map_map, Function.comp_def]
  rw [hc, hcoef, Int.cast_zero, zero_mul]

/-! ## Soundness of `check` -/

section Check

variable {R : Type*} [Ring R]

def termEv (X Y V : R) (t : Term) : R := (t.2.1 : R) * dpEv X Y t.2.2.1 * dpEv X Y t.2.2.2 * V ^ t.1
def linEv (X Y V : R) (l : Lin) : R := (l.2.1 : R) * dpEv X Y l.2.2 * V ^ l.1

theorem terms_monos {R' : Type*} [Ring R'] (Tm : List Term) (Lm : List Lin) {X' Y' : R'}
    (hc : Commute X' Y') :
    (Tm.map fun t => (t.2.1 : R') * dpEv X' Y' t.2.2.1 * dpEv X' Y' t.2.2.2).sum +
      (Lm.map fun l => (l.2.1 : R') * dpEv X' Y' l.2.2).sum =
    monoSum X' Y' (Tm.flatMap (fun t => prodMonos t.2.1 t.2.2.1 t.2.2.2) ++
      Lm.flatMap (fun l => linMonos l.2.1 l.2.2)) := by
  simp only [monoSum, List.map_append, List.sum_append, List.flatMap_def,
    List.map_flatten, List.sum_flatten, List.map_map]
  congr 1
  · congr 1; apply List.map_congr_left; intro t _; simp only [Function.comp]
    rw [prodMonos_sum hc]; rfl
  · congr 1; apply List.map_congr_left; intro l _; simp only [Function.comp]
    rw [linMonos_sum]; rfl

theorem check_sound {X Y : R} (hXY : Commute X Y) (V : R) {maxM : ℕ} {T : List Term}
    {L : List Lin} (h : check maxM T L = true) :
    (T.map (termEv X Y V)).sum + (L.map (linEv X Y V)).sum = 0 := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨hs, hm⟩ := h
  simp only [shapeOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
  obtain ⟨hT, hL⟩ := hs
  rw [sum_group (fun t => t.1) _ (maxM + 1) T (fun t ht => by have := (hT t ht).1; omega),
    sum_group (fun l => l.1) _ (maxM + 1) L (fun l hl => by have := (hL l hl).1; omega),
    ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro m hm'
  obtain ⟨hsum, hbnd⟩ := hm m (Finset.mem_range.mp hm')
  set Tm := T.filter (fun t => t.1 == m)
  set Lm := L.filter (fun l => l.1 == m)
  -- factor out `V ^ m`
  have hT' : (Tm.map (termEv X Y V)).sum =
      (Tm.map fun t => (t.2.1 : R) * dpEv X Y t.2.2.1 * dpEv X Y t.2.2.2).sum * V ^ m := by
    rw [← List.sum_map_mul_right]; apply congrArg; apply List.map_congr_left
    intro t ht; rw [List.mem_filter, beq_iff_eq] at ht; simp [termEv, ht.2]
  have hL' : (Lm.map (linEv X Y V)).sum =
      (Lm.map fun l => (l.2.1 : R) * dpEv X Y l.2.2).sum * V ^ m := by
    rw [← List.sum_map_mul_right]; apply congrArg; apply List.map_congr_left
    intro l hl; rw [List.mem_filter, beq_iff_eq] at hl; simp [linEv, hl.2]
  rw [hT', hL', ← add_mul]
  convert zero_mul (V ^ m)
  -- the monomial list
  set S := Tm.flatMap (fun t => prodMonos t.2.1 t.2.2.1 t.2.2.2) ++
    Lm.flatMap (fun l => linMonos l.2.1 l.2.2)
  rw [terms_monos Tm Lm hXY]
  apply monoSum_eq_zero X Y (2 ^ KK) Ms (by positivity) S
  · intro m hm
    simp only [S, List.mem_append, List.mem_flatMap] at hm
    rcases hm with ⟨t, ht, hmt⟩ | ⟨l, hl, hml⟩
    · have := prodMonos_lt hmt
      have := (hT t (List.mem_filter.mp ht).1).2
      omega
    · have := linMonos_lt hml
      have := (hL l (List.mem_filter.mp hl).1).2
      omega
  · convert hbnd using 1
    simp only [S, bndAt, List.map_append, List.sum_append, List.flatMap_def,
      List.map_flatten, List.sum_flatten, List.map_map]
    congr 1
    · congr 1; apply List.map_congr_left; intro t _; simp only [Function.comp]; rw [prodMonos_norm]
    · congr 1; apply List.map_congr_left; intro l _; simp only [Function.comp]; rw [linMonos_norm]
  · rw [← terms_monos Tm Lm (Commute.all _ _)]
    convert hsum using 1
    simp only [sumAt, dpEnc_eq, BB, BBM]
    push_cast
    rfl

end Check

end DC2
