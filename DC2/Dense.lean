import Mathlib.Data.Nat.Choose.Basic

/-!
# Computable dense bivariate integer polynomials and the Kronecker check

A `DP` is a list of rows; row `i` lists the coefficients of `x₁^i x₂^j`, `j = 0, 1, …`.
An element `Σ pᵢ Vⁱ` of `ℚ[x₁,x₂]⟨V⟩` is a `List (ℕ × DP)`.
Everything here is executable by the kernel (structural recursion only).
-/

namespace DC2

abbrev Row := List Int
abbrev DP := List Row

def rowAdd : Row → Row → Row
  | [], s => s
  | a :: r, [] => a :: r
  | a :: r, b :: s => (a + b) :: rowAdd r s

def dpAdd : DP → DP → DP
  | [], s => s
  | a :: r, [] => a :: r
  | a :: r, b :: s => rowAdd a b :: dpAdd r s

def rowSmul (c : Int) (r : Row) : Row := r.map (c * ·)
def dpSmul (c : Int) (P : DP) : DP := P.map (rowSmul c)
def mulX1 (P : DP) : DP := [] :: P
def mulX2 (P : DP) : DP := P.map (0 :: ·)

def d1Aux : Int → DP → DP
  | _, [] => []
  | k, r :: rs => rowSmul k r :: d1Aux (k + 1) rs
/-- `∂/∂x₁`. -/
def dd1 : DP → DP
  | [] => []
  | _ :: rs => d1Aux 1 rs
def rowD2Aux : Int → Row → Row
  | _, [] => []
  | k, c :: cs => (k * c) :: rowD2Aux (k + 1) cs
def rowD2 : Row → Row
  | [] => []
  | _ :: cs => rowD2Aux 1 cs
/-- `∂/∂x₂`. -/
def dd2 (P : DP) : DP := P.map rowD2

/-- `δ = x₁² ∂₁ - (2 + 2 x₁ x₂) ∂₂` (the vector field `V`, `z₀ = 2`). -/
def delta (P : DP) : DP :=
  dpAdd (mulX1 (mulX1 (dd1 P))) (dpSmul (-2) (dpAdd (dd2 P) (mulX1 (mulX2 (dd2 P)))))

/-- `2σ = (1 - x₁ x₂) ∂₁ + 2 x₂² ∂₂` acting on polynomials. -/
def sig (P : DP) : DP :=
  dpAdd (dpAdd (dd1 P) (dpSmul (-1) (mulX1 (mulX2 (dd1 P))))) (dpSmul 2 (mulX2 (mulX2 (dd2 P))))

/-- Positive and negative parts of the Kronecker encoding (natural-number arithmetic is much
faster in the kernel than integer arithmetic). -/
def rowEncP (B : Nat) : Row → Nat
  | [] => 0
  | c :: cs => c.toNat + B * rowEncP B cs
def rowEncN (B : Nat) : Row → Nat
  | [] => 0
  | c :: cs => (-c).toNat + B * rowEncN B cs
def dpEncP (B BM : Nat) : DP → Nat
  | [] => 0
  | r :: rs => rowEncP B r + BM * dpEncP B BM rs
def dpEncN (B BM : Nat) : DP → Nat
  | [] => 0
  | r :: rs => rowEncN B r + BM * dpEncN B BM rs
/-- `P(BM, B)`. -/
def dpEnc (B BM : Nat) (P : DP) : Int := (dpEncP B BM P : Int) - (dpEncN B BM P : Int)
def rowNorm : Row → Nat
  | [] => 0
  | c :: cs => c.natAbs + rowNorm cs
def dpNorm : DP → Nat
  | [] => 0
  | r :: rs => rowNorm r + dpNorm rs
def dpLen : DP → Nat
  | [] => 0
  | r :: rs => max r.length (dpLen rs)

/-- `[P, δP, …, δⁿP]`. -/
def iter (P : DP) : Nat → List DP
  | 0 => [P]
  | n + 1 => P :: iter (delta P) n

/-- Product terms `(m, c, u, v)`, meaning `c • u v Vᵐ`. -/
abbrev Term := Nat × Int × DP × DP
/-- Linear terms `(m, c, w)`, meaning `c • w Vᵐ`. -/
abbrev Lin := Nat × Int × DP

def maxDeg (A : List (Nat × DP)) : Nat := A.foldr (fun t n => max t.1 n) 0

def kTerms (i j : Nat) (p : DP) (qs : List DP) : List Term :=
  (List.range (i + 1)).map fun k => (i - k + j, (Nat.choose i k : Int), p, qs.getD k [])

def iterOp (B : List (Nat × DP)) (n : Nat) : List (Nat × List DP) :=
  B.map fun t => (t.1, iter t.2 n)

/-- Terms of the product `A * B` (Leibniz rule `Vⁱ q = Σ C(i,k) δᵏq V^{i-k}`). -/
def prodTerms (A B : List (Nat × DP)) : List Term :=
  let Bt := iterOp B (maxDeg A)
  A.flatMap fun t => Bt.flatMap fun s => kTerms t.1 s.1 t.2 s.2

def scaleT (c : Int) (T : List Term) : List Term := T.map fun t => (t.1, c * t.2.1, t.2.2)

/-- Terms of `A * B - B * A`. -/
def commTerms (A B : List (Nat × DP)) : List Term :=
  prodTerms A B ++ scaleT (-1) (prodTerms B A)

/-- `e = -3 x₂`, `[2σ, V] = e V`. -/
def eP : DP := [[0, -3]]

/-- Product terms of `[2σ, Σ Pₘ Vᵐ] - Σ (2σ)(Pₘ) Vᵐ = Σ Pₘ Σ_{k<m} C(m,k+1) δᵏ(e) V^{m-k}`. -/
def sigTerms (A : List (Nat × DP)) : List Term :=
  let es := iter eP (maxDeg A)
  A.flatMap fun t =>
    (List.range t.1).map fun k => (t.1 - k, (Nat.choose t.1 (k + 1) : Int), t.2, es.getD k [])

def sigLin (A : List (Nat × DP)) : List Lin := A.map fun t => (t.1, 1, sig t.2)

def KK : Nat := 200
def Ms : Nat := 64
def BB : Nat := 2 ^ KK
def BBM : Nat := BB ^ Ms

def sumAt (m : Nat) (T : List Term) (L : List Lin) : Int :=
  ((T.filter (·.1 == m)).map fun t => t.2.1 * dpEnc BB BBM t.2.2.1 * dpEnc BB BBM t.2.2.2).sum +
  ((L.filter (·.1 == m)).map fun l => l.2.1 * dpEnc BB BBM l.2.2).sum

def bndAt (m : Nat) (T : List Term) (L : List Lin) : Nat :=
  ((T.filter (·.1 == m)).map fun t => t.2.1.natAbs * dpNorm t.2.2.1 * dpNorm t.2.2.2).sum +
  ((L.filter (·.1 == m)).map fun l => l.2.1.natAbs * dpNorm l.2.2).sum

def shapeOK (maxM : Nat) (T : List Term) (L : List Lin) : Bool :=
  T.all (fun t => t.1 ≤ maxM && dpLen t.2.2.1 + dpLen t.2.2.2 ≤ Ms + 1) &&
    L.all (fun l => l.1 ≤ maxM && dpLen l.2.2 ≤ Ms)

/-- The Kronecker check of `Σ_T c u v Vᵐ + Σ_L c w Vᵐ = 0`. -/
def check (maxM : Nat) (T : List Term) (L : List Lin) : Bool :=
  shapeOK maxM T L &&
    (List.range (maxM + 1)).all fun m => sumAt m T L == 0 && decide (bndAt m T L < 2 ^ KK)

end DC2
