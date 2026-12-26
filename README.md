# A Lean 4 proof that the Dixmier conjecture fails for the second Weyl algebra

This repository contains a Lean 4 / Mathlib proof of

```lean
theorem DC2.dixmier_two_false :
    ∃ φ : WeylAlg ℚ 2 →ₐ[ℚ] WeylAlg ℚ 2, Function.Injective φ ∧ ¬ Function.Surjective φ
```

that is, there is an injective, non-surjective `ℚ`-algebra endomorphism of the second Weyl algebra
`A₂(ℚ)`. The proof has no `sorry`, and

```
#print axioms DC2.dixmier_two_false
-- 'DC2.dixmier_two_false' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The large polynomial identities are checked by kernel reduction (`decide +kernel`); `native_decide`
is not used.

## The endomorphism

The proof verifies one explicit endomorphism: the case `d = 2`, `g = s + 3s²`,
`(v, s₁, z₀) = (1, 0, 2)`, `λ₀ = 1`, `n(f) = −½f³` of the construction in

> A. Maeda, *Counterexamples to the Dixmier conjecture for the second Weyl algebra of arbitrarily
> large index*, Zenodo, doi:[10.5281/zenodo.25389946](https://doi.org/10.5281/zenodo.25389946).

With `Z = 2 + x₁x₂`, `V = x₁²∂₁ − (2 + 2x₁x₂)∂₂` and `σ = ½(1 − x₁x₂)∂₁ + x₂²∂₂`, the map is

    x₁ ↦ f = x₁ Z,   x₂ ↦ b,   ∂₁ ↦ D = σ + ĉ,   ∂₂ ↦ a,

where `a`, `b`, `ĉ` are explicit elements of `ℚ[x₁, x₂]⟨V⟩` listed in `DC2/Data.lean`. As
differential operators the images have orders `0, 6, 10, 4` (computed in the paper; the orders
are not part of the Lean statement).

Only this one endomorphism is formalized. The general construction of the paper (every `d ≥ 2`,
the lifting theorem, the index bound) is not formalized here.

The first counterexample to the Dixmier conjecture for `A₂` is due to D. Kiselev
(*A proper self-embedding of the second Weyl algebra*, Zenodo, doi:10.5281/zenodo.24897505,
6 December 2026); see also S. Petkov (*Minimal quadratic-momentum counterexamples to the
two-dimensional Dixmier conjecture*, Hexagon 2612.01605). The endomorphism verified here is a
different one, from the paper above.

## How the proof works

| File | Content |
|---|---|
| `DC2/Weyl2.lean` | generators `x₁, x₂, ∂₁, ∂₂` of `WeylAlg ℚ 2`, their commutation relations, and `liftA2`: an algebra map out of `A₂` from four elements satisfying the six relations |
| `DC2/Dense.lean` | computable dense bivariate integer polynomials, the operations used below, a Kronecker encoding and a Boolean `check` |
| `DC2/Kron.lean` | soundness of `check`: if it returns `true`, the identity holds in every ring with two commuting elements |
| `DC2/Sem.lean` | meaning of the computable side in `A₂`: `[∂ᵢ, p]`, `[V, p]`, `[2σ, p]`, `[2σ, V] = −3x₂V`, the Leibniz rule for powers of `V` |
| `DC2/Data.lean` | the coefficients of `a`, `b`, `ĉ` (generated, see below) |
| `DC2/Relations.lean` | the six relations. `[a, b] = 1`, `[D, a] = 0`, `[D, b] = 0` by `decide +kernel` on `check`; `[f, a] = [f, b] = 0` and `[D, f] = 1` by hand |
| `DC2/NonSurj.lean` | injectivity (`A₂` is simple) and non-surjectivity |
| `DC2/Main.lean` | the endomorphism `phi` and `dixmier_two_false` |

Non-surjectivity uses a shorter argument than the paper. `x₁` is irreducible in `A₂` (the Bernstein
degree is additive and the elements of degree 0 are scalars). If `φ` were surjective, choose `u`,
`w` with `φ(u) = x₁` and `φ(w) = 2 + x₁x₂`; injectivity gives `uw = x₁`, so `u` or `w` is a scalar,
and then `x₁` or `2 + x₁x₂` would be a scalar.

The Weyl algebra `WeylAlg ℚ 2` and its simplicity come from the library
[algebraic-analysis](https://github.com/itpplasma/algebraic-analysis) (Apache-2.0), used as a Lake
dependency. `DC2/Weyl2.lean` checks that its generators satisfy `[∂ᵢ, xⱼ] = δᵢⱼ` and that all other
pairs commute.

## Building

Requires [elan](https://github.com/leanprover/elan). The toolchain (`lean-toolchain`) is
`leanprover/lean4:v4.35.0-rc3`.

```
lake exe cache get
lake build
```

`lake exe cache get` downloads the compiled Mathlib. The rest takes several minutes; the kernel
checks in `DC2/Relations.lean` alone take about 3 minutes.

## Regenerating the data

`DC2/Data.lean` is produced from exact rational arithmetic (requires Python with `python-flint`
and `sympy`):

```
cd scripts
python gen.py 1 0 --dump                      # writes dump_1_0.pkl
python gen_data.py dump_1_0.pkl ../DC2/Data.lean
```

`scripts/gen.py` is the script of the paper's repository; `scripts/gen_data.py` converts its output
to Lean, scaling each operator to integer coefficients.

## Licence

MIT (see `LICENSE`).

The proof, the computations and the formalization were developed with the assistance of Claude
(Anthropic).
