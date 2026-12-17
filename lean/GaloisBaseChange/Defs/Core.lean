-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Basic.Real.Basic

/-!
# Definitions for the paper "Galois base change in every odd rank after one extension and a
universal tower for regular polarized motives"

Only the few objects that the formalized statements need are defined here. They are the
trust surface of the library: each definition is read against the paper.
-/

@[expose] public section

namespace GaloisBaseChange

/-- §4.1: the Legendre curve `y^2 = x(x-1)(x-λ)`, i.e. `y^2 = x^3 - (1+λ) x^2 + λ x`,
as a Weierstrass curve `y^2 + a₁xy + a₃y = x^3 + a₂x^2 + a₄x + a₆`. -/
def legendreCurve {R : Type*} [CommRing R] (l : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := -(1 + l)
  a₃ := 0
  a₄ := l
  a₆ := 0

/-- Lemma 4.1: the upper elementary (unipotent) matrix `u(x)`. -/
def upperUnip {R : Type*} [CommRing R] (x : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1, x; 0, 1]

/-- Lemma 4.1: the lower elementary (unipotent) matrix. -/
def lowerUnip {R : Type*} [CommRing R] (x : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1, 0; x, 1]

/-- Lemma 4.1: the matrix `diag(1,-1)` of a complex conjugation on the residual plane. -/
def diagSign (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  !![1, 0; 0, -1]

/-- The group commutator `[a,b] = a b a⁻¹ b⁻¹` of two square matrices (with Mathlib's matrix
inverse). -/
noncomputable def matCommutator {R : Type*} [CommRing R] (a b : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2) (Fin 2) R :=
  a * b * a⁻¹ * b⁻¹

/-- §8.2: the hyperbolic pairing `((x,f),(y,g)) ↦ g(x) + (-1)^m f(y)` on `W ⊕ W^∨`. -/
def hyperbolicPairing {K : Type*} [CommRing K] {W : Type*} [AddCommGroup W] [Module K W]
    (m : ℕ) (v₁ v₂ : W × Module.Dual K W) : K :=
  v₂.2 v₁.1 + (-1) ^ m * v₁.2 v₂.1

/-- §10.4 (Corollary J): the normalized symmetric character `C_m`, with
`C_m(2 cos θ) = sin((m+1)θ) / sin θ`; it is the Chebyshev polynomial of the second kind
evaluated at `t/2`. -/
noncomputable def symChar (m : ℕ) (t : ℝ) : ℝ :=
  (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (t / 2)

end GaloisBaseChange
