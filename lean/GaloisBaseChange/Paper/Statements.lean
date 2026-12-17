-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GaloisBaseChange.Defs.Core
import GaloisBaseChange.Proofs.Actions
import GaloisBaseChange.Proofs.Auxiliary
import GaloisBaseChange.Proofs.Basics
import GaloisBaseChange.Proofs.Lemma32Fields
import GaloisBaseChange.Proofs.Numerics67
import GaloisBaseChange.Proofs.Residual
import GaloisBaseChange.Proofs.Semicircle
import GaloisBaseChange.Proofs.Sections8to10
import GaloisBaseChange.Proofs.Symmetric
public import Mathlib.Algebra.Order.Group.Unbundled.Int
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The formalized claims of "Galois base change in every odd rank after one extension and a
universal tower for regular polarized motives"

One theorem per formalized claim, named by the paper's section, equation or lemma. The paper's
main theorems (Theorems A–J), Lemmas 2.1 and 3.1, Propositions 4.3 and 5.1 and Theorem 7.1 rest
on automorphic representations, compatible systems of Galois representations and potential
automorphy theorems, which Lean's library (Mathlib) lacks; they are not formalized. What is
formalized here are the paper's own group-theoretic, linear-algebraic and numerical steps.
-/

@[expose] public section

namespace GaloisBaseChange

open Equiv Polynomial

/-! ## §2.3 (proof of Lemma 2.1) -/

/-- §2.3: "Indeed `(ab-1-w)/2+(1-ab)/2=-w/2`, the same net twist as for each upper summand." -/
theorem sec2_3_net_twist (a b w : ℚ) :
    (a * b - 1 - w) / 2 + (1 - a * b) / 2 = -w / 2 := by
  exact sec2_3_net_twist_proved a b w

/-! ## §3.2, equation (3.1): the Sylow fixed field -/

/-- (3.1): "The index is odd": a Sylow two-subgroup `H_K` of `S_a` has odd index, so
`B = K^{H_K}` has odd degree. -/
theorem sec3_2_sylow_index_odd (a : ℕ) (H : Sylow 2 (Perm (Fin a))) :
    Odd (H : Subgroup (Perm (Fin a))).index := by
  exact sec3_2_sylow_index_odd_proved a H

/-- (3.1): "the core is trivial, so `K` is the normal closure of `B`" (for `a ≥ 5`). -/
theorem sec3_2_sylow_core_trivial (a : ℕ) (ha : 5 ≤ a) (H : Sylow 2 (Perm (Fin a))) :
    (H : Subgroup (Perm (Fin a))).normalCore = ⊥ := by
  exact sec3_2_sylow_core_trivial_proved a ha H

/-- (3.1): "Every field containing `B` acquires `K` by a solvable Galois extension": for a field
`X ⊇ B` the group `Gal(XK/X)` embeds, by restriction, into `Gal(K/B) = H_K`; every group that
embeds into a Sylow two-subgroup of `S_a` is solvable. -/
theorem sec3_2_solvable_over_B (a : ℕ) (H : Sylow 2 (Perm (Fin a))) (G : Type*) [Group G]
    (f : G →* (H : Subgroup (Perm (Fin a)))) (hf : Function.Injective f) : Group.IsSolvable G := by
  exact sec3_2_solvable_over_B_proved a H G f hf

/-! ## §3.3, Lemma 3.2 -/

/-- Proof of Lemma 3.2: "by the normal subgroups of `S_a`": for `a ≥ 5` they are `1`, `A_a`
and `S_a`. -/
theorem sec3_3_normal_subgroups_perm (α : Type*) [Fintype α] [DecidableEq α]
    (hα : 5 ≤ Fintype.card α) (N : Subgroup (Perm α)) (hN : N.Normal) :
    N = ⊥ ∨ N = alternatingGroup α ∨ N = ⊤ := by
  exact sec3_3_normal_subgroups_perm_proved α hα N hN

/-- **Lemma 3.2**, in Galois-group form. Paper: "Suppose `a ≥ 5`. Let `R/ℚ` be finite Galois with
`[R:ℚ] < |A_a|`. Let `M/ℚ` be any finite Galois extension containing `S_K`. Adjoining `K` to `M`
leaves the image on `R` unchanged."

Dictionary (Galois correspondence): `G` = the absolute Galois group of `ℚ`; `f` = restriction to
`K`, with `Gal(K/ℚ) ≅ S_a = Perm α` (so `f` is onto and `ker f = G_K`); `g` = restriction to `R`,
with `Q = Gal(R/ℚ)`, so `Nat.card Q = [R:ℚ]`; `A = G_M`, normal since `M/ℚ` is Galois;
`A.map f ≤ A_a` says `S_K ⊆ M`, `S_K` being the fixed field of `A_a`; `A ⊓ ker f = G_{MK}`.
The conclusion says that the images of `G_{MK}` and of `G_M` in `Gal(R/ℚ)` coincide. -/
theorem lemma_3_2_group_form {G Q α : Type*} [Group G] [Group Q] [Finite Q]
    [Fintype α] [DecidableEq α] (hα : 5 ≤ Fintype.card α)
    (f : G →* Perm α) (hf : Function.Surjective f) (g : G →* Q)
    (hQ : Nat.card Q < Nat.card (alternatingGroup α))
    (A : Subgroup G) (hA : A.Normal) (hAf : A.map f ≤ alternatingGroup α) :
    (A ⊓ f.ker).map g = A.map g := by
  exact lemma_3_2_group_form_proved hα f hf g hQ A hA hAf

/-- **Lemma 3.2**: "Suppose `a ≥ 5`. Let `R/ℚ` be finite Galois with `[R:ℚ] < |A_a|`. Let `M/ℚ` be any
finite Galois extension containing `S_K`. Adjoining `K` to `M` leaves the image on `R` unchanged."
Here `K`, `M`, `R` are finite Galois extensions of `ℚ` inside a common field `Ω`; `e` identifies
`Gal(K/ℚ)` with `S_a = Perm α`; `S_K` is the subfield of `K` fixed by the preimage of `A_a`, the
quadratic sign field. The image of `G_M` on `R` is `Gal(R/R ∩ M)` and that of `G_{MK}` is
`Gal(R/R ∩ MK)`, so the conclusion `R ∩ MK = R ∩ M` says that the image is unchanged. -/
theorem lemma_3_2_fields {Ω : Type*} [Field Ω] [Algebra ℚ Ω]
    (K M R : IntermediateField ℚ Ω)
    [FiniteDimensional ℚ K] [FiniteDimensional ℚ M] [FiniteDimensional ℚ R]
    [IsGalois ℚ K] [IsGalois ℚ M] [IsGalois ℚ R]
    {α : Type*} [Fintype α] [DecidableEq α] (hα : 5 ≤ Fintype.card α)
    (e : (K ≃ₐ[ℚ] K) ≃* Equiv.Perm α)
    (hS : IntermediateField.lift
      (IntermediateField.fixedField ((alternatingGroup α).comap e.toMonoidHom)) ≤ M)
    (hR : Module.finrank ℚ R < Nat.card (alternatingGroup α)) :
    R ⊓ (M ⊔ K) = R ⊓ M := by
  exact lemma_3_2_fields_proved K M R hα e hS hR

/-! ## §4.1: the auxiliary elliptic curve -/

/-- §4.1: for the Legendre curve `y^2 = x(x-1)(x-λ)` "the discriminant `16λ^2(1-λ)^2`", and
`c₄ = 16(λ^2-λ+1)`. -/
theorem sec4_1_legendre_invariants {R : Type*} [CommRing R] (l : R) :
    (legendreCurve l).Δ = 16 * l ^ 2 * (1 - l) ^ 2 ∧
    (legendreCurve l).c₄ = 16 * (l ^ 2 - l + 1) := by
  exact sec4_1_legendre_invariants_proved l

/-- §4.1: "At each valuation-one prime the discriminant ... has valuation two and `c₄` is a unit"
(the primes `q` and `r` there are odd). -/
theorem sec4_1_valuation_one (q : ℕ) [Fact q.Prime] (hq : q ≠ 2) (l : ℤ)
    (hl : padicValInt q l = 1) :
    padicValInt q (legendreCurve l).Δ = 2 ∧ ¬ (q : ℤ) ∣ (legendreCurve l).c₄ := by
  exact sec4_1_valuation_one_proved q hq l hl

/-- §4.1: "the node at `q` has rational tangents since `-1` is square" (`q ≡ 1 mod 4`): with
`λ ≡ 0 mod q` the reduction is `y^2 = x^3 - x^2`, whose tangent cone at the node is
`y^2 + x^2 = 0`, a product of two lines over `𝔽_q`. -/
theorem sec4_1_node_tangents_rational (q : ℕ) [Fact q.Prime] (hq : q % 4 = 1) :
    ∃ i : ZMod q, ∀ x y : ZMod q, y ^ 2 + x ^ 2 = (y - i * x) * (y + i * x) := by
  exact sec4_1_node_tangents_rational_proved q hq

/-- §4.1: "Impose `λ ≡ -1 mod s` ... At `s` the trace is zero by pairing `x` with `-x` on
`y^2 = x^3 - x`" (`s ≡ 3 mod 4`). The number of affine points is `∑ₓ (1 + χ(x(x-1)(x-λ)))`,
so the trace `a_s = s + 1 - #E(𝔽_s)` equals `-∑ₓ χ(x(x-1)(x-λ))`, which vanishes; hence the
Frobenius polynomial is `X^2 + s`. -/
theorem sec4_1_trace_zero_at_s (s : ℕ) [Fact s.Prime] (hs : s % 4 = 3) (l : ZMod s)
    (hl : l = -1) :
    ∑ x : ZMod s, quadraticChar (ZMod s) (x * (x - 1) * (x - l)) = 0 := by
  exact sec4_1_trace_zero_at_s_proved s hs l hl

/-- §4.1: "Thus `X^2+s` is the Frobenius polynomial and precludes an invariant rational line
modulo each `ℓ`" (since `-s` is a nonsquare modulo `ℓ`). -/
theorem sec4_1_no_invariant_line (ℓ : ℕ) [Fact ℓ.Prime] (s : ℤ)
    (hs : ¬ IsSquare (((-s : ℤ)) : ZMod ℓ)) (M : Matrix (Fin 2) (Fin 2) (ZMod ℓ))
    (hM : M.charpoly = X ^ 2 + C ((s : ℤ) : ZMod ℓ)) (v : Fin 2 → ZMod ℓ) (c : ZMod ℓ)
    (hv : M.mulVec v = c • v) : v = 0 := by
  exact sec4_1_no_invariant_line_proved ℓ s hs M hM v c hv

/-- §4.1: "Choose another fresh prime `s ≡ 3 mod 4` with `-s` nonsquare modulo every `ℓ ∈ 𝓛`,
by the Chinese remainder theorem and Dirichlet's theorem" (`𝓛` a finite set of odd primes;
"fresh": `s` exceeds any given bound). -/
theorem sec4_1_choice_of_s (L : Finset ℕ) (hL : ∀ ℓ ∈ L, ℓ.Prime ∧ ℓ ≠ 2) (N : ℕ) :
    ∃ s : ℕ, s.Prime ∧ N < s ∧ s % 4 = 3 ∧
      ∀ ℓ ∈ L, ¬ IsSquare (((-(s : ℤ)) : ℤ) : ZMod ℓ) := by
  exact sec4_1_choice_of_s_proved L hL N

/-- §4.1: "Prescribe `v_q(λ)=1` ... prescribe `v_r(λ)=1` ... Impose `λ ≡ -1 mod s`. All conditions
on `λ` are simultaneous congruences" (for distinct primes `q, r, s`). -/
theorem sec4_1_choice_of_lambda (q r s : ℕ) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) :
    ∃ l : ℤ, padicValInt q l = 1 ∧ padicValInt r l = 1 ∧ (l : ZMod s) = -1 := by
  exact sec4_1_choice_of_lambda_proved q r s hq hr hs hqr hqs hrs

/-! ## §4.1, Lemma 4.1 -/

/-- Lemma 4.1: "the identity `[u(x), diag(1,-1)] = u(2x)`" for the upper elementary matrix. -/
theorem lemma_4_1_commutator_upper {R : Type*} [CommRing R] (x : R) :
    matCommutator (upperUnip x) (diagSign R) = upperUnip (2 * x) := by
  exact lemma_4_1_commutator_upper_proved x

/-- Lemma 4.1: the same identity "for either upper or lower elementary matrix". -/
theorem lemma_4_1_commutator_lower {R : Type*} [CommRing R] (x : R) :
    matCommutator (lowerUnip x) (diagSign R) = lowerUnip (2 * x) := by
  exact lemma_4_1_commutator_lower_proved x

/-- Lemma 4.1: "The commutators therefore provide both full root groups ... since two is
invertible" (`ℓ` odd). -/
theorem lemma_4_1_root_groups (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) (y : ZMod ℓ) :
    ∃ x : ZMod ℓ, matCommutator (upperUnip x) (diagSign (ZMod ℓ)) = upperUnip y ∧
      matCommutator (lowerUnip x) (diagSign (ZMod ℓ)) = lowerUnip y := by
  exact lemma_4_1_root_groups_proved ℓ hℓ y

/-- **Lemma 4.1**, its group-theoretic deduction: "the residual image over `V(ζ_ℓ)` contains
`SL₂(𝔽_ℓ)`". Here `ρ` is the residual representation on `G` (= `G_ℚ`), whose image contains
`SL₂` (§4.1); `c` is a complex conjugation, of matrix `diag(1,-1)`; `H` (= `G_{V(ζ_ℓ)}`) contains
every commutator `g c g⁻¹ c⁻¹`, a product of two complex conjugations ("Products of two such
conjugations also fix `ζ_ℓ`" and fix the totally real `V`). Then every determinant-one matrix is
the image of an element of `H`. -/
theorem lemma_4_1_residual_image {F G : Type*} [Field F] [Group G] (h₂ : (2 : F) ≠ 0)
    (ρ : G →* Matrix (Fin 2) (Fin 2) F) (H : Subgroup G) (c : G)
    (hc : ρ c = diagSign F) (hcomm : ∀ g : G, g * c * g⁻¹ * c⁻¹ ∈ H)
    (hlarge : ∀ A : Matrix (Fin 2) (Fin 2) F, A.det = 1 → ∃ g, ρ g = A)
    (A : Matrix (Fin 2) (Fin 2) F) (hA : A.det = 1) : ∃ g ∈ H, ρ g = A := by
  exact lemma_4_1_residual_image_proved h₂ ρ H c hc hcomm hlarge A hA

/-! ## §4.2 and Lemma 4.2 -/

/-- (4.1): "The symmetric power pairing ... is alternating since `n-1` is odd and is perfect
since `(n-1)!` is invertible" (`n ≥ 2` even, `q > 2(n+1)` prime). -/
theorem sec4_2_pairing_numerics (n q : ℕ) (hn : 2 ≤ n) (hne : Even n) (hq : q.Prime)
    (hqn : 2 * (n + 1) < q) : Odd (n - 1) ∧ ¬ q ∣ (n - 1).factorial := by
  exact sec4_2_pairing_numerics_proved n q hn hne hq hqn

/-- Proof of Lemma 4.2: "Their commutator has distinct weights since `q > 2n`": the weights
`2i-(n-1)`, `0 ≤ i < n`, of the diagonal element on the monomials are distinct modulo `q`. -/
theorem lemma_4_2_distinct_weights (q n : ℕ) (hq : q.Prime) (hqn : 2 * n < q) (i j : ℕ)
    (hi : i < n) (hj : j < n)
    (h : ((2 * (i : ℤ) - ((n : ℤ) - 1) : ℤ) : ZMod q) = ((2 * (j : ℤ) - ((n : ℤ) - 1) : ℤ) : ZMod q)) :
    i = j := by
  exact lemma_4_2_distinct_weights_proved q n hq hqn i j hi hj h

/-- Proof of Lemma 4.2: "the nonzero steps are units": the coefficients `1, …, n-1` of the
raising and lowering operators on binary forms of degree `n-1` are units modulo `q`. -/
theorem lemma_4_2_steps_units (q n : ℕ) (hq : q.Prime) (hqn : 2 * n < q) (i : ℕ)
    (hi1 : 1 ≤ i) (hin : i ≤ n) : IsUnit ((i : ℕ) : ZMod q) := by
  exact lemma_4_2_steps_units_proved q n hq hqn i hi1 hin

/-- Proof of Lemma 4.2: "Values on either root group determine the coefficients of its action
polynomial by interpolation since the degree is less than `q`": a polynomial of degree `< q` with
coefficients in any field `k ⊇ 𝔽_q` (the coefficient field of the residual module) is determined
by its values at the `q` points of `𝔽_q` (the parameters `x` of the root group `u(x)`). -/
theorem lemma_4_2_interpolation (q : ℕ) [Fact q.Prime] (k : Type*) [Field k]
    [Algebra (ZMod q) k] (P R : k[X]) (hP : P.natDegree < q) (hR : R.natDegree < q)
    (h : ∀ x : ZMod q, P.eval (algebraMap (ZMod q) k x) = R.eval (algebraMap (ZMod q) k x)) :
    P = R := by
  exact lemma_4_2_interpolation_proved q k P R hP hR h

/-! ## §5.1 -/

/-- §5.1: "On the modified character and its conjugate the values are inverse powers with
exponents `2` and `-2`, distinct also modulo `p`": the value `x ≠ 1` of `η` has odd prime order
`t ≠ p`, so its reduction modulo `p` is still `≠ 1` with `x^t = 1`; then `x^2 ≠ x^{-2}`. -/
theorem sec5_1_values_distinct {G : Type*} [Group G] (x : G) (t : ℕ) (hx : x ≠ 1)
    (ht : x ^ t = 1) (hodd : Odd t) : x ^ 2 ≠ (x ^ 2)⁻¹ := by
  exact sec5_1_values_distinct_proved x t hx ht hodd

/-! ## §6.1, Lemma 6.1 -/

/-- Lemma 6.1: "`e_i = ∑_{j<f} h_{ij} p^j`, `0 ≤ h_{ij} ≤ C`, `0 ≤ e_i ≤ C(p^f-1)/(p-1)`". -/
theorem lemma_6_1_exponent_bound (p C f : ℕ) (hp : 1 ≤ p) (h : Fin f → ℕ)
    (hh : ∀ j, h j ≤ C) :
    (p - 1) * ∑ j, h j * p ^ (j : ℕ) ≤ C * (p ^ f - 1) := by
  exact lemma_6_1_exponent_bound_proved p C f hp h hh

/-- Lemma 6.1: "The exponents are distinct as integers by uniqueness of the digits" (`C < p`). -/
theorem lemma_6_1_digits_distinct (p C f : ℕ) (hCp : C < p) (h h' : Fin f → ℕ)
    (hh : ∀ j, h j ≤ C) (hh' : ∀ j, h' j ≤ C)
    (he : ∑ j, h j * p ^ (j : ℕ) = ∑ j, h' j * p ^ (j : ℕ)) : h = h' := by
  exact lemma_6_1_digits_distinct_proved p C f hCp h h' hh hh' he

/-- **Lemma 6.1** (the order bound): "Their pairwise ratios for distinct characters have order at
least `(p-1)/C`": the ratio of two of the characters is the fundamental character, of exact order
`p^f-1`, raised to `e_i - e_j`, so its order is the additive order of `e_i - e_j` modulo `p^f-1`.
Stated without division: `C · order ≥ p - 1` (here `1 ≤ C < p - 1`, the setting of §6.1). -/
theorem lemma_6_1_ratio_order (p C f : ℕ) (hC : 1 ≤ C) (hCp : C < p - 1) (h h' : Fin f → ℕ)
    (hh : ∀ j, h j ≤ C) (hh' : ∀ j, h' j ≤ C) (hne : h ≠ h') :
    p - 1 ≤ C * addOrderOf
      ((((∑ j, h j * p ^ (j : ℕ) : ℕ) : ℤ) - ((∑ j, h' j * p ^ (j : ℕ) : ℕ) : ℤ) : ℤ) :
        ZMod (p ^ f - 1)) := by
  exact lemma_6_1_ratio_order_proved p C f hC hCp h h' hh hh' hne

/-! ## §6.2 and §6.3 -/

/-- §6.2, step 1: "restriction divides the order by a factor at most `e`" (restriction of a
character of a cyclic group to its subgroup of index `e`). -/
theorem sec6_2_order_after_restriction {G : Type*} [Group G] (g : G) (e : ℕ) (he : 0 < e) :
    orderOf g ≤ e * orderOf (g ^ e) := by
  exact sec6_2_order_after_restriction_proved g e he

/-- §6.2, step 1: "leaving order at least `(p-1)/(Ce) > n`", from `C · o ≥ p - 1` (Lemma 6.1),
`o ≤ e · o'` and (1.1)'s `nCe < p-1`. -/
theorem sec6_2_order_exceeds_rank (n C e p o o' : ℕ) (hC : 0 < C) (he : 0 < e)
    (h1 : p - 1 ≤ C * o) (h2 : o ≤ e * o') (h3 : n * C * e < p - 1) :
    p - 1 ≤ C * e * o' ∧ n < o' := by
  exact sec6_2_order_exceeds_rank_proved n C e p o o' hC he h1 h2 h3

/-- (1.1) `gcd(e, 2·n!) = 1` gives: `e` is odd (§6.2, step 3: odd degree) and `e` is prime to every
`d ≤ n` (§6.3: "These two integers are coprime by (1.1)"). -/
theorem sec6_2_test_consequences (e n : ℕ) (h : Nat.gcd e (2 * n.factorial) = 1) :
    Odd e ∧ ∀ d, 1 ≤ d → d ≤ n → Nat.Coprime e d := by
  exact sec6_2_test_consequences_proved e n h

/-- §6.3: "Its order thus divides `e` and also ... the dimension of the constituent ... These two
integers are coprime by (1.1), so the twist is trivial." -/
theorem sec6_3_twist_trivial {G : Type*} [Group G] (χ : G) (e d : ℕ) (he : χ ^ e = 1)
    (hd : χ ^ d = 1) (hed : Nat.Coprime e d) : χ = 1 := by
  exact sec6_3_twist_trivial_proved χ e d he hd hed

/-! ## §7.1, proof of Theorem 7.1 -/

/-- §7.1: "every complex conjugation has trace of absolute value at most one, hence exactly one
in absolute value by odd dimension" (`a`, `b` = multiplicities of the eigenvalues `1`, `-1` of an
involution in odd dimension `a + b`, trace `a - b`). -/
theorem sec7_1_trace_abs_one (a b : ℕ) (hodd : Odd (a + b)) (h : |(a : ℤ) - b| ≤ 1) :
    |(a : ℤ) - b| = 1 := by
  exact sec7_1_trace_abs_one_proved a b hodd h

/-- §7.1: "Its integer trace ... is divisible by `m`. ... that difference is `±1`. Thus `m=1`." -/
theorem sec7_1_multiplicity_one (m : ℕ) (t : ℤ) (hm : (m : ℤ) ∣ t) (ht : t = 1 ∨ t = -1) :
    m = 1 := by
  exact sec7_1_multiplicity_one_proved m t hm ht

/-- §7.1: "the constituents occur with multiplicity one ... in a transitive orbit, so their
dimensions are odd" (`r` constituents of equal dimension `d` in odd rank `n`). -/
theorem sec7_1_constituent_dims_odd (n r d : ℕ) (h : n = r * d) (hn : Odd n) : Odd d := by
  exact sec7_1_constituent_dims_odd_proved n r d h hn

/-- §7.1: "Each constituent has weights symmetric around `w/2` ... Each therefore contributes the
middle weight" (a weight set of odd size, symmetric under `x ↦ w - x`, contains `w/2`). -/
theorem sec7_1_middle_weight (S : Finset ℤ) (w : ℤ) (hS : ∀ x ∈ S, w - x ∈ S)
    (hodd : Odd S.card) : ∃ x ∈ S, 2 * x = w := by
  exact sec7_1_middle_weight_proved S w hS hodd

/-- §7.1: "Regularity permits just one": constituents with pairwise disjoint weight sets
(regularity), each symmetric about `w/2` and of odd size, number at most one. -/
theorem sec7_1_single_constituent {ι : Type*} (I : Finset ι) (S : ι → Finset ℤ) (w : ℤ)
    (hsym : ∀ i ∈ I, ∀ x ∈ S i, w - x ∈ S i) (hodd : ∀ i ∈ I, Odd (S i).card)
    (hdisj : (I : Set ι).PairwiseDisjoint S) : I.card ≤ 1 := by
  exact sec7_1_single_constituent_proved I S w hsym hodd hdisj

/-- §7.1: "A block cycle of length `a > 1` forces two eigenvalues with ratio of exact order `a`
... scale the successive blocks by successive powers of a primitive `a`-th root. This conjugates
the operator to a scalar multiple of itself": if `T D = ζ D T` with `D` injective (`D` = `ζ^{-i}`
on the `i`-th block) and `ζ` a primitive `a`-th root of unity, then every nonzero eigenvalue `μ`
of `T` has a partner eigenvalue `ν` with `ν/μ` of exact order `a`. (The block-scaling
construction of `D` itself is not formalized.) -/
theorem sec7_1_block_cycle_eigenvalues {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T D : Module.End K V) (hD : Function.Injective D) (ζ : K) (a : ℕ)
    (hζ : IsPrimitiveRoot ζ a) (hTD : T * D = ζ • (D * T)) (μ : K) (hμ0 : μ ≠ 0)
    (hμ : T.HasEigenvalue μ) :
    ∃ ν, T.HasEigenvalue ν ∧ orderOf (ν / μ) = a := by
  exact sec7_1_block_cycle_eigenvalues_proved T D hD ζ a hζ hTD μ hμ0 hμ

/-- §7.1: "An irreducible odd-dimensional representation stays irreducible on this subgroup ...
by ruling out the quadratic self-twist by determinants" (also: "central characters would force
the twisting character raised to the odd rank to be trivial"). -/
theorem sec7_1_no_quadratic_self_twist {G : Type*} [Group G] (χ : G) (n : ℕ) (h2 : χ ^ 2 = 1)
    (hn : χ ^ n = 1) (hodd : Odd n) : χ = 1 := by
  exact sec7_1_no_quadratic_self_twist_proved χ n h2 hn hodd

/-! ## §7.2 -/

/-- §7.2: "in the cyclic group of order `p-1` a subgroup fails to contain the unique involution
exactly when its order is odd". -/
theorem sec7_2_involution_iff_even {G : Type*} [Group G] [Finite G] [IsCyclic G] (t : G)
    (ht : orderOf t = 2) (H : Subgroup G) : t ∈ H ↔ Even (Nat.card H) := by
  exact sec7_2_involution_iff_even_proved t ht H

/-- §7.2: "All `C_p` together have degree divisible by `2^{b+1}`": `C_p` has degree the full
two-part of `p-1`, the `C_p` are jointly disjoint, and there are `b+1` odd primes `p`. -/
theorem sec7_2_two_part_degree (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) :
    2 ^ P.card ∣ ∏ p ∈ P, 2 ^ padicValNat 2 (p - 1) := by
  exact sec7_2_two_part_degree_proved P hP

/-- §7.2, part 2: "`[Z:E]` divides `[X:FB]` ... Hence `Z` cannot contain all of them": a field
containing all `C_p` would make `2^{b+1}` divide `[Z:E]`, hence `[X:FB]`. -/
theorem sec7_2_part2_degree_argument (b dC dZE dX : ℕ) (h1 : 2 ^ (b + 1) ∣ dC)
    (h2 : dC ∣ dZE) (h3 : dZE ∣ dX) (h4 : ¬ 2 ^ (b + 1) ∣ dX) : False := by
  exact sec7_2_part2_degree_argument_proved b dC dZE dX h1 h2 h3 h4

/-- §7.2 (also §6.3): "restriction ... embeds its group into `H_K × Gal(L(i)/ℚ)`, which is
solvable" (`H_K` a finite two-group, `L(i)/ℚ` solvable). -/
theorem sec7_2_solvable_embedding {G H S : Type*} [Group G] [Group H] [Group S] [Finite H]
    (hH : IsPGroup 2 H) (hS : Group.IsSolvable S) (f : G →* H × S) (hf : Function.Injective f) :
    Group.IsSolvable G := by
  exact sec7_2_solvable_embedding_proved hH hS f hf

/-! ## §8.2 -/

/-- §8.2: "use the hyperbolic pairing `((x,f),(y,g)) ↦ g(x)+(-1)^m f(y)`" on `W ⊕ W^∨`: it has the
symmetry `(-1)^m` and is nondegenerate. -/
theorem sec8_2_hyperbolic_pairing {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (m : ℕ) :
    (∀ v₁ v₂ : W × Module.Dual K W,
      hyperbolicPairing m v₂ v₁ = (-1) ^ m * hyperbolicPairing m v₁ v₂) ∧
    (∀ v₁ : W × Module.Dual K W, (∀ v₂, hyperbolicPairing m v₁ v₂ = 0) → v₁ = 0) := by
  exact sec8_2_hyperbolic_pairing_proved m

/-- §8.2: "Regularity bounds `n` by `m₀+1`": distinct Hodge–Tate weights in `[0, m]`. -/
theorem sec8_2_rank_bound (m : ℕ) (S : Finset ℕ) (hS : ∀ h ∈ S, h ≤ m) : S.card ≤ m + 1 := by
  exact sec8_2_rank_bound_proved m S hS

/-- §8.2: "the integral trace has absolute value at most `(m₀+1)q_v^{m₀/2}` by purity". -/
theorem sec8_2_trace_bound (n m m₀ : ℕ) (q : ℝ) (hq : 1 ≤ q) (hn : n ≤ m₀ + 1) (hm : m ≤ m₀)
    (α : Fin n → ℂ) (hα : ∀ i, ‖α i‖ = q ^ ((m : ℝ) / 2)) :
    ‖∑ i, α i‖ ≤ (m₀ + 1) * q ^ ((m₀ : ℝ) / 2) := by
  exact sec8_2_trace_bound_proved n m m₀ q hq hn hm α hα

/-- §8.2: "At rank four with an alternating pairing and weights `a<b<c<d` symmetric about `w/2`,
the primitive exterior square has the five distinct labels `a+b, a+c, w, b+d, c+d`. Taking out
the pairing line removes one of the two middle copies." -/
theorem sec8_2_exterior_square_labels (a b c d w : ℤ) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (had : a + d = w) (hbc' : b + c = w) :
    ({a + b, a + c, a + d, b + c, b + d, c + d} : Multiset ℤ) =
      {a + b, a + c, w, w, b + d, c + d} ∧
    a + b < a + c ∧ a + c < w ∧ w < b + d ∧ b + d < c + d := by
  exact sec8_2_exterior_square_labels_proved a b c d w hab hbc hcd had hbc'

/-- §8.2: "all symmetric powers of a regular binary polarized system have distinct labelled
weights": the weights `i a + (k-i) b` of `Sym^k` are distinct when `a ≠ b`. -/
theorem sec8_2_sym_power_weights_distinct (a b : ℤ) (hab : a ≠ b) (k : ℕ) :
    Function.Injective (fun i : Fin (k + 1) => (i : ℤ) * a + ((k : ℤ) - i) * b) := by
  exact sec8_2_sym_power_weights_distinct_proved a b hab k

/-! ## §9.2 and §9.3 -/

/-- §9.2: "The operator `x` is semisimple since its order is prime to `b`. Thus it acts
trivially": `x^N = 1` with `N` invertible and `(x-1)^r = 0` force `x = 1`. -/
theorem sec9_2_unipotent_finite_order {R : Type*} [Ring R] (x : R) (N r : ℕ)
    (hN : IsUnit (N : R)) (hx : x ^ N = 1) (hr : (x - 1) ^ r = 0) : x = 1 := by
  exact sec9_2_unipotent_finite_order_proved x N r hN hx hr

/-- §9.2: "If a subgroup `D₀ ≤ Δ` is subnormal in `G` with a chain of length `r`, then for
`x ∈ D₀` repeated commutation down this chain gives `(x-1)^r V ⊆ V ∩ D₀`": for a normal subgroup
`V` and a chain `G = H 0 ⊵ H 1 ⊵ ⋯ ⊵ H r ∋ x`, the `i`-fold commutator `[x,[x,…,[x,v]]]` of
`v ∈ V` lies in `V ∩ H i` (in `V = 𝔽_b[W]`, written additively, `[x,v] = (x-1)v`). -/
theorem sec9_2_iterated_commutator {G : Type*} [Group G] (V : Subgroup G) (hV : V.Normal)
    (r : ℕ) (H : ℕ → Subgroup G) (h0 : H 0 = ⊤)
    (hchain : ∀ i < r, H (i + 1) ≤ H i ∧ ∀ y ∈ H i, ∀ z ∈ H (i + 1), y * z * y⁻¹ ∈ H (i + 1))
    (x : G) (hx : x ∈ H r) (v : G) (hv : v ∈ V) (i : ℕ) (hi : i ≤ r) :
    (fun y => x * y * x⁻¹ * y⁻¹)^[i] v ∈ V ⊓ H i := by
  exact sec9_2_iterated_commutator_proved V hV r H h0 hchain x hx v hv i hi

/-- §9.3: "`H_j` contains an odd permutation". -/
theorem sec9_3_sylow_has_odd_perm (N : ℕ) (hN : 2 ≤ N) (H : Sylow 2 (Perm (Fin N))) :
    ∃ σ ∈ (H : Subgroup (Perm (Fin N))), Perm.sign σ = -1 := by
  exact sec9_3_sylow_has_odd_perm_proved N hN H

/-- §9.3: "`A_{N_j} H_j = S_{N_j}`. Thus `A_{N_j}` is transitive on `S_{N_j}/H_j`." -/
theorem sec9_3_alternating_mul_sylow (N : ℕ) (hN : 2 ≤ N) (H : Sylow 2 (Perm (Fin N)))
    (g : Perm (Fin N)) :
    ∃ a ∈ alternatingGroup (Fin N), ∃ h ∈ (H : Subgroup (Perm (Fin N))), g = a * h := by
  exact sec9_3_alternating_mul_sylow_proved N hN H g

/-! ## §10.2 -/

/-- §10.2: "the cycle sign in dimension `d` per copy and length `f` is `(-1)^{d(f-1)}`": the
permutation cycling `f` blocks of size `d`. -/
theorem sec10_2_block_cycle_sign (d f : ℕ) :
    Perm.sign (Equiv.prodCongrLeft (fun _ : Fin d => finRotate f)) = (-1) ^ (d * (f - 1)) := by
  exact sec10_2_block_cycle_sign_proved d f

/-- §10.2: "`(-1)^{d(f-1)}`, which combines with `(-1)^{df}` to give `(-1)^d`". -/
theorem sec10_2_sign_identity (d f : ℕ) (hf : 1 ≤ f) :
    (-1 : ℤ) ^ (d * (f - 1)) * (-1) ^ (d * f) = (-1) ^ d := by
  exact sec10_2_sign_identity_proved d f hf

/-! ## §10.3 -/

/-- §10.3: "Since `|x_R| ≤ n`, for `0 ≤ t < 1` the relative lower density of `|x_R| > t` ... is at
least `(1-t^2)/(n^2-t^2)`" — the finite-stage inequality, for any weighted average with second
moment `M` (here `M → 1`). -/
theorem sec10_3_density_bound {ι : Type*} (s : Finset ι) (wt : ι → ℝ) (x : ι → ℂ)
    (n t M : ℝ) (hw : ∀ i ∈ s, 0 ≤ wt i) (hw1 : ∑ i ∈ s, wt i = 1) (hx : ∀ i ∈ s, ‖x i‖ ≤ n)
    (hM : ∑ i ∈ s, wt i * ‖x i‖ ^ 2 = M) (ht0 : 0 ≤ t) (htn : t < n) :
    (M - t ^ 2) / (n ^ 2 - t ^ 2) ≤ ∑ i ∈ s with t < ‖x i‖, wt i := by
  exact sec10_3_density_bound_proved s wt x n t M hw hw1 hx hM ht0 htn

/-- §10.3: the limit step: finite-stage bounds whose second moments tend to `1` give the lower
density bound `(1-t^2)/(n^2-t^2)` for `0 ≤ t < 1`. -/
theorem sec10_3_lower_density (n t : ℝ) (hn : 1 ≤ n) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (P M : ℕ → ℝ) (hP : ∀ X, (M X - t ^ 2) / (n ^ 2 - t ^ 2) ≤ P X) (hPb : ∀ X, P X ≤ 1)
    (hM : Filter.Tendsto M Filter.atTop (nhds 1)) :
    (1 - t ^ 2) / (n ^ 2 - t ^ 2) ≤ Filter.liminf P Filter.atTop := by
  exact sec10_3_lower_density_proved n t hn ht0 ht1 P M hP hPb hM

/-- §10.3: "For real traces the positive and negative sets each have relative lower density at
least `1/(2n^2)`, by `|x_R| ≥ |x_R|^2/n` and the vanishing mean" — the finite-stage inequality
with first moment `M₁` and second moment `M₂` (here `M₁ → 0`, `M₂ → 1`). -/
theorem sec10_3_sign_density_bound {ι : Type*} (s : Finset ι) (wt : ι → ℝ) (x : ι → ℝ)
    (n M₁ M₂ : ℝ) (hn : 0 < n) (hw : ∀ i ∈ s, 0 ≤ wt i) (hx : ∀ i ∈ s, |x i| ≤ n)
    (h1 : ∑ i ∈ s, wt i * x i = M₁) (h2 : ∑ i ∈ s, wt i * x i ^ 2 = M₂) :
    (M₂ - n * |M₁|) / (2 * n ^ 2) ≤ ∑ i ∈ s with 0 < x i, wt i ∧
    (M₂ - n * |M₁|) / (2 * n ^ 2) ≤ ∑ i ∈ s with x i < 0, wt i := by
  exact sec10_3_sign_density_bound_proved s wt x n M₁ M₂ hn hw hx h1 h2

/-! ## §10.4, Corollary J -/

/-- Corollary J: "The normalized symmetric characters `C_m(2cos θ) = sin((m+1)θ)/sin θ`". -/
theorem corJ_symChar_sine (m : ℕ) (θ : ℝ) :
    symChar m (2 * Real.cos θ) * Real.sin θ = Real.sin ((m + 1) * θ) := by
  exact corJ_symChar_sine_proved m θ

/-- Corollary J: the `C_m` "are orthonormal for the semicircle law". -/
theorem corJ_semicircle_orthonormal (m k : ℕ) :
    ∫ t in (-2 : ℝ)..2, symChar m t * symChar k t * (Real.sqrt (4 - t ^ 2) / (2 * Real.pi)) =
      if m = k then 1 else 0 := by
  exact corJ_semicircle_orthonormal_proved m k

end GaloisBaseChange
