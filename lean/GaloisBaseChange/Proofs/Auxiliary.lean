-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GaloisBaseChange.Defs.Core
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-!
# The auxiliary Legendre family and the choice of primes
-/

public section
namespace GaloisBaseChange
open Equiv Polynomial

theorem sec4_1_trace_zero_at_s_proved (s : ℕ) [Fact s.Prime] (hs : s % 4 = 3) (l : ZMod s)
    (hl : l = -1) :
    ∑ x : ZMod s, quadraticChar (ZMod s) (x * (x - 1) * (x - l)) = 0 := by
  subst l
  have hneg : quadraticChar (ZMod s) (-1) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff, ZMod.card]
    exact not_not.mpr hs
  let f (x : ZMod s) := quadraticChar (ZMod s) (x * (x - 1) * (x - -1))
  have hsum : (∑ x, f x) = -(∑ x, f x) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.neg _) _ _ fun x => ?_
    change f x = -f (-x)
    have hpoly : (-x) * (-x - 1) * (-x - -1) = -1 * (x * (x - 1) * (x - -1)) := by ring
    unfold f
    rw [hpoly, map_mul (quadraticChar (ZMod s)) (-1), hneg, neg_one_mul, neg_neg]
  change (∑ x, f x) = 0
  omega

theorem sec4_1_no_invariant_line_proved (ℓ : ℕ) [Fact ℓ.Prime] (s : ℤ)
    (hs : ¬ IsSquare (((-s : ℤ)) : ZMod ℓ)) (M : Matrix (Fin 2) (Fin 2) (ZMod ℓ))
    (hM : M.charpoly = X ^ 2 + C ((s : ℤ) : ZMod ℓ)) (v : Fin 2 → ZMod ℓ) (c : ZMod ℓ)
    (hv : M.mulVec v = c • v) : v = 0 := by
  by_contra hv0
  have hev : Module.End.HasEigenvalue M.toLin' c :=
    Module.End.hasEigenvalue_of_hasEigenvector
      (show Module.End.HasEigenvector M.toLin' c v from ⟨Module.End.mem_eigenspace_iff.mpr hv, hv0⟩)
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin', hM,
    Polynomial.IsRoot, eval_add, eval_pow, eval_X, eval_C] at hev
  apply hs
  refine ⟨c, ?_⟩
  rw [Int.cast_neg, ← sq, eq_neg_of_add_eq_zero_left hev]

theorem sec4_1_choice_of_lambda_proved (q r s : ℕ) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) :
    ∃ l : ℤ, padicValInt q l = 1 ∧ padicValInt r l = 1 ∧ (l : ZMod s) = -1 := by
  -- Congruence to a prime modulo its square fixes the valuation exactly.
  have val_one (p k : ℕ) (hp : p.Prime) (hk : k ≡ p [MOD p ^ 2]) :
      padicValInt p (k : ℤ) = 1 := by
    have : Fact p.Prime := ⟨hp⟩
    have hdiv : p ∣ k := (hk.dvd_iff (dvd_pow_self p (by decide : 2 ≠ 0))).mpr dvd_rfl
    have hndiv : ¬ p ^ 2 ∣ k := by
      rw [hk.dvd_iff (dvd_refl (p ^ 2))]
      apply Nat.not_dvd_of_pos_of_lt hp.pos
      simpa using Nat.pow_lt_pow_right hp.one_lt (by decide : 1 < 2)
    have hk0 : k ≠ 0 := fun h => hndiv (h ▸ dvd_zero _)
    rw [padicValInt.of_nat]
    have hlow := one_le_padicValNat_of_dvd hk0 hdiv
    rw [padicValNat_dvd_iff_le hk0] at hndiv
    omega
  have hco := ((Nat.coprime_primes hq hr).mpr hqr).pow 2 2
  obtain ⟨a, haq, har⟩ := Nat.chineseRemainder hco q r
  have hco' : Nat.Coprime (q ^ 2 * r ^ 2) s :=
    Nat.coprime_mul_iff_left.mpr
      ⟨((Nat.coprime_primes hq hs).mpr hqs).pow_left 2,
       ((Nat.coprime_primes hr hs).mpr hrs).pow_left 2⟩
  obtain ⟨k, hk, hks⟩ := Nat.chineseRemainder hco' a (s - 1)
  refine ⟨k, val_one q k hq ((hk.of_dvd (dvd_mul_right _ _)).trans haq),
    val_one r k hr ((hk.of_dvd (dvd_mul_left _ _)).trans har), ?_⟩
  rw [Int.cast_natCast, (ZMod.natCast_eq_natCast_iff _ _ _).mpr hks,
    Nat.cast_sub hs.one_lt.le, ZMod.natCast_self, Nat.cast_one, zero_sub]

theorem sec4_1_choice_of_s_proved (L : Finset ℕ) (hL : ∀ ℓ ∈ L, ℓ.Prime ∧ ℓ ≠ 2) (N : ℕ) :
    ∃ s : ℕ, s.Prime ∧ N < s ∧ s % 4 = 3 ∧
      ∀ ℓ ∈ L, ¬ IsSquare (((-(s : ℤ)) : ℤ) : ZMod ℓ) := by
  -- Pick one nonzero residue at each odd prime whose negative is a nonsquare.
  have pick : ∀ ℓ ∈ L, ∃ a : ℕ, ¬ IsSquare (-(a : ZMod ℓ)) := by
    intro ℓ hℓ
    have : Fact ℓ.Prime := ⟨(hL ℓ hℓ).1⟩
    obtain ⟨z, hz⟩ := FiniteField.exists_nonsquare
      (F := ZMod ℓ) (by rw [ZMod.ringChar_zmod_n]; exact (hL ℓ hℓ).2)
    exact ⟨(-z).val, by rw [ZMod.natCast_zmod_val, neg_neg]; exact hz⟩
  choose! a ha using pick
  let P := ∏ ℓ ∈ L, ℓ
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ℓ hℓ => (hL ℓ hℓ).1.ne_zero
  have hodd : Nat.Coprime 4 P := by
    refine Nat.coprime_prod_right_iff.mpr fun ℓ hℓ => ?_
    exact ((Nat.coprime_primes Nat.prime_two (hL ℓ hℓ).1).mpr (hL ℓ hℓ).2.symm).pow_left 2
  obtain ⟨b, hb⟩ := Nat.chineseRemainderOfFinset a id L (fun ℓ hℓ => (hL ℓ hℓ).1.ne_zero)
    (fun i hi j hj hij => (Nat.coprime_primes (hL i hi).1 (hL j hj).1).mpr hij)
  obtain ⟨u, hu4, huP⟩ := Nat.chineseRemainder hodd 3 b
  have hd (ℓ : ℕ) (hℓ : ℓ ∈ L) : ℓ ∣ P := Finset.dvd_prod_of_mem (fun n => n) hℓ
  have hu (ℓ : ℕ) (hℓ : ℓ ∈ L) : u ≡ a ℓ [MOD ℓ] :=
    (huP.of_dvd (hd ℓ hℓ)).trans (hb ℓ hℓ)
  have hunit : Nat.Coprime u (4 * P) := by
    refine Nat.coprime_mul_iff_right.mpr ⟨?_, Nat.coprime_prod_right_iff.mpr ?_⟩
    · rw [Nat.coprime_iff_gcd_eq_one, hu4.gcd_eq]
      decide
    · intro ℓ hℓ
      rw [Nat.coprime_comm, (hL ℓ hℓ).1.coprime_iff_not_dvd, (hu ℓ hℓ).dvd_iff dvd_rfl]
      intro hdiv
      apply ha ℓ hℓ
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr hdiv, neg_zero]
      exact IsSquare.zero
  obtain ⟨s, hsN, hs, hsu⟩ := Nat.forall_exists_prime_gt_and_modEq N
    (mul_ne_zero (by decide) hP) hunit
  refine ⟨s, hs, hsN, (hsu.of_dvd (dvd_mul_right _ _)).trans hu4, ?_⟩
  intro ℓ hℓ
  have hsℓ := (hsu.of_dvd ((hd ℓ hℓ).trans (dvd_mul_left _ _))).trans (hu ℓ hℓ)
  rw [Int.cast_neg, Int.cast_natCast, (ZMod.natCast_eq_natCast_iff _ _ _).mpr hsℓ]
  exact ha ℓ hℓ

end GaloisBaseChange
