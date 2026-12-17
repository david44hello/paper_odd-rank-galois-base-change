-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GaloisBaseChange.Defs.Core
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

/-! Proofs of the short arithmetic rows of §§2.3, 4.1, 4.2, 5.1, 10.2 and 10.4. -/

@[expose] public section

namespace GaloisBaseChange

open Equiv Polynomial

theorem sec2_3_net_twist_proved (a b w : ℚ) :
    (a * b - 1 - w) / 2 + (1 - a * b) / 2 = -w / 2 := by
  ring

theorem sec4_1_legendre_invariants_proved {R : Type*} [CommRing R] (l : R) :
    (legendreCurve l).Δ = 16 * l ^ 2 * (1 - l) ^ 2 ∧
    (legendreCurve l).c₄ = 16 * (l ^ 2 - l + 1) := by
  constructor <;>
  simp only [legendreCurve, WeierstrassCurve.Δ, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;> ring

theorem sec4_1_valuation_one_proved (q : ℕ) [Fact q.Prime] (hq : q ≠ 2) (l : ℤ)
    (hl : padicValInt q l = 1) :
    padicValInt q (legendreCurve l).Δ = 2 ∧ ¬ (q : ℤ) ∣ (legendreCurve l).c₄ := by
  have hp : q.Prime := Fact.out
  have hl0 : l ≠ 0 := by rintro rfl; simp at hl
  have hql : (q : ℤ) ∣ l := by
    have := padicValInt_dvd_iff (p := q) 1 l
    simpa [hl] using this
  have h16 : ¬ (q : ℤ) ∣ 16 := by
    intro h
    have h' : q ∣ 2 ^ 4 := by exact_mod_cast h
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h')
    exact hq this
  have h1l : ¬ (q : ℤ) ∣ (1 - l) := by
    intro h
    have : (q : ℤ) ∣ 1 := by simpa using dvd_add h hql
    exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)
  obtain ⟨hΔ, hc⟩ := sec4_1_legendre_invariants_proved l
  have h1l0 : (1 - l) ≠ 0 := fun h => h1l (h ▸ dvd_zero _)
  refine ⟨?_, ?_⟩
  · rw [hΔ, sq, sq, padicValInt.mul (mul_ne_zero (by norm_num) (mul_ne_zero hl0 hl0))
        (mul_ne_zero h1l0 h1l0),
      padicValInt.mul (by norm_num) (mul_ne_zero hl0 hl0), padicValInt.mul hl0 hl0,
      padicValInt.mul h1l0 h1l0, padicValInt.eq_zero_of_not_dvd h16,
      padicValInt.eq_zero_of_not_dvd h1l, hl]
  · rw [hc]
    intro h
    rcases (Int.Prime.dvd_mul' hp h) with h' | h'
    · exact h16 h'
    · have h2 : (q : ℤ) ∣ l ^ 2 - l := by
        rw [show l ^ 2 - l = l * (l - 1) by ring]; exact dvd_mul_of_dvd_left hql _
      have : (q : ℤ) ∣ 1 := by
        have := dvd_sub h' h2
        simpa using this
      exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)

theorem sec4_1_node_tangents_rational_proved (q : ℕ) [Fact q.Prime] (hq : q % 4 = 1) :
    ∃ i : ZMod q, ∀ x y : ZMod q, y ^ 2 + x ^ 2 = (y - i * x) * (y + i * x) := by
  obtain ⟨i, hi⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega : q % 4 ≠ 3)
  refine ⟨i, fun x y => ?_⟩
  linear_combination (-(x ^ 2)) * hi

theorem sec4_2_pairing_numerics_proved (n q : ℕ) (hn : 2 ≤ n) (hne : Even n) (hq : q.Prime)
    (hqn : 2 * (n + 1) < q) : Odd (n - 1) ∧ ¬ q ∣ (n - 1).factorial := by
  refine ⟨Nat.Even.sub_odd (by omega) hne odd_one, ?_⟩
  rw [hq.dvd_factorial]
  omega

theorem lemma_4_2_distinct_weights_proved (q n : ℕ) (hq : q.Prime) (hqn : 2 * n < q) (i j : ℕ)
    (hi : i < n) (hj : j < n)
    (h : ((2 * (i : ℤ) - ((n : ℤ) - 1) : ℤ) : ZMod q) = ((2 * (j : ℤ) - ((n : ℤ) - 1) : ℤ) : ZMod q)) :
    i = j := by
  have h' : ((2 * (i : ℤ) - 2 * j : ℤ) : ZMod q) = 0 := by
    push_cast at h ⊢
    linear_combination h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
  have habs : |(2 * (i : ℤ) - 2 * j)| < (q : ℤ) := by
    rw [abs_lt]; constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd h' habs
  omega

theorem lemma_4_2_steps_units_proved (q n : ℕ) (hq : q.Prime) (hqn : 2 * n < q) (i : ℕ)
    (hi1 : 1 ≤ i) (hin : i ≤ n) : IsUnit ((i : ℕ) : ZMod q) := by
  have := Fact.mk hq
  rw [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff (ZMod q) q]
  intro h
  have := Nat.le_of_dvd (by omega) h
  omega

theorem lemma_4_2_interpolation_proved (q : ℕ) [Fact q.Prime] (k : Type*) [Field k]
    [Algebra (ZMod q) k] (P R : k[X]) (hP : P.natDegree < q) (hR : R.natDegree < q)
    (h : ∀ x : ZMod q, P.eval (algebraMap (ZMod q) k x) = R.eval (algebraMap (ZMod q) k x)) :
    P = R := by
  classical
  have hinj : Function.Injective (algebraMap (ZMod q) k) := (algebraMap (ZMod q) k).injective
  apply Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq
    ((Finset.univ : Finset (ZMod q)).image (algebraMap (ZMod q) k))
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]
    calc (P - R).degree ≤ max P.degree R.degree := degree_sub_le _ _
      _ < q := by
        apply max_lt
        · exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hP)
        · exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hR)
  · intro y hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
    exact h x

theorem sec5_1_values_distinct_proved {G : Type*} [Group G] (x : G) (t : ℕ) (hx : x ≠ 1)
    (ht : x ^ t = 1) (hodd : Odd t) : x ^ 2 ≠ (x ^ 2)⁻¹ := by
  intro h
  have h4 : x ^ 4 = 1 := by
    have := congrArg (· * x ^ 2) h
    simp only [inv_mul_cancel] at this
    rw [← pow_add] at this
    exact this
  have hg : Nat.gcd 4 t = 1 := by
    have : Nat.Coprime 2 t := (Nat.coprime_two_left).mpr hodd
    exact Nat.Coprime.pow_left 2 this
  apply hx
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h4) (orderOf_dvd_of_pow_eq_one ht)
  rw [hg, Nat.dvd_one, orderOf_eq_one_iff] at hd
  exact hd

theorem sec10_2_sign_identity_proved (d f : ℕ) (hf : 1 ≤ f) :
    (-1 : ℤ) ^ (d * (f - 1)) * (-1) ^ (d * f) = (-1) ^ d := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [← pow_add, Nat.add_sub_cancel, show d * g + d * (g + 1) = d + 2 * (d * g) by ring,
    pow_add, pow_mul]
  simp

theorem corJ_symChar_sine_proved (m : ℕ) (θ : ℝ) :
    symChar m (2 * Real.cos θ) * Real.sin θ = Real.sin ((m + 1) * θ) := by
  unfold symChar
  rw [show 2 * Real.cos θ / 2 = Real.cos θ by ring]
  have := Polynomial.Chebyshev.U_real_cos θ (m : ℤ)
  push_cast at this
  exact this

end GaloisBaseChange
