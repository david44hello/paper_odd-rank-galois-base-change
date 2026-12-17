-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GaloisBaseChange.Defs.Core
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Orthonormality for the semicircle law
-/

public section
namespace GaloisBaseChange
open Polynomial Real

private theorem character_sine (n : ℕ) (θ : ℝ) :
    symChar n (2 * cos θ) * sin θ = sin (((n : ℝ) + 1) * θ) := by
  unfold symChar
  rw [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), Chebyshev.U_real_cos]
  simp

private theorem cosine_mode (n : ℤ) :
    (∫ θ in (0 : ℝ)..π, cos (n * θ)) = if n = 0 then π else 0 := by
  by_cases hn : n = 0
  · subst n
    simp
  · rw [ite_eq_right hn, intervalIntegral.integral_comp_mul_left cos (Int.cast_ne_zero.mpr hn),
      integral_cos, mul_zero, sin_zero, sin_int_mul_pi]
    simp

theorem corJ_semicircle_orthonormal_proved (m k : ℕ) :
    ∫ t in (-2 : ℝ)..2, symChar m t * symChar k t * (Real.sqrt (4 - t ^ 2) / (2 * Real.pi)) =
      if m = k then 1 else 0 := by
  let weight (t : ℝ) := symChar m t * symChar k t * (√(4 - t ^ 2) / (2 * π))
  have hc (n : ℕ) : Continuous (symChar n) :=
    (Chebyshev.U ℝ (n : ℤ)).continuous.comp (continuous_id.div_const 2)
  have hw : Continuous weight :=
    ((hc m).mul (hc k)).mul ((continuous_const.sub (continuous_id.pow 2)).sqrt.div_const _)
  -- The Jacobian supplies the second sine. No division by sin θ is needed.
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π)
    (f := fun θ => 2 * cos θ) (f' := fun θ => 2 * -sin θ)
    (fun θ _ => (hasDerivAt_cos θ).const_mul 2) (by fun_prop) hw
  simp only [Function.comp_apply, cos_zero, cos_pi, mul_one, mul_neg] at hsub
  change (∫ t in (-2 : ℝ)..2, weight t) = _
  rw [intervalIntegral.integral_symm, ← hsub]
  let diff : ℤ := (m : ℤ) - k
  let total : ℤ := (m : ℤ) + k + 2
  have heq : (∫ θ in (0 : ℝ)..π, -(weight (2 * cos θ) * (2 * sin θ))) =
      ∫ θ in (0 : ℝ)..π, (-1 / π) * (cos (diff * θ) - cos (total * θ)) := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le pi_pos.le] at hθ
    have hs : √(4 - (2 * cos θ) ^ 2) = 2 * sin θ := by
      rw [show 4 - (2 * cos θ) ^ 2 = (2 * sin θ) ^ 2 by
        nlinarith [sin_sq_add_cos_sq θ], sqrt_sq (mul_nonneg (by norm_num) (sin_nonneg_of_mem_Icc hθ))]
    have hd : (diff : ℝ) * θ = ((m : ℝ) + 1) * θ - ((k : ℝ) + 1) * θ := by
      simp [diff]; ring
    have ht : (total : ℝ) * θ = ((m : ℝ) + 1) * θ + ((k : ℝ) + 1) * θ := by
      simp [total]; ring
    unfold weight
    rw [hs, hd, ht, cos_sub, cos_add, ← character_sine m θ, ← character_sine k θ]
    ring
  have ht : total ≠ 0 := by unfold total; omega
  rw [heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    cosine_mode diff, cosine_mode total, ite_eq_right ht]
  by_cases hmk : m = k
  · rw [ite_eq_left hmk, ite_eq_left (show diff = 0 by unfold diff; omega)]
    rw [sub_zero]
    field_simp
  · rw [ite_eq_right hmk, ite_eq_right (show diff ≠ 0 by unfold diff; omega)]
    simp

end GaloisBaseChange
