-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GaloisBaseChange.Defs.Core
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section

namespace GaloisBaseChange

open Equiv Polynomial

/-! ## §8.2 -/

theorem sec8_2_hyperbolic_pairing_proved {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (m : ℕ) :
    (∀ v₁ v₂ : W × Module.Dual K W,
      hyperbolicPairing m v₂ v₁ = (-1) ^ m * hyperbolicPairing m v₁ v₂) ∧
    (∀ v₁ : W × Module.Dual K W, (∀ v₂, hyperbolicPairing m v₁ v₂ = 0) → v₁ = 0) := by
  refine ⟨fun v₁ v₂ => ?_, fun v₁ hv => ?_⟩
  · simp only [hyperbolicPairing]
    have h2 : ((-1 : K) ^ m) * (-1) ^ m = 1 := by
      rw [← mul_pow]; simp
    linear_combination (v₁.2 v₂.1) * (-h2)
  · have h1 : v₁.1 = 0 := by
      refine (Module.forall_dual_apply_eq_zero_iff K v₁.1).1 (fun φ => ?_)
      have := hv (0, φ)
      simpa [hyperbolicPairing] using this
    have h2 : v₁.2 = 0 := by
      ext y
      have := hv (y, 0)
      simpa [hyperbolicPairing] using this
    exact Prod.ext h1 h2

theorem sec8_2_rank_bound_proved (m : ℕ) (S : Finset ℕ) (hS : ∀ h ∈ S, h ≤ m) :
    S.card ≤ m + 1 := by
  have hsub : S ⊆ Finset.range (m + 1) := by
    intro h hh
    simpa [Finset.mem_range, Nat.lt_succ_iff] using hS h hh
  simpa using Finset.card_le_card hsub

theorem sec8_2_trace_bound_proved (n m m₀ : ℕ) (q : ℝ) (hq : 1 ≤ q) (hn : n ≤ m₀ + 1)
    (hm : m ≤ m₀)
    (α : Fin n → ℂ) (hα : ∀ i, ‖α i‖ = q ^ ((m : ℝ) / 2)) :
    ‖∑ i, α i‖ ≤ (m₀ + 1) * q ^ ((m₀ : ℝ) / 2) := by
  have hpow : q ^ ((m : ℝ) / 2) ≤ q ^ ((m₀ : ℝ) / 2) := by
    apply Real.rpow_le_rpow_of_exponent_le hq
    have : (m : ℝ) ≤ m₀ := by exact_mod_cast hm
    linarith
  have hpos : 0 ≤ q ^ ((m : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
  have hn' : (n : ℝ) ≤ m₀ + 1 := by exact_mod_cast hn
  calc ‖∑ i, α i‖ ≤ ∑ i, ‖α i‖ := norm_sum_le _ _
    _ = n * q ^ ((m : ℝ) / 2) := by simp [hα]
    _ ≤ (m₀ + 1) * q ^ ((m₀ : ℝ) / 2) := by
      apply mul_le_mul hn' hpow hpos (by positivity)

theorem sec8_2_exterior_square_labels_proved (a b c d w : ℤ) (hab : a < b) (hbc : b < c)
    (hcd : c < d)
    (had : a + d = w) (hbc' : b + c = w) :
    ({a + b, a + c, a + d, b + c, b + d, c + d} : Multiset ℤ) =
      {a + b, a + c, w, w, b + d, c + d} ∧
    a + b < a + c ∧ a + c < w ∧ w < b + d ∧ b + d < c + d := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [had, hbc']
  · omega
  · omega
  · omega
  · omega

theorem sec8_2_sym_power_weights_distinct_proved (a b : ℤ) (hab : a ≠ b) (k : ℕ) :
    Function.Injective (fun i : Fin (k + 1) => (i : ℤ) * a + ((k : ℤ) - i) * b) := by
  intro i j h
  simp only at h
  have h' : ((i : ℤ) - j) * (a - b) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h' with h0 | h0
  · apply Fin.ext
    have : ((i : ℕ) : ℤ) = ((j : ℕ) : ℤ) := by linarith
    exact_mod_cast this
  · exact absurd (sub_eq_zero.1 h0) hab

/-! ## §9.2 -/

/-- One descending step: if `(x-1)^(k+2) = 0` then `(x-1)^(k+1) = 0`. -/
theorem sec9_2_unipotent_step_aux {R : Type*} [Ring R] (x : R) (N k : ℕ)
    (hN : IsUnit (N : R)) (hx : x ^ N = 1) (hk : (x - 1) ^ (k + 2) = 0) :
    (x - 1) ^ (k + 1) = 0 := by
  set y := x - 1 with hy
  set S := ∑ i ∈ Finset.range N, x ^ i with hS
  set T := ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range i, x ^ j with hT
  have hyS : y * S = 0 := by
    rw [hy, hS, mul_geom_sum, hx, sub_self]
  have hSdecomp : S = (N : R) + y * T := by
    have : ∀ i ∈ Finset.range N, x ^ i = 1 + y * ∑ j ∈ Finset.range i, x ^ j := by
      intro i _
      rw [hy, mul_geom_sum]; abel
    rw [hS, Finset.sum_congr rfl this, Finset.sum_add_distrib, hT, Finset.mul_sum]
    simp
  have h1 : y ^ (k + 1) * S = 0 := by
    rw [pow_succ, mul_assoc, hyS, mul_zero]
  have h2 : y ^ (k + 1) * S = (N : R) * y ^ (k + 1) := by
    rw [hSdecomp, mul_add, ← mul_assoc, ← pow_succ, hk, zero_mul, add_zero]
    exact (Nat.cast_commute N (y ^ (k + 1))).symm.eq
  have h3 : (N : R) * y ^ (k + 1) = 0 := by rw [← h2, h1]
  exact (hN.mul_right_eq_zero).1 h3

theorem sec9_2_unipotent_finite_order_proved {R : Type*} [Ring R] (x : R) (N r : ℕ)
    (hN : IsUnit (N : R)) (hx : x ^ N = 1) (hr : (x - 1) ^ r = 0) : x = 1 := by
  have key : ∀ k : ℕ, (x - 1) ^ (k + 1) = 0 → x - 1 = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      exact ih (sec9_2_unipotent_step_aux x N k hN hx hk)
  rcases r with _ | k
  · have h01 : (1 : R) = 0 := by simpa using hr
    have : x - 1 = 0 := by rw [← mul_one (x - 1), h01, mul_zero]
    exact sub_eq_zero.1 this
  · exact sub_eq_zero.1 (key k hr)

/-- The chain is decreasing: `H (j + d) ≤ H j` whenever `j + d ≤ r`. -/
theorem sec9_2_chain_antitone_aux {G : Type*} [Group G] (r : ℕ) (H : ℕ → Subgroup G)
    (hchain : ∀ i < r, H (i + 1) ≤ H i ∧ ∀ y ∈ H i, ∀ z ∈ H (i + 1), y * z * y⁻¹ ∈ H (i + 1))
    (j d : ℕ) (hjd : j + d ≤ r) : H (j + d) ≤ H j := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : H (j + d + 1) ≤ H (j + d) := (hchain (j + d) (by omega)).1
    exact (show H (j + (d + 1)) ≤ H (j + d) by simpa [Nat.add_assoc] using h1).trans
      (ih (by omega))

theorem sec9_2_iterated_commutator_proved {G : Type*} [Group G] (V : Subgroup G)
    (hV : V.Normal)
    (r : ℕ) (H : ℕ → Subgroup G) (h0 : H 0 = ⊤)
    (hchain : ∀ i < r, H (i + 1) ≤ H i ∧ ∀ y ∈ H i, ∀ z ∈ H (i + 1), y * z * y⁻¹ ∈ H (i + 1))
    (x : G) (hx : x ∈ H r) (v : G) (hv : v ∈ V) (i : ℕ) (hi : i ≤ r) :
    (fun y => x * y * x⁻¹ * y⁻¹)^[i] v ∈ V ⊓ H i := by
  induction i with
  | zero =>
    refine ⟨hv, ?_⟩
    simp [h0]
  | succ i ih =>
    have hw := ih (by omega)
    rw [Function.iterate_succ_apply']
    set w := (fun y => x * y * x⁻¹ * y⁻¹)^[i] v
    obtain ⟨hwV, hwH⟩ := hw
    have hxi : x ∈ H (i + 1) := by
      have := sec9_2_chain_antitone_aux r H hchain (i + 1) (r - (i + 1)) (by omega)
      rw [show i + 1 + (r - (i + 1)) = r by omega] at this
      exact this hx
    refine ⟨?_, ?_⟩
    · exact V.mul_mem (hV.conj_mem w hwV x) (V.inv_mem hwV)
    · have h1 : w * x⁻¹ * w⁻¹ ∈ H (i + 1) :=
        (hchain i (by omega)).2 w hwH x⁻¹ ((H (i + 1)).inv_mem hxi)
      have h2 : x * (w * x⁻¹ * w⁻¹) ∈ H (i + 1) := (H (i + 1)).mul_mem hxi h1
      simpa [mul_assoc] using h2

/-! ## §10.3 -/

theorem sec10_3_density_bound_proved {ι : Type*} (s : Finset ι) (wt : ι → ℝ) (x : ι → ℂ)
    (n t M : ℝ) (hw : ∀ i ∈ s, 0 ≤ wt i) (hw1 : ∑ i ∈ s, wt i = 1) (hx : ∀ i ∈ s, ‖x i‖ ≤ n)
    (hM : ∑ i ∈ s, wt i * ‖x i‖ ^ 2 = M) (ht0 : 0 ≤ t) (htn : t < n) :
    (M - t ^ 2) / (n ^ 2 - t ^ 2) ≤ ∑ i ∈ s with t < ‖x i‖, wt i := by
  have hden : 0 < n ^ 2 - t ^ 2 := by nlinarith
  rw [div_le_iff₀ hden, Finset.sum_filter]
  have hpt : ∀ i ∈ s, wt i * ‖x i‖ ^ 2 ≤
      t ^ 2 * wt i + (n ^ 2 - t ^ 2) * (if t < ‖x i‖ then wt i else 0) := by
    intro i hi
    have hwi := hw i hi
    have hxi := hx i hi
    have hnx := norm_nonneg (x i)
    split_ifs with hlt
    · have : ‖x i‖ ^ 2 ≤ n ^ 2 := by nlinarith
      nlinarith
    · rw [not_lt] at hlt
      have : ‖x i‖ ^ 2 ≤ t ^ 2 := by nlinarith
      nlinarith
  have hsum := Finset.sum_le_sum hpt
  rw [hM, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw1] at hsum
  linarith

theorem sec10_3_lower_density_proved (n t : ℝ) (hn : 1 ≤ n) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (P M : ℕ → ℝ) (hP : ∀ X, (M X - t ^ 2) / (n ^ 2 - t ^ 2) ≤ P X) (hPb : ∀ X, P X ≤ 1)
    (hM : Filter.Tendsto M Filter.atTop (nhds 1)) :
    (1 - t ^ 2) / (n ^ 2 - t ^ 2) ≤ Filter.liminf P Filter.atTop := by
  have hg : Filter.Tendsto (fun X => (M X - t ^ 2) / (n ^ 2 - t ^ 2)) Filter.atTop
      (nhds ((1 - t ^ 2) / (n ^ 2 - t ^ 2))) :=
    (hM.sub_const (t ^ 2)).div_const (n ^ 2 - t ^ 2)
  rw [← hg.liminf_eq]
  exact Filter.liminf_le_liminf (Filter.Eventually.of_forall hP) hg.isBoundedUnder_ge
    (Filter.isCoboundedUnder_ge_of_le Filter.atTop hPb)

theorem sec10_3_sign_density_bound_proved {ι : Type*} (s : Finset ι) (wt : ι → ℝ) (x : ι → ℝ)
    (n M₁ M₂ : ℝ) (hn : 0 < n) (hw : ∀ i ∈ s, 0 ≤ wt i) (hx : ∀ i ∈ s, |x i| ≤ n)
    (h1 : ∑ i ∈ s, wt i * x i = M₁) (h2 : ∑ i ∈ s, wt i * x i ^ 2 = M₂) :
    (M₂ - n * |M₁|) / (2 * n ^ 2) ≤ ∑ i ∈ s with 0 < x i, wt i ∧
    (M₂ - n * |M₁|) / (2 * n ^ 2) ≤ ∑ i ∈ s with x i < 0, wt i := by
  have hden : 0 < 2 * n ^ 2 := by positivity
  have hM1 := neg_abs_le M₁
  have hM1' := le_abs_self M₁
  constructor
  · rw [div_le_iff₀ hden, Finset.sum_filter]
    have hpt : ∀ i ∈ s, wt i * x i ^ 2 + n * (wt i * x i) ≤
        2 * n ^ 2 * (if 0 < x i then wt i else 0) := by
      intro i hi
      have hwi := hw i hi
      obtain ⟨hlo, hhi⟩ := abs_le.1 (hx i hi)
      split_ifs with hpos
      · have : x i ^ 2 + n * x i ≤ 2 * n ^ 2 := by nlinarith
        nlinarith
      · rw [not_lt] at hpos
        have : x i ^ 2 + n * x i ≤ 0 := by nlinarith
        nlinarith
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2] at hsum
    nlinarith
  · rw [div_le_iff₀ hden, Finset.sum_filter]
    have hpt : ∀ i ∈ s, wt i * x i ^ 2 - n * (wt i * x i) ≤
        2 * n ^ 2 * (if x i < 0 then wt i else 0) := by
      intro i hi
      have hwi := hw i hi
      obtain ⟨hlo, hhi⟩ := abs_le.1 (hx i hi)
      split_ifs with hneg
      · have : x i ^ 2 - n * x i ≤ 2 * n ^ 2 := by nlinarith
        nlinarith
      · rw [not_lt] at hneg
        have : x i ^ 2 - n * x i ≤ 0 := by nlinarith
        nlinarith
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2] at hsum
    nlinarith

end GaloisBaseChange
