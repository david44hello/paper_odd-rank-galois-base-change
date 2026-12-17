-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GaloisBaseChange.Defs.Core
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.Field.ZMod

/-!
# The two root groups and the residual image

The calculation of the two commutators works over a commutative ring. Over a field
of characteristic different from two it gives all transvections, hence the full
special linear subgroup in the restricted image.
-/

public section
namespace GaloisBaseChange
open Matrix

section Identities
private theorem inv_diagSign {R : Type*} [CommRing R] : (diagSign R)⁻¹ = diagSign R := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagSign, Matrix.mul_apply, Fin.sum_univ_two]

theorem lemma_4_1_commutator_upper_proved {R : Type*} [CommRing R] (x : R) :
    matCommutator (upperUnip x) (diagSign R) = upperUnip (2 * x) := by
  have hinv : (upperUnip x)⁻¹ = upperUnip (-x) := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upperUnip, Matrix.mul_apply, Fin.sum_univ_two]
  rw [matCommutator, hinv, inv_diagSign]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upperUnip, diagSign, Matrix.mul_apply, Fin.sum_univ_two, two_mul]

theorem lemma_4_1_commutator_lower_proved {R : Type*} [CommRing R] (x : R) :
    matCommutator (lowerUnip x) (diagSign R) = lowerUnip (2 * x) := by
  have hinv : (lowerUnip x)⁻¹ = lowerUnip (-x) := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lowerUnip, Matrix.mul_apply, Fin.sum_univ_two]
  rw [matCommutator, hinv, inv_diagSign]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lowerUnip, diagSign, Matrix.mul_apply, Fin.sum_univ_two, two_mul]

end Identities

theorem lemma_4_1_root_groups_proved (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) (y : ZMod ℓ) :
    ∃ x : ZMod ℓ, matCommutator (upperUnip x) (diagSign (ZMod ℓ)) = upperUnip y ∧
      matCommutator (lowerUnip x) (diagSign (ZMod ℓ)) = lowerUnip y := by
  have h₂ : (2 : ZMod ℓ) ≠ 0 := by
    have hlt : 2 < ℓ := lt_of_le_of_ne (Fact.out : ℓ.Prime).two_le hℓ.symm
    exact_mod_cast (show ((2 : ℕ) : ZMod ℓ) ≠ 0 by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) hlt)
  refine ⟨y / 2, ?_⟩
  rw [lemma_4_1_commutator_upper_proved, lemma_4_1_commutator_lower_proved, mul_div_cancel₀ y h₂]
  exact ⟨rfl, rfl⟩

/-- The group-theoretic step of Lemma 4.1. If every commutator with the specified
conjugation belongs to the subgroup, restriction to it preserves the full special
linear subgroup of the image. -/
theorem lemma_4_1_residual_image_proved {F G : Type*} [Field F] [Group G] (h₂ : (2 : F) ≠ 0)
    (ρ : G →* Matrix (Fin 2) (Fin 2) F) (H : Subgroup G) (c : G)
    (hc : ρ c = diagSign F) (hcomm : ∀ g : G, g * c * g⁻¹ * c⁻¹ ∈ H)
    (hlarge : ∀ A : Matrix (Fin 2) (Fin 2) F, A.det = 1 → ∃ g, ρ g = A)
    (A : Matrix (Fin 2) (Fin 2) F) (hA : A.det = 1) : ∃ g ∈ H, ρ g = A := by
  have hinv (g : G) : ρ g⁻¹ = (ρ g)⁻¹ :=
    (Matrix.inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm
  have lift (B : Matrix (Fin 2) (Fin 2) F) (hB : B.det = 1) :
      ∃ g ∈ H, ρ g = matCommutator B (diagSign F) := by
    obtain ⟨g, hg⟩ := hlarge B hB
    refine ⟨_, hcomm g, ?_⟩
    rw [map_mul, map_mul, map_mul, hinv, hinv, hg, hc, matCommutator]
  refine Matrix.SL2.transvection_induction
    (fun B : SpecialLinearGroup (Fin 2) F => ∃ g ∈ H, ρ g = B.val) ?_ ?_ ⟨A, hA⟩
  · intro i j hij x
    have half : 2 * (x / 2) = x := mul_div_cancel₀ x h₂
    fin_cases i
    · obtain rfl : j = 1 := by fin_cases j <;> tauto
      have result := lift (upperUnip (x / 2)) (by simp [upperUnip, Matrix.det_fin_two])
      rw [lemma_4_1_commutator_upper_proved, half] at result
      obtain ⟨g, hg, he⟩ := result
      refine ⟨g, hg, he.trans ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [upperUnip, SpecialLinearGroup.transvection_coe]
    · obtain rfl : j = 0 := by fin_cases j <;> tauto
      have result := lift (lowerUnip (x / 2)) (by simp [lowerUnip, Matrix.det_fin_two])
      rw [lemma_4_1_commutator_lower_proved, half] at result
      obtain ⟨g, hg, he⟩ := result
      refine ⟨g, hg, he.trans ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [lowerUnip, SpecialLinearGroup.transvection_coe]
  · rintro B C ⟨g, hg, hBg⟩ ⟨k, hk, hCk⟩
    exact ⟨g * k, H.mul_mem hg hk, by rw [map_mul, hBg, hCk]; rfl⟩

end GaloisBaseChange
