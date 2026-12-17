-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GaloisBaseChange.Defs.Core
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Signs, cyclic subgroups and solvable overfields
-/

public section
namespace GaloisBaseChange
open Equiv Polynomial

theorem sec9_3_sylow_has_odd_perm_proved (N : ℕ) (hN : 2 ≤ N) (H : Sylow 2 (Perm (Fin N))) :
    ∃ σ ∈ (H : Subgroup (Perm (Fin N))), Perm.sign σ = -1 := by
  have : Nontrivial (Fin N) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; exact hN)
  by_contra! h
  have hle : (H : Subgroup (Perm (Fin N))) ≤ alternatingGroup (Fin N) := by
    intro σ hσ
    exact Perm.mem_alternatingGroup.mpr ((Int.units_eq_one_or _).resolve_right (h σ hσ))
  apply H.not_dvd_index
  simpa only [alternatingGroup.index_eq_two] using Subgroup.index_dvd_of_le hle

theorem sec9_3_alternating_mul_sylow_proved (N : ℕ) (hN : 2 ≤ N) (H : Sylow 2 (Perm (Fin N)))
    (g : Perm (Fin N)) :
    ∃ a ∈ alternatingGroup (Fin N), ∃ h ∈ (H : Subgroup (Perm (Fin N))), g = a * h := by
  rcases Int.units_eq_one_or (Perm.sign g) with hg | hg
  · exact ⟨g, Perm.mem_alternatingGroup.mpr hg, 1, H.one_mem, (mul_one g).symm⟩
  obtain ⟨σ, hσ, hs⟩ := sec9_3_sylow_has_odd_perm_proved N hN H
  refine ⟨g * σ⁻¹, Perm.mem_alternatingGroup.mpr ?_, σ, hσ, (inv_mul_cancel_right g σ).symm⟩
  rw [map_mul, map_inv, hg, hs, mul_inv_cancel]

theorem sec7_2_involution_iff_even_proved {G : Type*} [Group G] [Finite G] [IsCyclic G] (t : G)
    (ht : orderOf t = 2) (H : Subgroup G) : t ∈ H ↔ Even (Nat.card H) := by
  rw [← Subgroup.zpowers_le, IsCyclic.subgroup_le_iff_card_dvd, Nat.card_zpowers,
    ht, even_iff_two_dvd]

theorem sec7_2_solvable_embedding_proved {G H S : Type*} [Group G] [Group H] [Group S] [Finite H]
    (hH : IsPGroup 2 H) (hS : Group.IsSolvable S) (f : G →* H × S) (hf : Function.Injective f) :
    Group.IsSolvable G := by
  have := hH.isNilpotent
  exact Group.isSolvable_of_isSolvable_injective hf

theorem sec10_2_block_cycle_sign_proved (d f : ℕ) :
    Perm.sign (Equiv.prodCongrLeft (fun _ : Fin d => finRotate f)) = (-1) ^ (d * (f - 1)) := by
  rw [Perm.sign_prodCongrLeft]
  simp only [sign_finRotate, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul, Nat.mul_comm (f - 1)]

end GaloisBaseChange
