-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GaloisBaseChange.Defs.Core
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.GroupTheory.Nilpotent

/-!
# Sylow fixed fields and preservation of relative images
-/

public section
namespace GaloisBaseChange
open Equiv Polynomial

theorem sec3_2_sylow_index_odd_proved (a : ℕ) (H : Sylow 2 (Perm (Fin a))) :
    Odd (H : Subgroup (Perm (Fin a))).index := by
  exact Nat.not_even_iff_odd.mp fun h => H.not_dvd_index h.two_dvd

theorem sec3_2_sylow_core_trivial_proved (a : ℕ) (ha : 5 ≤ a) (H : Sylow 2 (Perm (Fin a))) :
    (H : Subgroup (Perm (Fin a))).normalCore = ⊥ := by
  have : Nontrivial (Fin a) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  by_contra h
  have hle := Perm.alternatingGroup_le_of_normal (α := Fin a) (by simpa using ha)
    (Subgroup.nontrivial_iff_ne_bot _ |>.mpr h)
  -- The alternating group has order divisible by 3, so it cannot lie in a 2-group.
  have hthree : 3 ∣ 2 * Nat.card (alternatingGroup (Fin a)) := by
    rw [two_mul_nat_card_alternatingGroup, Nat.card_perm, Nat.card_fin]
    exact Nat.dvd_factorial (by decide) (by omega)
  have hdiv := (Nat.prime_three.dvd_mul.mp hthree).resolve_left (by decide)
  obtain ⟨n, hn⟩ := (H.isPGroup'.to_le (hle.trans (Subgroup.normalCore_le _))).exists_card_eq
  rw [hn] at hdiv
  exact (by decide : ¬ (3 : ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hdiv)

theorem sec3_2_solvable_over_B_proved (a : ℕ) (H : Sylow 2 (Perm (Fin a))) (G : Type*) [Group G]
    (f : G →* (H : Subgroup (Perm (Fin a)))) (hf : Function.Injective f) : Group.IsSolvable G := by
  have := H.isPGroup'.isNilpotent
  exact Group.isSolvable_of_isSolvable_injective hf

theorem sec3_3_normal_subgroups_perm_proved (α : Type*) [Fintype α] [DecidableEq α]
    (hα : 5 ≤ Fintype.card α) (N : Subgroup (Perm α)) (hN : N.Normal) :
    N = ⊥ ∨ N = alternatingGroup α ∨ N = ⊤ := by
  by_cases h : N = ⊥
  · exact Or.inl h
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hle := Perm.alternatingGroup_le_of_normal (by simpa using hα)
    (N.nontrivial_iff_ne_bot.mpr h)
  have hdiv : N.index ∣ 2 := by
    simpa only [alternatingGroup.index_eq_two] using Subgroup.index_dvd_of_le hle
  rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with hone | htwo
  · exact Or.inr (Or.inr (Subgroup.index_eq_one.mp hone))
  · exact Or.inr (Or.inl (Perm.eq_alternatingGroup_of_index_eq_two htwo))

theorem lemma_3_2_group_form_proved {G Q α : Type*} [Group G] [Group Q] [Finite Q]
    [Fintype α] [DecidableEq α] (hα : 5 ≤ Fintype.card α)
    (f : G →* Perm α) (hf : Function.Surjective f) (g : G →* Q)
    (hQ : Nat.card Q < Nat.card (alternatingGroup α))
    (A : Subgroup G) (hA : A.Normal) (hAf : A.map f ≤ alternatingGroup α) :
    (A ⊓ f.ker).map g = A.map g := by
  refine le_antisymm (Subgroup.map_mono inf_le_left) ?_
  by_cases h : A.map f = ⊥
  · have hle := (Subgroup.map_eq_bot_iff _).mp h
    rw [inf_eq_left.mpr hle]
  have : (A.map f).Normal := hA.map f hf
  have hAlt := Perm.alternatingGroup_le_of_normal (by simpa using hα)
    ((A.map f).nontrivial_iff_ne_bot.mpr h)
  -- If f killed the kernel of g on A, the image of f would be too small.
  have hnontriv : (A ⊓ g.ker).map f ≠ ⊥ := by
    intro hbot
    have hle := (Subgroup.map_eq_bot_iff _).mp hbot
    have hk : (g.domRestrict A).ker ≤ (f.domRestrict A).ker :=
      fun x hx => hle (show (x : G) ∈ A ⊓ g.ker from ⟨x.property, hx⟩)
    have hsize := Subgroup.index_antitone hk
    rw [Subgroup.index_ker, Subgroup.index_ker, MonoidHom.domRestrict_range,
      MonoidHom.domRestrict_range] at hsize
    exact hQ.not_ge ((Subgroup.card_le_of_le hAlt).trans
      (hsize.trans (A.map g).card_le_card_group))
  have : ((A ⊓ g.ker).map f).Normal := Subgroup.Normal.map inferInstance f hf
  have hfull := Perm.alternatingGroup_le_of_normal (by simpa using hα)
    (Subgroup.nontrivial_iff_ne_bot _ |>.mpr hnontriv)
  -- Cancel the f-component of each lift without changing its g-component.
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, ⟨hy, hyg⟩, hyf⟩ := hfull (hAf (Subgroup.mem_map_of_mem f hx))
  refine ⟨x * y⁻¹, ⟨A.mul_mem hx (A.inv_mem hy), ?_⟩, ?_⟩
  · change f (x * y⁻¹) = 1
    rw [map_mul, map_inv, hyf, mul_inv_cancel]
  · rw [map_mul, map_inv, MonoidHom.mem_ker.mp hyg, inv_one, mul_one]

end GaloisBaseChange
