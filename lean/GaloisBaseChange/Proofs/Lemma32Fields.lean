-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GaloisBaseChange.Proofs.Symmetric
public import Mathlib.FieldTheory.Galois.GaloisClosure

/-!
# Lemma 3.2 for finite Galois extensions

The argument takes place inside the finite compositum of the three fields.
Restriction to the small extension has the same image before and after adjoining
the symmetric extension. Pulling back the two images recovers the desired
intersection by the Galois correspondence.
-/

public section
namespace GaloisBaseChange
open IntermediateField

/-- If the sign field of the symmetric extension lies in M and the degree of R
is less than the order of the alternating group, adjoining K to M leaves its
intersection with R unchanged. -/
theorem lemma_3_2_fields_proved {Ω : Type*} [Field Ω] [Algebra ℚ Ω]
    (K M R : IntermediateField ℚ Ω)
    [FiniteDimensional ℚ K] [FiniteDimensional ℚ M] [FiniteDimensional ℚ R]
    [IsGalois ℚ K] [IsGalois ℚ M] [IsGalois ℚ R]
    {α : Type*} [Fintype α] [DecidableEq α] (hα : 5 ≤ Fintype.card α)
    (e : (K ≃ₐ[ℚ] K) ≃* Equiv.Perm α)
    (hS : IntermediateField.lift
      (IntermediateField.fixedField ((alternatingGroup α).comap e.toMonoidHom)) ≤ M)
    (hR : Module.finrank ℚ R < Nat.card (alternatingGroup α)) :
    R ⊓ (M ⊔ K) = R ⊓ M := by
  let L := M ⊔ K ⊔ R
  have hKL : K ≤ L := le_sup_of_le_left le_sup_right
  have hML : M ≤ L := le_sup_of_le_left le_sup_left
  have hRL : R ≤ L := le_sup_right
  let : Algebra K L := (inclusion hKL).toAlgebra
  let : Algebra M L := (inclusion hML).toAlgebra
  let : Algebra R L := (inclusion hRL).toAlgebra
  let f : (L ≃ₐ[ℚ] L) →* Equiv.Perm α :=
    e.toMonoidHom.comp (AlgEquiv.restrictNormalHom K)
  let g : (L ≃ₐ[ℚ] L) →* (R ≃ₐ[ℚ] R) := AlgEquiv.restrictNormalHom R
  let A := (restrict hML).fixingSubgroup
  have hf : Function.Surjective f := e.surjective.comp (AlgEquiv.restrictNormalHom_surjective L)
  have hA : A.Normal := by
    change (IsScalarTower.toAlgHom ℚ M L).fieldRange.fixingSubgroup.Normal
    rw [← AlgEquiv.ker_restrictNormalHom]
    infer_instance
  -- Every element fixing M restricts to an even permutation on K.
  have hsign : A.map f ≤ alternatingGroup α := by
    let S := fixedField ((alternatingGroup α).comap e.toMonoidHom)
    have hle : S.map (IsScalarTower.toAlgHom ℚ K L) ≤ restrict hML := by
      rintro _ ⟨x, hx, rfl⟩
      apply (mem_restrict hML _).mpr
      exact hS ((mem_lift x).mpr hx)
    have hfix := fixingSubgroup_le hle
    rw [IntermediateField.map_fixingSubgroup, show S.fixingSubgroup = _ from
      fixingSubgroup_fixedField ((alternatingGroup α).comap e.toMonoidHom)] at hfix
    exact Subgroup.map_le_iff_le_comap.mpr hfix
  have hsize : Nat.card (R ≃ₐ[ℚ] R) < Nat.card (alternatingGroup α) := by
    rw [IsGalois.card_aut_eq_finrank]
    exact hR
  have hmap := lemma_3_2_group_form_proved hα f hf g hsize A hA hsign
  -- Pull the equality of images back along restriction to R.
  have heq := congrArg (Subgroup.comap g) hmap
  have hk : f.ker = (restrict hKL).fixingSubgroup := by
    unfold f
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, AlgEquiv.ker_restrictNormalHom]
    rfl
  have hr : g.ker = (restrict hRL).fixingSubgroup := AlgEquiv.ker_restrictNormalHom R
  rw [Subgroup.comap_map_eq, Subgroup.comap_map_eq, hk, hr] at heq
  have hinter : (restrict hML ⊔ restrict hKL) ⊓ restrict hRL =
      restrict hML ⊓ restrict hRL := by
    apply IsGalois.intermediateFieldEquivSubgroup.injective
    rw [OrderIso.map_inf, OrderIso.map_inf, OrderIso.map_sup]
    exact heq
  have result := congrArg (fun E : IntermediateField ℚ L => lift E) hinter
  simpa only [lift_inf, lift_sup, lift_restrict, inf_comm] using result

end GaloisBaseChange
