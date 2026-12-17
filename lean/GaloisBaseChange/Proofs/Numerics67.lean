-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import GaloisBaseChange.Defs.Core
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
@[expose] public section
namespace GaloisBaseChange
open Equiv Polynomial

/-! ## Lemma 6.1 -/

/-- `(p - 1) * ∑_{i<f} p^i = p^f - 1` in `ℕ`. -/
theorem geom_nat_aux (p f : ℕ) (hp : 1 ≤ p) :
    (p - 1) * ∑ i ∈ Finset.range f, p ^ i = p ^ f - 1 := by
  have key := geom_sum_mul_add (p - 1) f
  rw [Nat.sub_add_cancel hp] at key
  rw [mul_comm]
  omega

theorem lemma_6_1_exponent_bound_proved (p C f : ℕ) (hp : 1 ≤ p) (h : Fin f → ℕ)
    (hh : ∀ j, h j ≤ C) :
    (p - 1) * ∑ j, h j * p ^ (j : ℕ) ≤ C * (p ^ f - 1) := by
  have hgeom : (p - 1) * ∑ j : Fin f, p ^ (j : ℕ) = p ^ f - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => p ^ i) f]
    exact geom_nat_aux p f hp
  calc (p - 1) * ∑ j, h j * p ^ (j : ℕ) ≤ (p - 1) * ∑ j : Fin f, C * p ^ (j : ℕ) := by
        apply Nat.mul_le_mul_left
        apply Finset.sum_le_sum
        intro j _
        exact Nat.mul_le_mul_right _ (hh j)
    _ = C * ((p - 1) * ∑ j : Fin f, p ^ (j : ℕ)) := by rw [← Finset.mul_sum]; ring
    _ = C * (p ^ f - 1) := by rw [hgeom]

/-- Peel off the lowest digit of a base-`p` expansion. -/
theorem sum_succ_aux (p f : ℕ) (g : Fin (f + 1) → ℕ) :
    ∑ j, g j * p ^ (j : ℕ) = g 0 + p * ∑ j : Fin f, g j.succ * p ^ (j : ℕ) := by
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro j _
    rw [Fin.val_succ, pow_succ]
    ring

theorem digits_aux (p C : ℕ) (hCp : C < p) : ∀ (f : ℕ) (h h' : Fin f → ℕ),
    (∀ j, h j ≤ C) → (∀ j, h' j ≤ C) →
    ∑ j, h j * p ^ (j : ℕ) = ∑ j, h' j * p ^ (j : ℕ) → h = h'
  | 0, _, _, _, _, _ => funext (fun j => j.elim0)
  | f + 1, h, h', hh, hh', he => by
    rw [sum_succ_aux p f h, sum_succ_aux p f h'] at he
    have h0 : h 0 = h' 0 := by
      have hmod := congrArg (· % p) he
      simp only [Nat.add_mul_mod_self_left] at hmod
      rwa [Nat.mod_eq_of_lt (lt_of_le_of_lt (hh 0) hCp),
        Nat.mod_eq_of_lt (lt_of_le_of_lt (hh' 0) hCp)] at hmod
    have htail : (fun j : Fin f => h j.succ) = (fun j => h' j.succ) := by
      apply digits_aux p C hCp f
      · intro j; exact hh _
      · intro j; exact hh' _
      · rw [h0] at he
        have hp : 0 < p := by omega
        exact Nat.eq_of_mul_eq_mul_left hp (by omega)
    funext j
    refine Fin.cases h0 (fun k => ?_) j
    exact congrFun htail k

theorem lemma_6_1_digits_distinct_proved (p C f : ℕ) (hCp : C < p) (h h' : Fin f → ℕ)
    (hh : ∀ j, h j ≤ C) (hh' : ∀ j, h' j ≤ C)
    (he : ∑ j, h j * p ^ (j : ℕ) = ∑ j, h' j * p ^ (j : ℕ)) : h = h' :=
  digits_aux p C hCp f h h' hh hh' he

/-- The order bound in abstract form: `|E - E'| ≤ C N / P` and `E ≠ E'` give
`P ≤ C · ord(E - E' mod N)`. -/
theorem ratio_order_aux (P N C E E' : ℕ) (hN : 0 < N) (hne : E ≠ E')
    (hE : P * E ≤ C * N) (hE' : P * E' ≤ C * N) :
    P ≤ C * addOrderOf ((((E : ℤ) - (E' : ℤ)) : ℤ) : ZMod N) := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨D, hD⟩ : ∃ D : ℤ, D = (E : ℤ) - (E' : ℤ) := ⟨_, rfl⟩
  rw [← hD]
  have hD0 : D ≠ 0 := by rw [hD]; omega
  obtain ⟨o, ho⟩ : ∃ o, o = addOrderOf (D : ZMod N) := ⟨_, rfl⟩
  rw [← ho]
  have hopos : 0 < o := by rw [ho]; exact addOrderOf_pos (D : ZMod N)
  have hdvd : (N : ℤ) ∣ (o : ℤ) * D := by
    have h0 := addOrderOf_nsmul_eq_zero (D : ZMod N)
    rw [← ho, nsmul_eq_mul] at h0
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact h0
  have hNle : (N : ℤ) ≤ (o : ℤ) * |D| := by
    have h1 : (N : ℤ) ∣ |(o : ℤ) * D| := (dvd_abs _ _).mpr hdvd
    have h2 : 0 < |(o : ℤ) * D| :=
      abs_pos.mpr (mul_ne_zero (by exact_mod_cast hopos.ne') hD0)
    have h3 := Int.le_of_dvd h2 h1
    rwa [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ o)] at h3
  have hE1 : (P : ℤ) * E ≤ C * N := by exact_mod_cast hE
  have hE2 : (P : ℤ) * E' ≤ C * N := by exact_mod_cast hE'
  have hPE : (0 : ℤ) ≤ P * E := by positivity
  have hPE' : (0 : ℤ) ≤ P * E' := by positivity
  have hPD : (P : ℤ) * |D| ≤ C * N := by
    rcases abs_cases D with ⟨habs, _⟩ | ⟨habs, _⟩ <;> rw [habs, hD] <;> nlinarith
  have hDpos : 0 < |D| := abs_pos.mpr hD0
  have hC0 : (0 : ℤ) ≤ C := by positivity
  have hmul : (P : ℤ) * |D| ≤ ((C : ℤ) * o) * |D| := by nlinarith
  have hfin : (P : ℤ) ≤ (C : ℤ) * o := le_of_mul_le_mul_right hmul hDpos
  exact_mod_cast hfin

theorem lemma_6_1_ratio_order_proved (p C f : ℕ) (hC : 1 ≤ C) (hCp : C < p - 1) (h h' : Fin f → ℕ)
    (hh : ∀ j, h j ≤ C) (hh' : ∀ j, h' j ≤ C) (hne : h ≠ h') :
    p - 1 ≤ C * addOrderOf
      ((((∑ j, h j * p ^ (j : ℕ) : ℕ) : ℤ) - ((∑ j, h' j * p ^ (j : ℕ) : ℕ) : ℤ) : ℤ) :
        ZMod (p ^ f - 1)) := by
  have hf : f ≠ 0 := by
    rintro rfl
    exact hne (funext fun j => j.elim0)
  have hN : 1 < p ^ f := Nat.one_lt_pow hf (by omega)
  have hED : ∑ j, h j * p ^ (j : ℕ) ≠ ∑ j, h' j * p ^ (j : ℕ) := fun heq =>
    hne (lemma_6_1_digits_distinct_proved p C f (by omega) h h' hh hh' heq)
  exact ratio_order_aux (p - 1) (p ^ f - 1) C _ _ (by omega) hED
    (lemma_6_1_exponent_bound_proved p C f (by omega) h hh)
    (lemma_6_1_exponent_bound_proved p C f (by omega) h' hh')

/-! ## §6.2 and §6.3 -/

theorem sec6_2_order_after_restriction_proved {G : Type*} [Group G] (g : G) (e : ℕ) (he : 0 < e) :
    orderOf g ≤ e * orderOf (g ^ e) := by
  rw [orderOf_pow' g he.ne']
  have hd : Nat.gcd (orderOf g) e ∣ orderOf g := Nat.gcd_dvd_left _ _
  have hle : Nat.gcd (orderOf g) e ≤ e := Nat.gcd_le_right _ he
  calc orderOf g = Nat.gcd (orderOf g) e * (orderOf g / Nat.gcd (orderOf g) e) :=
        (Nat.mul_div_cancel' hd).symm
    _ ≤ e * (orderOf g / Nat.gcd (orderOf g) e) := Nat.mul_le_mul_right _ hle

theorem sec6_2_order_exceeds_rank_aux (n C e p o o' : ℕ) (hC : 0 < C) (he : 0 < e)
    (h1 : p - 1 ≤ C * o) (h2 : o ≤ e * o') (h3 : n * C * e < p - 1) : n < o' := by
  by_contra hcon
  push Not at hcon
  have ha : C * o ≤ C * (e * o') := Nat.mul_le_mul_left _ h2
  have hb : C * (e * o') ≤ C * (e * n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcon)
  have hc : n * C * e = C * (e * n) := by ring
  omega

theorem sec6_2_test_consequences_proved (e n : ℕ) (h : Nat.gcd e (2 * n.factorial) = 1) :
    Odd e ∧ ∀ d, 1 ≤ d → d ≤ n → Nat.Coprime e d := by
  have hcop : Nat.Coprime e (2 * n.factorial) := h
  refine ⟨?_, ?_⟩
  · rcases Nat.even_or_odd e with heven | hodd
    · exfalso
      have h2e : 2 ∣ e := heven.two_dvd
      have h2f : 2 ∣ 2 * n.factorial := dvd_mul_right 2 _
      have := Nat.dvd_gcd h2e h2f
      rw [h] at this
      omega
    · exact hodd
  · intro d hd1 hdn
    apply Nat.Coprime.coprime_dvd_right _ hcop
    exact Dvd.dvd.mul_left (Nat.dvd_factorial hd1 hdn) 2

theorem sec6_3_twist_trivial_proved {G : Type*} [Group G] (χ : G) (e d : ℕ) (he : χ ^ e = 1)
    (hd : χ ^ d = 1) (hed : Nat.Coprime e d) : χ = 1 := by
  have h1 : orderOf χ ∣ Nat.gcd e d :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one he) (orderOf_dvd_of_pow_eq_one hd)
  rw [hed] at h1
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h1)

/-! ## §7.1 -/

theorem sec7_1_trace_abs_one_proved (a b : ℕ) (hodd : Odd (a + b)) (h : |(a : ℤ) - b| ≤ 1) :
    |(a : ℤ) - b| = 1 := by
  obtain ⟨k, hk⟩ := hodd
  rw [abs_le] at h
  rcases abs_cases ((a : ℤ) - b) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> omega

theorem sec7_1_multiplicity_one_proved (m : ℕ) (t : ℤ) (hm : (m : ℤ) ∣ t) (ht : t = 1 ∨ t = -1) :
    m = 1 := by
  have h1 : (m : ℤ) ∣ 1 := by
    rcases ht with rfl | rfl
    · exact hm
    · exact dvd_neg.mp hm
  have h2 := Int.eq_one_of_dvd_one (Int.natCast_nonneg m) h1
  exact_mod_cast h2

theorem sec7_1_constituent_dims_odd_proved (n r d : ℕ) (h : n = r * d) (hn : Odd n) : Odd d := by
  rw [h] at hn
  exact (Nat.odd_mul.mp hn).2

theorem sec7_1_middle_weight_proved (S : Finset ℤ) (w : ℤ) (hS : ∀ x ∈ S, w - x ∈ S)
    (hodd : Odd S.card) : ∃ x ∈ S, 2 * x = w := by
  by_contra hne
  push Not at hne
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun x => 2 * x < w)
  have hbij : (S.filter (fun x => 2 * x < w)).card =
      (S.filter (fun x => ¬ 2 * x < w)).card := by
    apply Finset.card_nbij' (fun x => w - x) (fun x => w - x)
    · intro x hx
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx ⊢
      exact ⟨hS x hx.1, by omega⟩
    · intro x hx
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx ⊢
      have := hne x hx.1
      exact ⟨hS x hx.1, by omega⟩
    · intro x _
      simp
    · intro x _
      simp
  rw [← hsplit, ← hbij] at hodd
  obtain ⟨k, hk⟩ := hodd
  omega

theorem sec7_1_single_constituent_proved {ι : Type*} (I : Finset ι) (S : ι → Finset ℤ) (w : ℤ)
    (hsym : ∀ i ∈ I, ∀ x ∈ S i, w - x ∈ S i) (hodd : ∀ i ∈ I, Odd (S i).card)
    (hdisj : (I : Set ι).PairwiseDisjoint S) : I.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro i hi j hj
  by_contra hij
  obtain ⟨x, hx, hx2⟩ := sec7_1_middle_weight_proved (S i) w (hsym i hi) (hodd i hi)
  obtain ⟨y, hy, hy2⟩ := sec7_1_middle_weight_proved (S j) w (hsym j hj) (hodd j hj)
  have hxy : x = y := by omega
  have hd : Disjoint (S i) (S j) := hdisj (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj) hij
  rw [hxy] at hx
  exact Finset.disjoint_left.mp hd hx hy

theorem sec7_1_block_cycle_shift_aux {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T D : Module.End K V) (hD : Function.Injective D) (ζ : K)
    (hTD : T * D = ζ • (D * T)) (μ : K) (hμ : T.HasEigenvalue μ) :
    T.HasEigenvalue (ζ * μ) := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hTv : T v = μ • v := Module.End.mem_eigenspace_iff.mp hv.1
  have hDv : D v ≠ 0 := by
    intro h0
    apply hv.2
    apply hD
    rw [h0, map_zero]
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := D v)
  refine ⟨?_, hDv⟩
  rw [Module.End.mem_eigenspace_iff]
  have happ := LinearMap.congr_fun hTD v
  simp only [Module.End.mul_apply, LinearMap.smul_apply] at happ
  rw [happ, hTv, map_smul, smul_smul]

theorem sec7_1_no_quadratic_self_twist_proved {G : Type*} [Group G] (χ : G) (n : ℕ) (h2 : χ ^ 2 = 1)
    (hn : χ ^ n = 1) (hodd : Odd n) : χ = 1 := by
  obtain ⟨k, rfl⟩ := hodd
  rw [pow_succ, pow_mul, h2, one_pow, one_mul] at hn
  exact hn

/-! ## §7.2 -/

theorem sec7_2_two_part_degree_proved (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) :
    2 ^ P.card ∣ ∏ p ∈ P, 2 ^ padicValNat 2 (p - 1) := by
  rw [← Finset.prod_const]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  obtain ⟨hprime, hne2⟩ := hP p hp
  obtain ⟨k, hk⟩ := hprime.odd_of_ne_two hne2
  have h3 : 3 ≤ p := by have := hprime.two_le; omega
  have hdvd : 2 ∣ p - 1 := ⟨k, by omega⟩
  have hv : 1 ≤ padicValNat 2 (p - 1) := one_le_padicValNat_of_dvd (by omega) hdvd
  exact dvd_pow_self 2 (by omega)

theorem sec7_2_part2_degree_argument_proved (b dC dZE dX : ℕ) (h1 : 2 ^ (b + 1) ∣ dC)
    (h2 : dC ∣ dZE) (h3 : dZE ∣ dX) (h4 : ¬ 2 ^ (b + 1) ∣ dX) : False :=
  h4 (h1.trans (h2.trans h3))

/-- §6.2: both the bound `p - 1 ≤ C * e * o'` and the strict gap `n < o'`. -/
theorem sec6_2_order_exceeds_rank_proved (n C e p o o' : ℕ) (hC : 0 < C) (he : 0 < e)
    (h1 : p - 1 ≤ C * o) (h2 : o ≤ e * o') (h3 : n * C * e < p - 1) :
    p - 1 ≤ C * e * o' ∧ n < o' := by
  refine ⟨?_, sec6_2_order_exceeds_rank_aux n C e p o o' hC he h1 h2 h3⟩
  calc p - 1 ≤ C * o := h1
    _ ≤ C * (e * o') := Nat.mul_le_mul_left _ h2
    _ = C * e * o' := by ring

/-- §7.1: the partner eigenvalue `ζ μ`, with `ζ μ / μ = ζ` of exact order `a`. -/
theorem sec7_1_block_cycle_eigenvalues_proved {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T D : Module.End K V) (hD : Function.Injective D) (ζ : K) (a : ℕ)
    (hζ : IsPrimitiveRoot ζ a) (hTD : T * D = ζ • (D * T)) (μ : K) (hμ0 : μ ≠ 0)
    (hμ : T.HasEigenvalue μ) :
    ∃ ν, T.HasEigenvalue ν ∧ orderOf (ν / μ) = a := by
  refine ⟨ζ * μ, sec7_1_block_cycle_shift_aux T D hD ζ hTD μ hμ, ?_⟩
  rw [mul_div_assoc, div_self hμ0, mul_one]
  exact hζ.eq_orderOf.symm

end GaloisBaseChange
