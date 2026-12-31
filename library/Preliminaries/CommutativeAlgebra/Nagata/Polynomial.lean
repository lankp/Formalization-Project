/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Nagata/Polynomial.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Order.Star.Basic
public import Mathlib.FieldTheory.PurelyInseparable.Exponent
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Preliminaries.CommutativeAlgebra.Nagata.JapaneseCriteria

/-!
# The conditions N-1 and N-2 for polynomial rings

## Main results

* `Polynomial.isN1_and_isJapaneseRing`: for a domain `R`, `R[x]` is N-1 if `R` is, and N-2 if `R` is
  N-2 and Noetherian.

## References

* [Stacks Project, Tag 032K](https://stacks.math.columbia.edu/tag/032K)
* [Stacks Project, Tag 032M](https://stacks.math.columbia.edu/tag/032M)
* [Stacks Project, Tag 032N](https://stacks.math.columbia.edu/tag/032N)
* [Stacks Project, Tag 032O](https://stacks.math.columbia.edu/tag/032O)
-/

@[expose] public section

universe u

open Polynomial

namespace DCAG.Nagata.PolynomialAscent

section IntegralClosure

variable (A : Type*) (B : Type*) (L : Type*) [CommRing A] [CommRing B] [Field L]
    [Algebra A B] [Algebra A L] [Algebra B L] [IsScalarTower A B L]
    [IsIntegrallyClosed B] [IsFractionRing B L] [Module.Finite A B]

include B in
/-- If an integrally closed ring that is finite over `A` has field of fractions `L`, then the
integral closure of `A` in `L` is finite over `A`. -/
private theorem module_finite_integralClosure_of_isIntegrallyClosed :
    Module.Finite A (integralClosure A L) := by
  have h1 : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  have h2 : IsIntegrallyClosedIn B L := (isIntegrallyClosed_iff_isIntegrallyClosedIn L).1 ‹_›
  have h3 : IsIntegralClosure B A L := IsIntegralClosure.of_isIntegrallyClosedIn
  exact Module.Finite.equiv (IsIntegralClosure.equiv A B L (integralClosure A L)).toLinearEquiv

/-- Let `A` be a subring of a field `Ω`, and let the domain `C` be integral over `A` with a map to
`Ω` over `A`. Then `C → Ω` is injective. -/
private theorem injective_algebraMap_of_isIntegral {A C Ω : Type*} [CommRing A] [CommRing C]
    [IsDomain C] [Field Ω] [Algebra A C] [Algebra A Ω] [Algebra C Ω] [IsScalarTower A C Ω]
    [Algebra.IsIntegral A C] (hA : Function.Injective (algebraMap A Ω)) :
    Function.Injective (algebraMap C Ω) := by
  have := (algebraMap A Ω).domain_nontrivial
  rw [RingHom.injective_iff_ker_eq_bot] at hA ⊢
  refine Ideal.eq_bot_of_under_eq_bot (R := A) ?_
  rwa [Ideal.under, RingHom.comap_ker, ← IsScalarTower.algebraMap_eq]

end IntegralClosure

section Expand

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]

/-- If `S` is finite over `R` and `q ≠ 0`, then `S[X]` is finite over `R[X]` along `X ↦ X ^ q`. -/
private theorem module_finite_polynomial_of_expand [Module.Finite R S] (q : ℕ) (hq : q ≠ 0)
    [Algebra R[X] S[X]]
    (halg : (algebraMap R[X] S[X])
      = (Polynomial.expand S q).toRingHom.comp (Polynomial.mapRingHom (algebraMap R S))) :
    Module.Finite R[X] S[X] := by
  have hC (r : R) : algebraMap R[X] S[X] (C r) = C (algebraMap R S r) := by
    simp [halg, Polynomial.expand_C]
  have : IsScalarTower R R[X] S[X] := IsScalarTower.of_algebraMap_eq fun r ↦ (hC r).symm
  have : Algebra.FiniteType R S := Module.Finite.finiteType S
  have : Algebra.FiniteType R[X] S[X] :=
    Algebra.FiniteType.of_restrictScalars_finiteType R R[X] S[X]
  have hCint (s : S) : IsIntegral R[X] (C s : S[X]) := by
    obtain ⟨P, hPm, hP⟩ := IsIntegral.of_finite R s
    refine ⟨P.map (C : R →+* R[X]), hPm.map _, ?_⟩
    rw [eval₂_map, show (algebraMap R[X] S[X]).comp C = (C : S →+* S[X]).comp (algebraMap R S) from
      RingHom.ext hC, ← Polynomial.hom_eval₂, hP, map_zero]
  have hXint : IsIntegral R[X] (X : S[X]) :=
    ⟨X ^ q - C X, monic_X_pow_sub_C _ hq, by simp [halg, Polynomial.expand_X]⟩
  have : Algebra.IsIntegral R[X] S[X] := ⟨fun f ↦ by
    induction f using Polynomial.induction_on' with
    | add f g hf hg => exact hf.add hg
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      exact (hCint a).mul (hXint.pow n)⟩
  exact Algebra.IsIntegral.finite

variable {R S} in
/-- Let `R[X] → S[X]` be the map over `R → S` with `X ↦ X ^ q`. If `S[X] → Ω` maps `X` to a `q`-th
root of the image of `X ∈ R[X]`, then it is a map over `R[X]`. -/
private theorem isScalarTower_of_expand {Ω : Type*} [CommRing Ω] [Algebra R Ω] [Algebra S Ω]
    [IsScalarTower R S Ω] [Algebra R[X] Ω] [IsScalarTower R R[X] Ω] [Algebra R[X] S[X]]
    [Algebra S[X] Ω] (q : ℕ) {y : Ω} (hy : y ^ q = algebraMap R[X] Ω X)
    (halg : (algebraMap R[X] S[X])
      = (Polynomial.expand S q).toRingHom.comp (Polynomial.mapRingHom (algebraMap R S)))
    (hΩ : algebraMap S[X] Ω = Polynomial.eval₂RingHom (algebraMap S Ω) y) :
    IsScalarTower R[X] S[X] Ω := by
  refine .of_algebraMap_eq' (Polynomial.ringHom_ext (fun r ↦ ?_) ?_)
  · have h : algebraMap R[X] Ω (C r) = algebraMap R Ω r :=
      (IsScalarTower.algebraMap_apply R R[X] Ω r).symm
    simp [halg, hΩ, h, ← IsScalarTower.algebraMap_apply R S Ω]
  · simp [halg, hΩ, hy]

end Expand

section Reduction

/-- Let `C` be an integrally closed domain, finite over a Noetherian subring `A` of the field `Ω`,
with a map to `Ω` over `A`. Let `L` be a field over `A` with a map to `Ω` whose image lies in the
subfield generated by the image of `C`. Then the integral closure of `A` in `L` is finite. -/
private theorem module_finite_integralClosure_of_mem_closure
    {A C Ω L : Type*} [CommRing A] [IsNoetherianRing A]
    [CommRing C] [IsDomain C] [IsIntegrallyClosed C] [Algebra A C] [Module.Finite A C]
    [Field Ω] [Algebra A Ω] [Algebra C Ω] [IsScalarTower A C Ω]
    (hA : Function.Injective (algebraMap A Ω))
    [Field L] [Algebra A L] [Algebra L Ω] [IsScalarTower A L Ω]
    (hL : ∀ α : L, algebraMap L Ω α ∈ Subfield.closure (Set.range (algebraMap C Ω))) :
    Module.Finite A (integralClosure A L) := by
  have : Algebra.IsIntegral A C := Algebra.IsIntegral.of_finite A C
  have hC := injective_algebraMap_of_isIntegral (C := C) hA
  have : FaithfulSMul C Ω := (faithfulSMul_iff_algebraMap_injective C Ω).2 hC
  let : Algebra (FractionRing C) Ω := FractionRing.liftAlgebra C Ω
  have : IsScalarTower C (FractionRing C) Ω := FractionRing.isScalarTower_liftAlgebra C Ω
  have hle : Subfield.closure (Set.range (algebraMap C Ω)) ≤
      (algebraMap (FractionRing C) Ω).fieldRange := by
    rw [Subfield.closure_le]
    rintro _ ⟨c, rfl⟩
    exact ⟨algebraMap C _ c, (IsScalarTower.algebraMap_apply C (FractionRing C) Ω c).symm⟩
  have hmem (z : integralClosure A L) :
      algebraMap L Ω z ∈ LinearMap.range (IsScalarTower.toAlgHom A C Ω).toLinearMap := by
    obtain ⟨β, hβ⟩ := hle (hL z)
    have hz : IsIntegral C (algebraMap (FractionRing C) Ω β) :=
      hβ ▸ (z.2.map (IsScalarTower.toAlgHom A L Ω)).tower_top
    obtain ⟨c, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_algebraMap_iff.mp hz)
    exact ⟨c, (IsScalarTower.algebraMap_apply C (FractionRing C) Ω c).trans hβ⟩
  exact Module.Finite.of_injective
    (((IsScalarTower.toAlgHom A L Ω).toLinearMap.comp
      (integralClosure A L).val.toLinearMap).codRestrict _ hmem)
    fun a b hab ↦ Subtype.ext ((algebraMap L Ω).injective (congrArg Subtype.val hab))

/-- A subfield that contains the image of `X` and those of the coefficients of `g` contains the
image of `g`. -/
private theorem map_mem_of_coeffs {R Ω : Type*} [CommRing R] [Field Ω] (Θ : R[X] →+* Ω)
    (V : Subfield Ω) (hX : Θ X ∈ V) (g : R[X]) (hg : ∀ c ∈ g.coeffs, Θ (C c) ∈ V) : Θ g ∈ V := by
  rw [g.as_sum_support_C_mul_X_pow, map_sum]
  refine sum_mem fun i hi ↦ ?_
  rw [map_mul, map_pow]
  exact mul_mem (hg _ (Polynomial.coeff_mem_coeffs (Polynomial.mem_support_iff.mp hi)))
    (pow_mem hX i)

/-- A subfield of `Ω` that contains the image of `F` and the images of a set of generators of the
`F`-algebra `L` contains the image of `L`. -/
private theorem mem_of_adjoin_eq_top {F L Ω : Type*} [Field F] [CommRing L] [Field Ω] [Algebra F L]
    (f : L →+* Ω) (V : Subfield Ω) (hF : ∀ c : F, f (algebraMap F L c) ∈ V) {t : Set L}
    (ht : Algebra.adjoin F t = ⊤) (htV : ∀ α ∈ t, f α ∈ V) (α : L) : f α ∈ V := by
  have hle : (⊤ : Subalgebra F L) ≤
      { (V.toSubring.comap f).toSubsemiring with algebraMap_mem' := hF } :=
    ht ▸ Algebra.adjoin_le htV
  exact hle Algebra.mem_top

end Reduction

section PurelyInseparable

/-- Let `R` be an N-2 domain and `W` a finite set of elements of a field `Ω` over `Frac R`, integral
over `R`. Then `W` lies in the image of an integrally closed domain that is finite over `R`. -/
private theorem exists_isIntegrallyClosed_finite_of_isIntegral {R Ω : Type u} [CommRing R]
    [IsDomain R] (h : IsJapaneseRing R) [Field Ω] [Algebra R Ω] [Algebra (FractionRing R) Ω]
    [IsScalarTower R (FractionRing R) Ω] {W : Set Ω} (hW : W.Finite)
    (hint : ∀ z ∈ W, IsIntegral R z) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : IsDomain R') (_ : Algebra R R') (_ : Algebra R' Ω),
      IsIntegrallyClosed R' ∧ Module.Finite R R' ∧ IsScalarTower R R' Ω ∧
        W ⊆ Set.range (algebraMap R' Ω) := by
  have := hW.to_subtype
  let L' := IntermediateField.adjoin (FractionRing R) W
  have : FiniteDimensional (FractionRing R) L' :=
    IntermediateField.finiteDimensional_adjoin fun z hz ↦ (hint z hz).tower_top
  have : IsScalarTower R L' Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  refine ⟨integralClosure R L', inferInstance, inferInstance, inferInstance, inferInstance,
    integralClosure.isIntegrallyClosedOfFiniteExtension (R := R) (FractionRing R) (L := L'),
    h.finite L', IsScalarTower.of_algebraMap_eq fun _ ↦ rfl, fun z hz ↦ ?_⟩
  let w : L' := ⟨z, IntermediateField.subset_adjoin _ _ hz⟩
  have hw : IsIntegral R w :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom R L' Ω) Subtype.coe_injective).mp (hint z hz)
  exact ⟨⟨w, hw⟩, rfl⟩

/-- Let `R` be a Noetherian N-2 domain with `R[X] ⊆ Ω`, and `Θ : R[X] → Ω` a ring homomorphism with
`Θ(g) ^ q = g`. Let `L ⊆ Ω` be a field over `R[X]` that lies in the subfield generated by `Θ(X)` and
finitely many `Θ(c)`, `c ∈ R`. Then the integral closure of `R[X]` in `L` is finite over `R[X]`. -/
private theorem module_finite_integralClosure_of_pow_eq {R Ω L : Type u} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] (h : IsJapaneseRing R) [Field Ω] [Algebra R Ω] [Algebra R[X] Ω]
    [Algebra (FractionRing R) Ω] [IsScalarTower R (FractionRing R) Ω] [IsScalarTower R R[X] Ω]
    (hinj : Function.Injective (algebraMap R[X] Ω)) {q : ℕ} (hq : q ≠ 0) (Θ : R[X] →+* Ω)
    (hΘ : ∀ g, Θ g ^ q = algebraMap R[X] Ω g) (W : Finset R) [Field L] [Algebra R[X] L]
    [Algebra L Ω] [IsScalarTower R[X] L Ω]
    (hL : ∀ V : Subfield Ω, (∀ g, algebraMap R[X] Ω g ∈ V) → Θ X ∈ V → (∀ c ∈ W, Θ (C c) ∈ V) →
      ∀ α : L, algebraMap L Ω α ∈ V) :
    Module.Finite R[X] (integralClosure R[X] L) := by
  have hint (z : Ω) (hz : z ∈ (fun c ↦ Θ (C c)) '' (W : Set R)) : IsIntegral R z := by
    obtain ⟨c, -, rfl⟩ := hz
    refine .of_pow (Nat.pos_of_ne_zero hq) ?_
    rw [hΘ, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact isIntegral_algebraMap
  obtain ⟨R', _, _, _, _, _, _, _, hWR'⟩ :=
    exists_isIntegrallyClosed_finite_of_isIntegral h (W.finite_toSet.image _) hint
  let : Algebra R[X] R'[X] := ((Polynomial.expand R' q).toRingHom.comp
    (Polynomial.mapRingHom (algebraMap R R'))).toAlgebra
  have : Module.Finite R[X] R'[X] := module_finite_polynomial_of_expand R R' q hq rfl
  let : Algebra R'[X] Ω := (Polynomial.eval₂RingHom (algebraMap R' Ω) (Θ X)).toAlgebra
  have hC (r : R') : algebraMap R'[X] Ω (C r) = algebraMap R' Ω r := Polynomial.eval₂_C _ _
  have hX : algebraMap R'[X] Ω X = Θ X := Polynomial.eval₂_X _ _
  have : IsScalarTower R[X] R'[X] Ω := isScalarTower_of_expand q (hΘ X) rfl rfl
  refine module_finite_integralClosure_of_mem_closure (C := R'[X]) hinj
    (hL _ (fun g ↦ ?_) ?_ fun c hc ↦ ?_)
  · rw [IsScalarTower.algebraMap_apply R[X] R'[X] Ω]
    exact Subfield.subset_closure ⟨_, rfl⟩
  · exact Subfield.subset_closure ⟨X, hX⟩
  · obtain ⟨r, hr⟩ := hWR' ⟨c, hc, rfl⟩
    exact Subfield.subset_closure ⟨C r, (hC r).trans hr⟩

private theorem module_finite_integralClosure_of_injective
    (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] (h : IsJapaneseRing R) (F : Type u)
    [Field F] [Algebra R[X] F] [IsFractionRing R[X] F] (L : Type u) [Field L] [Algebra F L]
    [Algebra R[X] L] [FiniteDimensional F L] [IsPurelyInseparable F L]
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] [Algebra R Ω] [Algebra R[X] Ω]
    [Algebra (FractionRing R) Ω] [IsScalarTower R (FractionRing R) Ω] [IsScalarTower R R[X] Ω]
    [IsScalarTower R[X] L Ω] (p : ℕ) [ExpChar F p] [ExpChar Ω p]
    (hcomp : ∀ (g : R[X]), (algebraMap R[X] Ω) g =
    (algebraMap L Ω) ((algebraMap F L) ((algebraMap R[X] F) g)))
    (hinj : Function.Injective (algebraMap R[X] Ω)) :
    Module.Finite R[X] (integralClosure R[X] L) := by
  classical
  let e := IsPurelyInseparable.exponent F L
  have hq : p ^ e ≠ 0 := pow_ne_zero _ (expChar_pos F p).ne'
  -- `Θ(g)` is the `p ^ e`-th root of `g` in the perfect field `Ω`.
  let Θ : R[X] →+* Ω := (iterateFrobeniusEquiv Ω p e).symm.toRingHom.comp (algebraMap R[X] Ω)
  have hΘ (g : R[X]) : Θ g ^ p ^ e = algebraMap R[X] Ω g :=
    (iterateFrobeniusEquiv Ω p e).apply_symm_apply _
  have hF (f : F) : ∃ a b : R[X],
      algebraMap L Ω (algebraMap F L f) = algebraMap R[X] Ω a / algebraMap R[X] Ω b := by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R[X]) f
    exact ⟨a, b, by rw [map_div₀, map_div₀, hcomp a, hcomp b]⟩
  have hroot (α : L) : ∃ a b : R[X], algebraMap L Ω α = Θ a / Θ b := by
    obtain ⟨f, hf⟩ := IsPurelyInseparable.exponent_def' F p α
    obtain ⟨a, b, hab⟩ := hF f
    refine ⟨a, b, (iterateFrobenius Ω p e).injective ?_⟩
    rw [iterateFrobenius_def, iterateFrobenius_def, div_pow, hΘ, hΘ, ← hab, hf, map_pow]
  choose a b hab using hroot
  obtain ⟨t, ht⟩ := (Module.Finite.finiteType (R := F) L).out
  refine module_finite_integralClosure_of_pow_eq h hinj hq Θ hΘ
    (t.biUnion fun α ↦ (a α).coeffs ∪ (b α).coeffs) fun V hV hX hW ↦
      mem_of_adjoin_eq_top (F := F) _ V (fun f ↦ ?_) ht fun α hα ↦ ?_
  · obtain ⟨a, b, h⟩ := hF f
    exact h ▸ div_mem (hV a) (hV b)
  · have hmem (c : R) (hc : c ∈ (a α).coeffs ∪ (b α).coeffs) := hW c
      (Finset.mem_biUnion.mpr ⟨α, hα, hc⟩)
    rw [hab]
    exact div_mem (map_mem_of_coeffs Θ V hX _ fun c hc ↦ hmem c (Finset.mem_union_left _ hc))
      (map_mem_of_coeffs Θ V hX _ fun c hc ↦ hmem c (Finset.mem_union_right _ hc))

private theorem module_finite_integralClosure_of_isJapaneseRing (R : Type u)
    [CommRing R] [IsDomain R] [IsNoetherianRing R] (h : IsJapaneseRing R) (F : Type u) [Field F]
    [Algebra R[X] F] [IsFractionRing R[X] F] (L : Type u) [Field L] [Algebra F L] [Algebra R[X] L]
    [IsScalarTower R[X] F L] [FiniteDimensional F L] [IsPurelyInseparable F L] (Ω : Type u)
    [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] [Algebra R Ω] [Algebra R[X] Ω]
    [Algebra (FractionRing R) Ω] [IsScalarTower R (FractionRing R) Ω] [IsScalarTower R R[X] Ω]
    [IsScalarTower R[X] L Ω] (p : ℕ) [ExpChar F p] [ExpChar Ω p]
    (hcomp : ∀ (g : R[X]), (algebraMap R[X] Ω) g =
    (algebraMap L Ω) ((algebraMap F L) ((algebraMap R[X] F) g))) :
    Module.Finite R[X] (integralClosure R[X] L) := by
  classical
  have hinj : Function.Injective (algebraMap R[X] Ω) := fun a b hab ↦
    IsFractionRing.injective R[X] F ((algebraMap F L).injective
      ((algebraMap L Ω).injective (by rwa [← hcomp, ← hcomp])))
  exact module_finite_integralClosure_of_injective R h F L Ω p
    hcomp hinj

/-- Let `R` be a Noetherian N-2 domain and `L` a finite purely inseparable extension of the field of
fractions of `R[X]`. Then the integral closure of `R[X]` in `L` is a finite `R[X]`-module. -/
private theorem module_finite_integralClosure_of_isPurelyInseparable
    (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] (h : IsJapaneseRing R)
    (F : Type u) [Field F] [Algebra R[X] F] [IsFractionRing R[X] F]
    (L : Type u) [Field L] [Algebra F L] [Algebra R[X] L] [IsScalarTower R[X] F L]
    [FiniteDimensional F L] [IsPurelyInseparable F L]
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] [Algebra R Ω] [Algebra R[X] Ω]
    [Algebra (FractionRing R) Ω] [IsScalarTower R (FractionRing R) Ω] [IsScalarTower R R[X] Ω]
    [IsScalarTower R[X] L Ω] (p : ℕ) [ExpChar F p] [ExpChar Ω p] :
    Module.Finite R[X] (integralClosure R[X] L) := by
  classical
  have hcomp (g : R[X]) :
      algebraMap R[X] Ω g = algebraMap L Ω (algebraMap F L (algebraMap R[X] F g)) := by
    rw [← IsScalarTower.algebraMap_apply R[X] F L, ← IsScalarTower.algebraMap_apply R[X] L Ω]
  exact module_finite_integralClosure_of_isJapaneseRing R h F L Ω p hcomp

end PurelyInseparable

section Ascent

/-- The polynomial ring over an N-1 domain is N-1. -/
private theorem isN1_polynomial (R : Type u) [CommRing R] [IsDomain R] (h : IsN1 R) :
    IsN1 (Polynomial R) := by
  let K := FractionRing R
  let R' := integralClosure R K
  let L := FractionRing R[X]
  have hRL : Function.Injective ((algebraMap R[X] L).comp C) :=
    (IsFractionRing.injective R[X] L).comp Polynomial.C_injective
  let : Algebra R' L := ((IsFractionRing.lift hRL).comp (algebraMap R' K)).toAlgebra
  have : IsScalarTower R R' L :=
    .of_algebraMap_eq fun r ↦ (IsFractionRing.lift_algebraMap (K := K) hRL r).symm
  let : Algebra R[X] R'[X] := (Polynomial.mapRingHom (algebraMap R R')).toAlgebra
  let : Algebra R'[X] L :=
    (Polynomial.eval₂RingHom (algebraMap R' L) (algebraMap R[X] L X)).toAlgebra
  have halg : algebraMap R[X] R'[X] = (Polynomial.expand R' 1).toRingHom.comp
      (Polynomial.mapRingHom (algebraMap R R')) :=
    RingHom.ext fun f ↦ (Polynomial.expand_one _).symm
  have : IsScalarTower R[X] R'[X] L := isScalarTower_of_expand 1 (pow_one _) halg rfl
  have : Module.Finite R R' := h
  have : Module.Finite R[X] R'[X] := module_finite_polynomial_of_expand R R' 1 one_ne_zero halg
  have : Algebra.IsIntegral R[X] R'[X] := Algebra.IsIntegral.of_finite _ _
  have : FaithfulSMul R'[X] L := (faithfulSMul_iff_algebraMap_injective _ _).2
    (injective_algebraMap_of_isIntegral (IsFractionRing.injective R[X] L))
  have : IsFractionRing R'[X] L := IsFractionRing.of_field _ _ fun z ↦ by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R[X]) z
    exact ⟨algebraMap _ _ a, algebraMap _ _ b, by simp only [← IsScalarTower.algebraMap_apply]⟩
  have : IsIntegrallyClosed R' := integralClosure.isIntegrallyClosedOfFiniteExtension K (L := K)
  exact module_finite_integralClosure_of_isIntegrallyClosed R[X] R'[X] L

/-- The polynomial ring over a Noetherian N-2 domain is N-2. -/
private theorem isJapaneseRing_polynomial (R : Type u) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] (h : IsJapaneseRing R) : IsJapaneseRing (Polynomial R) := by
  rw [isJapaneseRing_iff_finite_integralClosure_isPurelyInseparable]
  intro L _ _ _ _ _ _
  have hRXL : Function.Injective (algebraMap (Polynomial R) L) := by
    rw [IsScalarTower.algebraMap_eq (Polynomial R) (FractionRing (Polynomial R)) L]
    exact (algebraMap (FractionRing (Polynomial R)) L).injective.comp
      (IsFractionRing.injective _ _)
  have hRXΩ : Function.Injective (algebraMap (Polynomial R) (AlgebraicClosure L)) := by
    rw [IsScalarTower.algebraMap_eq (Polynomial R) L (AlgebraicClosure L)]
    exact (algebraMap L _).injective.comp hRXL
  let : Algebra R (AlgebraicClosure L) :=
    ((algebraMap (Polynomial R) (AlgebraicClosure L)).comp
      (algebraMap R (Polynomial R))).toAlgebra
  have : IsScalarTower R (Polynomial R) (AlgebraicClosure L) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hRΩ : Function.Injective (algebraMap R (AlgebraicClosure L)) :=
    fun a b hab ↦ Polynomial.C_injective (hRXΩ hab)
  let : Algebra (FractionRing R) (AlgebraicClosure L) := (IsFractionRing.lift hRΩ).toAlgebra
  have : IsScalarTower R (FractionRing R) (AlgebraicClosure L) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (IsFractionRing.lift_algebraMap hRΩ r).symm
  obtain ⟨p, hp⟩ : ∃ p : ℕ, ExpChar (FractionRing (Polynomial R)) p :=
    ⟨ringExpChar _, ringExpChar.expChar _⟩
  have := hp
  have : ExpChar (AlgebraicClosure L) p :=
    expChar_of_injective_ringHom
      ((algebraMap L (AlgebraicClosure L)).comp
        (algebraMap (FractionRing (Polynomial R)) L)).injective p
  exact module_finite_integralClosure_of_isPurelyInseparable R h
    (FractionRing (Polynomial R)) L (AlgebraicClosure L) p

end Ascent

/-- Let `R` be a domain. If `R` is N-1, then so is `R[x]`; if `R` is Noetherian and N-2, then `R[x]`
is N-2. -/
@[stacks 032O]
theorem _root_.Polynomial.isN1_and_isJapaneseRing (R : Type u) [CommRing R] [IsDomain R] :
    (IsN1 R → IsN1 (Polynomial R)) ∧
      (IsNoetherianRing R → IsJapaneseRing R → IsJapaneseRing (Polynomial R)) :=
  ⟨isN1_polynomial R, fun _ h ↦ isJapaneseRing_polynomial R h⟩

end DCAG.Nagata.PolynomialAscent
