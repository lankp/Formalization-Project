/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.DerivedEquivalence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EulerCharacteristic.Defs
public import Preliminaries.DerivedCategories.HomologyLength
import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.FieldSpaceRingHom
import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.ProperOverField
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedPushforwardFieldSections
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.SectionsLength
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.SingleModule
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Bounded
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EulerCharacteristic.Basic
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedAffineDerivedSectionsFinrank

/-!
# The Euler characteristic over a closed point of an affine scheme

Let `X` be an affine scheme with ring of global functions `A`, let `j : Spec k ⟶ X` be a closed
immersion for a field `k`, and let `p : P ⟶ Spec k` be a proper algebraic space.  For a coherent
module `G` on `P`, the alternating sum of the lengths over `A` of the cohomology modules of the
derived global sections of `R(j ∘ p)_*G` is the Euler characteristic of `G`.

## Main results

* `DCAG.AlgebraicSpace.finrank_homology_derivedSections_push_single`: over `Spec k`.
* `DCAG.AlgebraicSpace.homologyLength_derivedSections_push_push_single`: over `X`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, the proof of
  Lemma A.10.

## Tags

Euler characteristic, length, closed point, affine scheme
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Space AlgebraicGeometry.BigFppfOver

universe u

namespace DCAG.AlgebraicSpace

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {k : Type u} [Field k]
  {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S}

/-- The spectrum of a field, as an object of the site, is an affine scheme. -/
instance instIsAffineFieldObject : IsAffine ((toScheme B S hS).obj (fieldObject hS hk σ)) :=
  inferInstanceAs (IsAffine (Spec (.of k)))

/-- The ring of global functions of the spectrum of a field is a field. -/
theorem isField_globalFunctions_fieldObject :
    IsField Γ((toScheme B S hS).obj (fieldObject hS hk σ), ⊤) :=
  (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.toMulEquiv.isField (Field.toIsField k)

/-- The homomorphism from `k` to the global sections of the structure sheaf of `Spec k`. -/
private noncomputable def scalars (hS : B.Contains S) (hk : B.Contains (Spec (.of k)))
    (σ : Spec (.of k) ⟶ S) :
    k →+* RingCat.sectionsSubring (structureRingSheaf B S hS (fieldSpace hS hk σ)).obj :=
  smallerBaseRingHom B S hS (fieldSpace hS hk σ) k hk ⟨σ⟩
    (InducedCategory.Hom.hom (𝟙 (fieldSpace hS hk σ)))

/-- A homomorphism from a field `k` to a ring that is one-dimensional over `k` is bijective. -/
private theorem bijective_of_addEquiv {k R : Type*} [Field k] [Ring R] (φ : k →+* R) (e : R ≃+ k)
    (he : ∀ c x, e (φ c * x) = c * e x) : Function.Bijective φ := by
  have h (c : k) : e (φ c) = c * e 1 := by rw [← he, mul_one]
  have h1 : e 1 ≠ 0 := fun h0 ↦ by
    obtain ⟨x, hx⟩ := e.surjective 1
    have : Subsingleton R := subsingleton_of_zero_eq_one
      (e.injective ((map_zero e).trans h0.symm))
    exact one_ne_zero (hx.symm.trans ((congrArg e (Subsingleton.elim x 0)).trans (map_zero e)))
  exact ⟨fun a b hab ↦ mul_right_cancel₀ h1 ((h a).symm.trans ((congrArg e hab).trans (h b))),
    fun y ↦ ⟨e y / e 1, e.injective ((h _).trans (div_mul_cancel₀ _ h1))⟩⟩

private theorem bijective_scalars : Function.Bijective (scalars hS hk σ) := by
  obtain ⟨e₁⟩ := nonempty_globalSections_fieldSpace_linearEquiv (𝟙 (fieldSpace hS hk σ))
    fieldSpaceRingHom_id
  let e₂ := globalSectionsUnitLinearEquiv (structureRingSheaf B S hS (fieldSpace hS hk σ))
  exact bijective_of_addEquiv (scalars hS hk σ) (e₂.symm.toAddEquiv.trans e₁.toAddEquiv)
    fun c x ↦ (congrArg e₁ (e₂.symm.map_smul (scalars hS hk σ c) x)).trans (e₁.map_smul c _)

/-- For a quasi-coherent module on `Spec k` whose module of sections is finitely generated, the
dimension over `k` of its global sections is the dimension of the module of sections. -/
private theorem finrank_globalSections_eq
    (N : Space.Modules.{u, u} B S hS (fieldSpace hS hk σ).1 (fieldSpace hS hk σ).2)
    (hN : N.IsQuasicoherentOnSite)
    (hfin : Module.Finite Γ((toScheme B S hS).obj (fieldObject hS hk σ), ⊤)
      ((Affine.sections (fieldObject hS hk σ)).obj N)) :
    Module.finrank k ((ModuleCat.restrictScalars (scalars hS hk σ)).obj
      ((DCAG.Cohomology.SiteModules.globalSectionsFunctor.{u + 1, u, u, u} _).obj N)) =
      Module.finrank Γ((toScheme B S hS).obj (fieldObject hS hk σ), ⊤)
        ((Affine.sections (fieldObject hS hk σ)).obj N) :=
  (congrArg Cardinal.toNat (rank_eq_of_equiv_equiv (scalars hS hk σ) (AddEquiv.refl _)
    bijective_scalars fun _ _ ↦ rfl)).trans
    (finrank_globalSections_eq_finrank_representedAffineSections B S hS (fieldObject hS hk σ)
      isField_globalFunctions_fieldObject N hN hfin)

variable {P : AlgebraicSpaces B S hS} {p : P ⟶ fieldSpace hS hk σ}

/-- For `p : P ⟶ Spec k` proper and `G` a coherent module on `P`, the object `Rp_*G` lies in
`D^b_coh(Spec k)`. -/
private theorem derivedCategoryBBounded_push_single (hp : IsProperHom p)
    {G : Space.Modules.{u, u} B S hS P.1 P.2} (hG : coh P G) :
    DerivedCategoryB.derivedCategoryBBounded (coh (fieldSpace hS hk σ))
      ((push p).obj ((DerivedCategory.singleFunctor _ 0).obj G)) := by
  have h := (BaseChange.dbCoh_iff_of_isNoetherian isNoetherianSpace_fieldSpace _).1
    (DirectImageLocalization.dbCoh_push p isNoetherianSpace_fieldSpace hp _
      ((BaseChange.dbCoh_iff_of_isNoetherian (isNoetherianSpace_of_isProperHom_fieldSpace hp) _).2
        (BaseChange.dbCohC_singleFunctor_obj ((Duality.coh_iff_isCoherent _ G).1 hG))))
  exact ⟨h.1, fun n ↦ (Duality.coh_iff_isCoherent _ _).2 (h.2 n)⟩

/-- Let `p : P ⟶ Spec k` be proper and `G` a coherent module on `P`.  The dimension of the `q`-th
cohomology of `RΓ(Spec k, Rp_*G)` is that of `H^q(P, G)`. -/
theorem finrank_homology_derivedSections_push_single (hp : IsProperHom p)
    {G : Space.Modules.{u, u} B S hS P.1 P.2} (hG : coh P G) (q : ℕ) :
    Module.finrank Γ((toScheme B S hS).obj (fieldObject hS hk σ), ⊤)
      ((DerivedCategory.homologyFunctor
        (ModuleCat.{u} Γ((toScheme B S hS).obj (fieldObject hS hk σ), ⊤)) (q : ℤ)).obj
        ((Affine.derivedSections (fieldObject hS hk σ)).obj
          ((push p).obj ((DerivedCategory.singleFunctor _ 0).obj G)))) =
      Module.finrank k (fieldCohomology p G q) := by
  let N := (DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS _ _) (q : ℤ)).obj
    ((push p).obj ((DerivedCategory.singleFunctor _ 0).obj G))
  have hE := derivedCategoryBBounded_push_single hp hG
  let := (isField_globalFunctions_fieldObject (hS := hS) (hk := hk) (σ := σ)).toField
  have hfin := Affine.moduleFinite_homology_derivedSections (U := fieldObject hS hk σ) hE q
  obtain ⟨e⟩ := Affine.nonempty_derivedAssociated_derivedSections_iso (U := fieldObject hS hk σ)
    fun n ↦ (hE.2 n).1
  obtain ⟨-, -, ⟨e'⟩, -⟩ := Affine.nonempty_homology_iso _ e (q : ℤ)
  refine e'.toLinearEquiv.finrank_eq.trans ((finrank_globalSections_eq N (hE.2 q).1
    (.equiv e'.toLinearEquiv)).symm.trans (.trans ?_
      (finrank_globalSectionsHomologyDerivedModulePushforward_eq B S hS (V := fieldObject hS hk σ) k
        (Iso.refl _) (Scheme.ΓSpecIso (.of k)).inv.hom p G q)))
  exact ((DCAG.Cohomology.SiteModules.globalSectionsFunctor.{u + 1, u, u, u} _ ⋙
    ModuleCat.restrictScalars (scalars hS hk σ)).mapIso
      ((DerivedCategory.homologyFunctor _ (q : ℤ)).mapIso
        ((smallEtaleDerivedModulePushforwardIso B S hS p).app _))).toLinearEquiv.finrank_eq

/-- For `p : P ⟶ Spec k` proper and `G` a coherent module on `P`, the cohomology of
`RΓ(Spec k, Rp_*G)` vanishes in negative degrees. -/
private theorem isZero_homology_derivedSections_push_single (hp : IsProperHom p)
    {G : Space.Modules.{u, u} B S hS P.1 P.2} (hG : coh P G) {i : ℤ} (hi : i < 0) :
    IsZero ((DerivedCategory.homologyFunctor
      (ModuleCat.{u} Γ((toScheme B S hS).obj (fieldObject hS hk σ), ⊤)) i).obj
        ((Affine.derivedSections (fieldObject hS hk σ)).obj
          ((push p).obj ((DerivedCategory.singleFunctor _ 0).obj G)))) := by
  have hE := derivedCategoryBBounded_push_single hp hG
  obtain ⟨e⟩ := Affine.nonempty_derivedAssociated_derivedSections_iso (U := fieldObject hS hk σ)
    fun n ↦ (hE.2 n).1
  obtain ⟨-, -, ⟨e'⟩, -⟩ := Affine.nonempty_homology_iso _ e i
  have := Perfectness.isGE_push p ((DerivedCategory.singleFunctor _ 0).obj G) 0
    (inferInstanceAs (((DerivedCategory.singleFunctor
      (Space.Modules.{u, u} B S hS P.1 P.2) 0).obj G).IsGE 0))
  exact ((Affine.sections _).map_isZero (DerivedCategory.isZero_of_isGE
    ((push p).obj ((DerivedCategory.singleFunctor _ 0).obj G)) 0 i hi)).of_iso e'

/-- Let `j : Spec k ⟶ X` be a closed immersion to an affine scheme, `p : P ⟶ Spec k` a proper
algebraic space and `G` a coherent module on `P`.  The length of the `i`-th cohomology module of
`RΓ(X, Rj_*Rp_*G)` is the dimension of the `i`-th cohomology of `RΓ(Spec k, Rp_*G)`. -/
private theorem length_homology_derivedSections_push_push_single {U : BigFppfOver B S hS}
    [IsAffine ((toScheme B S hS).obj U)] (j : fieldSpace hS hk σ ⟶ Affine.space U)
    (hj : IsClosedImmersion B S hS j.hom) (hp : IsProperHom p)
    {G : Space.Modules.{u, u} B S hS P.1 P.2} (hG : coh P G) (i : ℤ) :
    (Module.length Γ((toScheme B S hS).obj U, ⊤) ((DerivedCategory.homologyFunctor
      (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) i).obj ((Affine.derivedSections U).obj
        ((push j).obj ((push p).obj ((DerivedCategory.singleFunctor _ 0).obj G)))))).toNat =
    Module.finrank Γ((toScheme B S hS).obj (fieldObject hS hk σ), ⊤)
      ((DerivedCategory.homologyFunctor
        (ModuleCat.{u} Γ((toScheme B S hS).obj (fieldObject hS hk σ), ⊤)) i).obj
        ((Affine.derivedSections (fieldObject hS hk σ)).obj
          ((push p).obj ((DerivedCategory.singleFunctor _ 0).obj G)))) := by
  obtain ⟨g, rfl⟩ : ∃ g, schemeSpaceMap g = j :=
    ⟨Yoneda.fullyFaithful.preimage j.hom, ObjectProperty.hom_ext _
      (Yoneda.fullyFaithful.map_preimage j.hom)⟩
  have : IsClosedImmersion ((toScheme B S hS).map g) :=
    (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS
      (@AlgebraicGeometry.IsClosedImmersion.{u}) g).1 hj
  have hE := derivedCategoryBBounded_push_single hp hG
  let := (isField_globalFunctions_fieldObject (hS := hS) (hk := hk) (σ := σ)).toField
  have := Affine.moduleFinite_homology_derivedSections (U := fieldObject hS hk σ) hE i
  exact (congrArg ENat.toNat (Affine.length_homology_derivedSections_push g
    (fun n ↦ (hE.2 n).1) i)).trans ((congrArg ENat.toNat (Module.length_eq_finrank _ _)).trans
      (ENat.toNat_natCast _))

/-- Let `j : Spec k ⟶ X` be a closed immersion to an affine scheme, `p : P ⟶ Spec k` a proper
algebraic space and `G` a coherent module on `P`.  The alternating sum of the lengths of the
cohomology modules of `RΓ(X, Rj_*Rp_*G)` is the Euler characteristic of `G`. -/
theorem homologyLength_derivedSections_push_push_single {U : BigFppfOver B S hS}
    [IsAffine ((toScheme B S hS).obj U)] (j : fieldSpace hS hk σ ⟶ Affine.space U)
    (hj : IsClosedImmersion B S hS j.hom) (hp : IsProperHom p)
    {G : Space.Modules.{u, u} B S hS P.1 P.2} (hG : coh P G) :
    DerivedCategory.homologyLength ((Affine.derivedSections U).obj ((push j).obj ((push p).obj
      ((DerivedCategory.singleFunctor _ 0).obj G)))) = eulerChar p G := by
  have hl := length_homology_derivedSections_push_push_single j hj hp hG
  rw [eulerChar_eq_finsum, DerivedCategory.homologyLength, ← finsum_mem_univ,
    finsum_mem_inter_support_eq' _ _ (Set.range ((↑) : ℕ → ℤ)) fun i hi ↦ ?_,
    finsum_mem_range Nat.cast_injective]
  · refine finsum_congr fun q ↦ ?_
    rw [hl, finrank_homology_derivedSections_push_single hp hG q]
    rfl
  · refine iff_of_true trivial (by_contra fun h ↦ hi ?_)
    have h0 : i < 0 := not_le.1 fun h' ↦ h ⟨i.toNat, Int.toNat_of_nonneg h'⟩
    have := ModuleCat.subsingleton_of_isZero (isZero_homology_derivedSections_push_single hp hG h0)
    have := (isField_globalFunctions_fieldObject (hS := hS) (hk := hk) (σ := σ)).nontrivial
    have h1 := (hl i).trans Module.finrank_zero_of_subsingleton
    exact (congrArg (fun n : ℕ ↦ (i.negOnePow : ℤ) * (n : ℤ)) h1).trans (mul_zero _)

end DCAG.AlgebraicSpace
