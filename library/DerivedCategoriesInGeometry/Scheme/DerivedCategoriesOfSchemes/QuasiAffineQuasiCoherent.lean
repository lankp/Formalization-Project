/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/CompactGeneration/QuasiAffineQuasiCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineQuasiCoherent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDirectSumsLocallySmall
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ClosedImmersionRightAdjointSheafHomLocallySmall
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulOrthogonality.AffineComparison
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.DerivedRestrictCounit
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.TwistedInverseImageRestriction
public import Preliminaries.DerivedCategories.CompactGenerationAdjunction
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkAdditive

/-!
# `D_QCoh(𝒪_X)` is compactly generated for a quasi-affine scheme

Let `j : U ⟶ X` be a quasi-compact open immersion into a quasi-compact scheme.  Restriction
`j^* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_U)` is left adjoint to `Rj_*`, which commutes with direct sums and
reflects zero objects, so `j^*` carries a compact generator to a compact generator.  Applied to
`X ⟶ Spec Γ(X, 𝒪_X)`, this gives a compact generator of `D_QCoh(𝒪_X)` for quasi-affine `X` (a case
of [Stacks, Tag 09IS]).  The derived categories are the locally small ones.

## Main definitions

* `DCAG.Duality.OpenImmersion.restrictedDerivedRestrict`: the functor `j^*` on `D_QCoh`.
* `DCAG.Duality.OpenImmersion.restrictedDerivedRestrictAdjunction`: the adjunction `j^* ⊣ Rj_*` on
  `D_QCoh`.

## Main results

The names are in the namespace `DCAG.Duality`.

* `OpenImmersion.isZero_of_isZero_quasiCoherentDerivedPushforward`: an object of
  `D_QCoh(𝒪_U)` killed by `Rj_*` is zero.
* `OpenImmersion.exists_isCompactObject_isWeakTriangulatedGenerator_of_isOpenImmersion`:
  if `D_QCoh(𝒪_X)` has a compact generator, so has `D_QCoh(𝒪_U)`.
* `QuasiAffineGeneration.exists_isCompactObject_isWeakTriangulatedGenerator_of_isQuasiAffine`:
  `D_QCoh(𝒪_X)` has a compact generator for `X` quasi-affine.

## References

* [Stacks Project, Tag 09IS](https://stacks.math.columbia.edu/tag/09IS)
* [Stacks Project, Tag 08DZ](https://stacks.math.columbia.edu/tag/08DZ)
-/

-- The locally small models of derived categories, which are not global instances.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated

universe u

namespace DCAG.Duality.OpenImmersion

/-! ### Restriction along an open immersion, on the quasi-coherent derived categories -/

section Restrict

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

/-- Restriction along an open immersion preserves quasi-coherence of the cohomology. -/
theorem isQuasicoherent_homology_derivedRestrict
    (K : DCAG.Duality.quasiCoherentDerivedCategory X) (i : ℤ) :
    ((DerivedCategory.homologyFunctor U.Modules i).obj
      ((derivedRestrict j).obj K.obj)).IsQuasicoherent :=
  derivedCategoryB_derivedRestrict j K.obj K.2 i

/-- **`j^* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_U)`** along an open immersion `j : U ⟶ X`. -/
abbrev restrictedDerivedRestrict :
    DCAG.Duality.quasiCoherentDerivedCategory X ⥤
      DCAG.Duality.quasiCoherentDerivedCategory U :=
  quasiCoherentDerivedRestrict j (isQuasicoherent_homology_derivedRestrict j)

/-- The functor `j^*` on `D_QCoh` is the restriction of `j^* : D(𝒪_X) ⥤ D(𝒪_U)`. -/
abbrev restrictedDerivedRestrictCompιIso :
    restrictedDerivedRestrict j ⋙ (DerivedCategoryB.derivedCategoryB (A := U.Modules)
        (SheafOfModules.isQuasicoherent U.ringCatSheaf)).ι ≅
      (DerivedCategoryB.derivedCategoryB (A := X.Modules)
        (SheafOfModules.isQuasicoherent X.ringCatSheaf)).ι ⋙ derivedRestrict j :=
  (DerivedCategoryB.derivedCategoryB (A := U.Modules)
    (SheafOfModules.isQuasicoherent U.ringCatSheaf)).liftCompιIso _
      (isQuasicoherent_homology_derivedRestrict j)

/-- The functor `j^* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_U)` commutes with the shift. -/
instance instCommShiftRestrictedDerivedRestrict :
    (restrictedDerivedRestrict j).CommShift ℤ :=
  Functor.CommShift.ofComp (restrictedDerivedRestrictCompιIso j) ℤ

/-- The functor `j^* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_U)` is additive. -/
instance additive_restrictedDerivedRestrict : (restrictedDerivedRestrict j).Additive :=
  have : (restrictedDerivedRestrict j ⋙ (DerivedCategoryB.derivedCategoryB (A := U.Modules)
      (SheafOfModules.isQuasicoherent U.ringCatSheaf)).ι).Additive :=
    Functor.additive_of_iso (restrictedDerivedRestrictCompιIso j).symm
  Functor.additive_of_comp_faithful (restrictedDerivedRestrict j)
    (DerivedCategoryB.derivedCategoryB (A := U.Modules)
      (SheafOfModules.isQuasicoherent U.ringCatSheaf)).ι

end Restrict

/-! ### `Rj_*` reflects the zero object -/

section Reflect

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
  (hpush : ∀ (K : DCAG.Duality.quasiCoherentDerivedCategory U) (i : ℤ),
    ((DerivedCategory.homologyFunctor X.Modules i).obj
      ((DCAG.Duality.derivedPushforward j).obj K.obj)).IsQuasicoherent)

/-- **An object of `D_QCoh(𝒪_U)` killed by `Rj_*` is zero**, for an open immersion `j : U ⟶ X`. -/
theorem isZero_of_isZero_quasiCoherentDerivedPushforward
    (E : DCAG.Duality.quasiCoherentDerivedCategory U)
    (h : IsZero ((DCAG.Duality.quasiCoherentDerivedPushforward j hpush).obj E)) : IsZero E := by
  have h₁ : IsZero ((DCAG.Duality.derivedPushforward j).obj E.obj) :=
    (DerivedCategoryB.derivedCategoryB (A := X.Modules)
      (SheafOfModules.isQuasicoherent X.ringCatSheaf)).ι.map_isZero h
  have h₂ : IsZero E.obj :=
    ((derivedRestrict j).map_isZero h₁).of_iso
      (asIso ((derivedRestrictPushforwardAdjunction j).counit.app E.obj)).symm
  rw [IsZero.iff_id_eq_zero]
  refine (DerivedCategoryB.derivedCategoryB (A := U.Modules)
    (SheafOfModules.isQuasicoherent U.ringCatSheaf)).ι.map_injective ?_
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
  exact (IsZero.iff_id_eq_zero _).1 h₂

end Reflect

/-! ### Compact generation passes to a quasi-compact open subscheme -/

section Transfer

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
  [AlgebraicGeometry.QuasiCompact j] [CompactSpace X]

/-- The adjunction `j^* ⊣ Rj_*` between `D_QCoh(𝒪_X)` and `D_QCoh(𝒪_U)`, for a quasi-compact open
immersion `j : U ⟶ X` into a quasi-compact scheme. -/
abbrev restrictedDerivedRestrictAdjunction :
    restrictedDerivedRestrict j ⊣ DCAG.Duality.quasiCoherentDerivedPushforward j
      (DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs j) :=
  quasiCoherentDerivedRestrictAdjunction j (isQuasicoherent_homology_derivedRestrict j)
    (DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs j)

/-- **`Rj_* : D_QCoh(𝒪_U) ⥤ D_QCoh(𝒪_X)` commutes with direct sums** ([Stacks, Tag 08DZ]), for a
quasi-compact open immersion `j : U ⟶ X` into a quasi-compact scheme. -/
theorem preservesColimitsOfShape_discrete_restrictedDerivedPushforward (α : Type u) :
    PreservesColimitsOfShape (Discrete α)
      (DCAG.Duality.quasiCoherentDerivedPushforward j
        (DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs j)) :=
  DerivedPushforward.LocallySmall.preservesColimitsOfShape_discrete_quasiCoherentDerivedPushforward
    j _ α

include j in
/-- **A compact generator restricts to one on a quasi-compact open subscheme**: if `D_QCoh(𝒪_X)`
is generated by a compact object, so is `D_QCoh(𝒪_U)`. -/
theorem exists_isCompactObject_isWeakTriangulatedGenerator_of_isOpenImmersion
    (hX : ∃ P : DCAG.Duality.quasiCoherentDerivedCategory X,
      IsCompactObject.{u} P ∧ (ObjectProperty.singleton P).IsWeakTriangulatedGenerator) :
    ∃ P : DCAG.Duality.quasiCoherentDerivedCategory U,
      IsCompactObject.{u} P ∧ (ObjectProperty.singleton P).IsWeakTriangulatedGenerator := by
  obtain ⟨P, hc, hg⟩ := hX
  have : (DCAG.Duality.quasiCoherentDerivedPushforward j
      (DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs j)).Additive :=
    (restrictedDerivedRestrictAdjunction j).right_adjoint_additive
  have : ∀ α : Type u, PreservesColimitsOfShape (Discrete α)
      (DCAG.Duality.quasiCoherentDerivedPushforward j
        (DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs j)) :=
    preservesColimitsOfShape_discrete_restrictedDerivedPushforward j
  exact ⟨(restrictedDerivedRestrict j).obj P,
    isCompactObject_map_of_adjunction (restrictedDerivedRestrictAdjunction j) hc,
    ObjectProperty.isWeakTriangulatedGenerator_singleton_map_of_reflects_isZero
      (restrictedDerivedRestrictAdjunction j)
      (isZero_of_isZero_quasiCoherentDerivedPushforward j _) hg⟩

end Transfer

end DCAG.Duality.OpenImmersion

/-! ### Quasi-affine schemes -/

namespace DCAG.Duality.QuasiAffineGeneration

/-- **A compact generator for a quasi-affine scheme**: `D_QCoh(𝒪_X)` is generated by one compact
object.  See also [Stacks, Tag 09IS]. -/
theorem exists_isCompactObject_isWeakTriangulatedGenerator_of_isQuasiAffine (X : Scheme.{u})
    [X.IsQuasiAffine] :
    ∃ P : DCAG.Duality.quasiCoherentDerivedCategory X,
      IsCompactObject.{u} P ∧ (ObjectProperty.singleton P).IsWeakTriangulatedGenerator :=
  DCAG.Duality.OpenImmersion.exists_isCompactObject_isWeakTriangulatedGenerator_of_isOpenImmersion
    X.toSpecΓ
    (DCAG.Duality.AffineGeneration.exists_isCompactObject_isWeakTriangulatedGenerator_of_isAffine
      (Spec Γ(X, ⊤)))

end DCAG.Duality.QuasiAffineGeneration

end
