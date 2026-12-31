/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativelyPerfectJacobsonAffineStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Sheaves.ClosedImmersion.StalkRingMapSurjective
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkSpellingFunctorBridge
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentFrom.AffineAvatar
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeRestriction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorDimensionStalkBridge
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TorAmplitudeOnOpens
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.PolynomialBaseChange.IsDualizingComplex
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalizationTransport
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DerivedPullback
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Limits.PseudoCoherent.FiniteFreeLift
public import Preliminaries.MoreOnAlgebra.Essential
public import Preliminaries.MoreOnAlgebra.Module.Injective.Polynomial
public import Preliminaries.MoreOnAlgebra.Perfect.FibreDescent
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsSelfIso
public import Preliminaries.SheavesOfModules.StalkRestrictOpenExactness

/-!
# Derived stalks over the local rings of the base

Let `f : X ⟶ S` be a morphism of schemes, `E` an object of `D(𝒪_X)` and `x` a point of `X`.  The
derived stalk of `E` at `x` is an object of `D(𝒪_{S, f(x)})` by restriction of scalars.  It does not
change under restriction to an open subscheme, and its Tor amplitude may be computed with the stalk
of the structure sheaf as a sheaf of rings instead of the local ring.

## Main definitions

* `AlgebraicGeometry.derivedStalkOverBaseDerivedPullbackIso`: for an open immersion `j : V ⟶ X`, the
  derived stalk of `Lj^*E` at `y` is the derived stalk of `E` at `j(y)`, over the local ring of the
  base.

## Main results

* `AlgebraicGeometry.Scheme.Hom.hasTorAmplitudeCanonical_derivedStalk_iff_structureSheafOfRings`:
  the Tor amplitude of the derived stalk over the local ring of the base. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect
open DCAG.TorAmplitude CochainComplex.DerivedExtensionScalars

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry

/-- **The derived stalk of `E` at `x`, over the local ring `𝒪_{S, f(x)}`, has Tor amplitude in
`[a, b]` if and only if the derived stalk over the stalk of the structure sheaf in `RingCat` does.**
-/
theorem Scheme.Hom.hasTorAmplitudeCanonical_derivedStalk_iff_structureSheafOfRings
    {X S : Scheme.{u}} (f : X ⟶ S) (x : X) (E : DerivedCategory (OXMod.{u, u} X.toRingedSpace))
    (a b : ℤ) :
    HasTorAmplitudeCanonical (ToType (S.presheaf.stalk (f.base x)))
        ((ModuleCat.restrictScalars (f.stalkMap x).hom).mapDerivedCategory.obj
          ((derivedStalkFunctor x).obj E)) a b ↔
      HasTorAmplitudeCanonical (ToType (S.presheaf.stalk (f.base x)))
        ((ModuleCat.restrictScalars.{u}
            ((SemilinearStalk.commStalkRingEquiv X.presheaf x).symm.toRingHom.comp
              (f.stalkMap x).hom)).mapDerivedCategory.obj
          ((AlgebraicGeometry.SheafOfModules.stalkFunctor
            (structureSheafOfRings.{u} X.toRingedSpace) x).mapDerivedCategory.obj E)) a b := by
  let e : (ModuleCat.restrictScalars (f.stalkMap x).hom).mapDerivedCategory.obj
        ((derivedStalkFunctor x).obj E) ≅
      (ModuleCat.restrictScalars.{u}
          ((SemilinearStalk.commStalkRingEquiv X.presheaf x).symm.toRingHom.comp
            (f.stalkMap x).hom)).mapDerivedCategory.obj
        ((AlgebraicGeometry.SheafOfModules.stalkFunctor
          (structureSheafOfRings.{u} X.toRingedSpace) x).mapDerivedCategory.obj E) :=
    (ModuleCat.restrictScalars (f.stalkMap x).hom).mapDerivedCategory.mapIso
        ((derivedStalkSpellingFunctorIso x).app E) ≪≫
      (DCAG.DerivedInverseLimit.derivedRestrictScalarsComp (f.stalkMap x).hom
        (ringCatStalkRingEquiv x).symm.toRingHom _ rfl).app
        ((AlgebraicGeometry.SheafOfModules.derivedStalkFunctor X.ringCatSheaf x).obj E)
  exact ⟨fun h ↦ BaseChangeTorAmplitude.hasTorAmplitudeCanonical_of_iso e a b h,
    fun h ↦ BaseChangeTorAmplitude.hasTorAmplitudeCanonical_of_iso e.symm a b h⟩

/-- **Derived stalks do not change under restriction to an open subscheme.**  For an open immersion
`j : V ⟶ X` and a point `y` of `V`, the isomorphism in the derived category of `𝒪_{S, f(j(y))}`
between the derived stalk of `Lj^*E` at `y` and the derived stalk of `E` at `j(y)`. -/
def derivedStalkOverBaseDerivedPullbackIso {X S V : Scheme.{u}} (f : X ⟶ S) (j : V ⟶ X)
    [IsOpenImmersion j] (E : DerivedCategory X.Modules) (y : V) :
    (ModuleCat.restrictScalars ((j ≫ f).stalkMap y).hom).mapDerivedCategory.obj
        ((derivedStalkFunctor y).obj
          ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
            j.toLRSHom.toShHom).obj E)) ≅
      (ModuleCat.restrictScalars (f.stalkMap (j.base y)).hom).mapDerivedCategory.obj
        ((derivedStalkFunctor (j.base y)).obj E) :=
  let e := stalkRingEquivOfIsOpenImmersion j y
  let σ := (f.stalkMap (j.base y)).hom
  have hτ : ((j ≫ f).stalkMap y).hom = e.toRingHom.comp σ :=
    DCAG.ModuleSkyscraper.stalkMap_hom_comp j f y
  (ModuleCat.restrictScalars ((j ≫ f).stalkMap y).hom).mapDerivedCategory.mapIso
      ((derivedPullbackStalkIso j y).app E) ≪≫
    eqToIso (congrArg (fun φ : S.presheaf.stalk (f.base (j.base y)) →+* V.presheaf.stalk y ↦
      (ModuleCat.restrictScalars φ).mapDerivedCategory.obj
        ((totalDerivedExtensionScalars.{u, u, u} e.toRingHom).functor.obj
          ((derivedStalkFunctor (j.base y)).obj E))) hτ) ≪≫
    ((DCAG.DerivedInverseLimit.derivedRestrictScalarsComp σ
        e.toRingHom _ rfl).app
        _).symm ≪≫
    (ModuleCat.restrictScalars σ).mapDerivedCategory.mapIso
      ((totalDerivedExtendRestrictScalarsSelfIso.{u, u} e).app _)

end AlgebraicGeometry

end
