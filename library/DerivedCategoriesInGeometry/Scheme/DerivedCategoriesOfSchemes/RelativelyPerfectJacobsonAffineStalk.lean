/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativelyPerfectJacobsonAffineStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectThickening
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeBridge
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorDimensionStalkBridge
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeRestriction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkSpellingFunctorBridge
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentFrom.AffineAvatar
public import Preliminaries.CohomologyOfSheaves.TransportAlongIso
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.JacobsonFibre

/-!
# Derived stalks over the base on an affine chart

For a morphism of schemes `f : X ⟶ S` and a point `x` of `X`, the derived stalk of an object `E`
of `D(𝒪_X)` at `x`, read over the local ring `𝒪_{S, f x}`, is computed here in two situations.

* Across an open immersion `j : V ⟶ X`: the derived stalk of the derived pullback of `E` at `y`,
  read over the base along `j ≫ f`, is the derived stalk of `E` at `j y`.
* On `Spec A` over `Spec R`: the derived stalk at a prime `q` of the sheaf `M̃^•` associated to a
  complex of `A`-modules is the localisation `M_q`, read over `R_{q ∩ R}`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.hasTorAmplitudeCanonical_derivedStalk_iff_structureSheafOfRings`:
  the derived stalk over the local ring and over the `RingCat`-valued stalk of the structure sheaf
  define the same Tor amplitude over the base.
* `AlgebraicGeometry.derivedStalkOverBaseDerivedPullbackIso`: the open-immersion statement.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect
open DCAG.TorAmplitude CochainComplex.DerivedExtensionScalars

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry

/-! ### The two spellings of the derived stalk over the base -/

/-- **The two spellings of the derived stalk over the base define the same Tor amplitude.** For a
morphism `f : X ⟶ S`, a point `x` of `X` and an object `E` of `D(𝒪_X)`, the derived stalk of `E`
over the local ring `𝒪_{X, x}`, read over `𝒪_{S, f x}` along the stalk map, has Tor amplitude in
`[a, b]` exactly when the derived stalk over the `RingCat`-valued stalk of the structure sheaf,
read over `𝒪_{S, f x}` along the stalk map and the comparison of the two stalk rings, does. -/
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
      PseudoCoherence.restrictScalarsCompObjIso (f.stalkMap x).hom
        (ringCatStalkRingEquiv x).symm.toRingHom
        ((AlgebraicGeometry.SheafOfModules.derivedStalkFunctor X.ringCatSheaf x).obj E)
  exact ⟨fun h => BaseChangeTorAmplitude.hasTorAmplitudeCanonical_of_iso e a b h,
    fun h => BaseChangeTorAmplitude.hasTorAmplitudeCanonical_of_iso e.symm a b h⟩

/-! ### Across an open immersion -/

/-- **The derived stalk over the base across an open immersion.** For an open immersion
`j : V ⟶ X`, a morphism `f : X ⟶ S`, an object `E` of `D(𝒪_X)` and a point `y` of `V`, the
derived stalk at `y` of the derived pullback of `E` along `j`, read over `𝒪_{S, f (j y)}` along
the stalk map of `j ≫ f`, is the derived stalk of `E` at `j y`, read along the stalk map of `f`.

The stalk of a derived pullback is the derived extension of scalars along the stalk map of `j`,
which is a ring isomorphism, and restricting scalars along it undoes that extension. -/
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
    eqToIso (congrArg (fun φ : S.presheaf.stalk (f.base (j.base y)) →+* V.presheaf.stalk y =>
      (ModuleCat.restrictScalars φ).mapDerivedCategory.obj
        ((totalDerivedExtensionScalars.{u, u, u} e.toRingHom).functor.obj
          ((derivedStalkFunctor (j.base y)).obj E))) hτ) ≪≫
    (PseudoCoherence.restrictScalarsCompObjIso σ e.toRingHom _).symm ≪≫
    (ModuleCat.restrictScalars σ).mapDerivedCategory.mapIso
      ((totalDerivedExtendRestrictScalarsSelfIso.{u, u} e).app _)

end AlgebraicGeometry

end
