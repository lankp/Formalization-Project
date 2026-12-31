/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeTorDimensionStalkObject.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.LocalTorDimensionCanonicalCertificate
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeCompObject
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorDimensionStalkBridge
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ScalarRestrictionStalk
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TorAmplitudeOnOpens
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import Preliminaries.SheavesOfModules.StalkRestrictScalarsDerived

/-!
# Tor amplitude over `f⁻¹𝒪_S` and over the local rings of the base

Let `f : X ⟶ S` be a morphism of schemes, `x` a point of `X` and `E` an object of `D(𝒪_X)`. The
stalk of `E` at `x` has Tor amplitude in `[a, b]` over the stalk of `f⁻¹𝒪_S` if and only if it has
Tor amplitude in `[a, b]` over `𝒪_{S, f x}`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.ringStalkMap_eq_comp`: the stalk of the structural map
  `f^{-1}𝒪_S ⟶ 𝒪_X` factors as the comparison `(f^{-1}𝒪_S)_x ≅ 𝒪_{S, f x}`, the stalk map of `f`,
  and the comparison of the `RingCat`- and `CommRingCat`-valued stalks of `𝒪_X`.
* `locallyHasFiniteTorDimension_derivedScalarRestriction_iff_exists_cover`:
  locally finite Tor dimension over `f⁻¹𝒪_S` on the stalks over a cover.
* `AlgebraicGeometry.Scheme.Hom.hasTorAmplitudeCanonical_derivedStalk_relative_iff`: the statement
  above on Tor amplitude.

## References

* [Stacks, Tag 0DI0](https://stacks.math.columbia.edu/tag/0DI0)
* [Stacks, Tag 09U9](https://stacks.math.columbia.edu/tag/09U9)
* [Stacks, Tag 08CG](https://stacks.math.columbia.edu/tag/08CG)
* [Stacks, Tag 0DJH](https://stacks.math.columbia.edu/tag/0DJH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect
open DCAG.TorAmplitude

universe u

namespace AlgebraicGeometry.Scheme.Hom

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] CategoryTheory.Limits.comp_preservesFiniteLimits
  CategoryTheory.Limits.comp_preservesFiniteColimits

variable {X S : Scheme.{u}} (f : X ⟶ S) (x : X)

/-! ### The factorisation of the coefficient map -/

/-- The stalk of the structural map `f^{-1}𝒪_S ⟶ 𝒪_X` factors through the local rings. Read
in `RingCat`, it is the comparison `(f^{-1}𝒪_S)_x ≅ 𝒪_{S, f x}`, followed by the stalk map of `f`,
followed by the inverse of the comparison between the `CommRingCat`- and `RingCat`-valued stalks
of `𝒪_X`. -/
public theorem ringStalkMap_eq_comp :
    (SemilinearStalk.ringStalkMap (inverseImageRingToStructure f).hom x).hom
      = ((SemilinearStalk.commStalkRingEquiv X.presheaf x).symm.toRingHom.comp
            (f.stalkMap x).hom).comp (inverseImageStalkRingEquiv f x).toRingHom :=
  RingHom.ext fun r ↦
    ((SemilinearStalk.commStalkRingEquiv X.presheaf x).symm_apply_apply _).symm.trans
      (congrArg (SemilinearStalk.commStalkRingEquiv X.presheaf x).symm
        (DFunLike.congr_fun (commStalkRingEquiv_comp_ringStalkMap f x) r))

/-! ### [Stacks, Tag 09U9] for the Tor clause of relative perfectness, at an arbitrary object -/

/-- The stalk ring of the inverse-image ringed space is commutative, at every point. -/
local instance commRing_stalk_inverseImage_at (y : X) :
    CommRing (ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
      (structureSheafOfRings.{u}
        (RingedSpace.inverseImage S.toRingedSpace f.base)).obj y)) :=
  RingedSpace.commRingStalkStructureSheafOfRings _ _

/-- For a genuine family of derived tensor products, an object `E` of `D(𝒪_X)`, considered over
`f⁻¹𝒪_S`, has locally finite Tor dimension if and only if `X` has an open covering such that on each
member the stalks of `E` have Tor amplitude in a common interval over the stalks of `f⁻¹𝒪_S`. -/
public theorem locallyHasFiniteTorDimension_derivedScalarRestriction_iff_exists_cover
    (D : ∀ U : TopologicalSpace.Opens
        (RingedSpace.inverseImage S.toRingedSpace f.base).carrier,
      RingedSpace.CertifiedDerivedSheafTensoring
        ((RingedSpace.inverseImage S.toRingedSpace f.base).restrict U.isOpenEmbedding))
    (hD : IsGenuineRelativeTensorFamily f D)
    (E : DerivedCategory (OXMod.{u, u} X.toRingedSpace)) :
    RingedSpace.LocallyHasFiniteTorDimension
        (RingedSpace.inverseImage S.toRingedSpace f.base) D
        ((derivedScalarRestriction f).obj E) ↔
      ∃ (I : Type u) (U : I → TopologicalSpace.Opens
          (RingedSpace.inverseImage S.toRingedSpace f.base).carrier),
        iSup U = ⊤ ∧ ∀ i : I, ∃ a b : ℤ, ∀ y : X, y ∈ U i →
          HasTorAmplitudeCanonical
            (ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
              (structureSheafOfRings.{u}
                (RingedSpace.inverseImage S.toRingedSpace f.base)).obj y))
            ((AlgebraicGeometry.SheafOfModules.stalkFunctor
                (structureSheafOfRings.{u}
                  (RingedSpace.inverseImage S.toRingedSpace f.base)) y).mapDerivedCategory.obj
              ((derivedScalarRestriction f).obj E)) a b := by
  refine Iff.trans (RingedSpace.locallyHasFiniteTorDimension_iff_of_tensor_eq _ D hD _) ?_
  exact exists_congr fun I ↦ exists_congr fun U ↦ and_congr_right fun _ ↦
    forall_congr' fun i ↦ exists_congr fun a ↦ exists_congr fun b ↦
      DCAG.Thickenings.hasTorAmplitude_restrictModules_iff_forall_stalk _ (U i) _ a b

/-! ### The coefficient-stalk bridge at an arbitrary object -/

/-- The stalk ring of the structure sheaf of `X` is commutative, at every point. -/
local instance commRing_stalk_structure_at (y : X) :
    CommRing (ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
      (structureSheafOfRings.{u} X.toRingedSpace).obj y)) :=
  RingedSpace.commRingStalkStructureSheafOfRings _ _

/-- The stalk at `x` of `E`, considered over `f⁻¹𝒪_S`, is the derived stalk of `E` with scalars
restricted along the stalk of `f⁻¹𝒪_S ⟶ 𝒪_X`. -/
public def derivedStalkScalarRestrictionObjIso
    (E : DerivedCategory (OXMod.{u, u} X.toRingedSpace)) :
    (AlgebraicGeometry.SheafOfModules.stalkFunctor
          (structureSheafOfRings.{u}
            (RingedSpace.inverseImage S.toRingedSpace f.base)) x).mapDerivedCategory.obj
        ((derivedScalarRestriction f).obj E) ≅
      (ModuleCat.restrictScalars.{u}
          (SemilinearStalk.ringStalkMap
            (inverseImageRingToStructure f).hom x).hom).mapDerivedCategory.obj
        ((AlgebraicGeometry.SheafOfModules.stalkFunctor
          (structureSheafOfRings.{u} X.toRingedSpace) x).mapDerivedCategory.obj E) :=
  ((derivedScalarRestrictionCompDerivedStalkIso f x).app E).symm ≪≫
    (derivedStalkFunctorScalarRestrictionIso f x).app E ≪≫
    (AlgebraicGeometry.SheafOfModules.derivedStalkFunctorRestrictScalarsCompIso
      (inverseImageRingToStructure f) x).app E

/-- The stalk at `x` of `E`, considered over `f⁻¹𝒪_S`, has Tor amplitude in `[a, b]` over
`(f⁻¹𝒪_S)_x` if and only if the derived stalk of `E` at `x` has Tor amplitude in `[a, b]` over
`𝒪_{S, f x}`. -/
public theorem hasTorAmplitudeCanonical_derivedStalk_relative_iff
    (E : DerivedCategory (OXMod.{u, u} X.toRingedSpace)) (a b : ℤ) :
    HasTorAmplitudeCanonical
        (ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
          (structureSheafOfRings.{u}
            (RingedSpace.inverseImage S.toRingedSpace f.base)).obj x))
        ((AlgebraicGeometry.SheafOfModules.stalkFunctor
            (structureSheafOfRings.{u}
              (RingedSpace.inverseImage S.toRingedSpace f.base)) x).mapDerivedCategory.obj
          ((derivedScalarRestriction f).obj E)) a b ↔
      HasTorAmplitudeCanonical (ToType (S.presheaf.stalk (f.base x)))
        ((ModuleCat.restrictScalars.{u}
            ((SemilinearStalk.commStalkRingEquiv X.presheaf x).symm.toRingHom.comp
              (f.stalkMap x).hom)).mapDerivedCategory.obj
          ((AlgebraicGeometry.SheafOfModules.stalkFunctor
            (structureSheafOfRings.{u} X.toRingedSpace) x).mapDerivedCategory.obj E)) a b := by
  refine Iff.trans ⟨fun h ↦
      AlgebraicGeometry.BaseChangeTorAmplitude.hasTorAmplitudeCanonical_of_iso
        (derivedStalkScalarRestrictionObjIso f x E) a b h,
    fun h ↦ AlgebraicGeometry.BaseChangeTorAmplitude.hasTorAmplitudeCanonical_of_iso
      (derivedStalkScalarRestrictionObjIso f x E).symm a b h⟩ ?_
  exact DCAG.TorAmplitude.hasTorAmplitudeCanonical_restrictScalars_comp_obj_iff
    ((SemilinearStalk.commStalkRingEquiv X.presheaf x).symm.toRingHom.comp (f.stalkMap x).hom)
    (inverseImageStalkRingEquiv f x).toRingHom
    (SemilinearStalk.ringStalkMap (inverseImageRingToStructure f).hom x).hom
    (inverseImageStalkRingEquiv f x) rfl (ringStalkMap_eq_comp f x) _ a b

end AlgebraicGeometry.Scheme.Hom
