/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativelyPerfectThickening.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AlgebraicGeometry.RelativeTorAmplitudeAffine
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectBaseChange
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.SheavesOfModules.StalkRestrictOpenExactness
public import Preliminaries.Tags.StacksAttribute

/-!
# Tor amplitude on an open subspace, on stalks

Let `U` be an open subspace of a ringed space `W` and `G` an object of `D(𝒪_W)`. The restriction of
`G` to `U` has Tor amplitude in `[a, b]` if and only if the stalks of `G` at the points of `U` have
([Stacks, Tag 09U9]).

## Main results

* `DCAG.Thickenings.hasTorAmplitude_restrictModules_iff_forall_stalk`: the statement above.

## References

* [Stacks, Tag 09U9](https://stacks.math.columbia.edu/tag/09U9)
* [Stacks, Tag 08CG](https://stacks.math.columbia.edu/tag/08CG)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open StrictlyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] CategoryTheory.Limits.comp_preservesFiniteLimits
  CategoryTheory.Limits.comp_preservesFiniteColimits

namespace DCAG.Thickenings

/-! ### Tor amplitude on an open subspace -/

/-- Canonical Tor amplitude depends only on the isomorphism class of an object of `D(R)`. -/
private lemma hasTorAmplitudeCanonical_iff_of_iso {R : Type u} [CommRing R]
    {E F : DerivedCategory (ModuleCat.{u} R)} (e : E ≅ F) (a b : ℤ) :
    DCAG.TorAmplitude.HasTorAmplitudeCanonical R E a b ↔
      DCAG.TorAmplitude.HasTorAmplitudeCanonical R F a b :=
  ⟨AlgebraicGeometry.BaseChangeTorAmplitude.hasTorAmplitudeCanonical_of_iso e a b,
    AlgebraicGeometry.BaseChangeTorAmplitude.hasTorAmplitudeCanonical_of_iso e.symm a b⟩

open DCAG.TorAmplitude AlgebraicGeometry.AffineRelativeTorAmplitude in
/-- Tor amplitude of an object of the derived category is unchanged by restriction of scalars along
a ring isomorphism. -/
private theorem hasTorAmplitudeCanonical_mapDerivedCategory_ringEquiv_iff
    {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S)
    (E : DerivedCategory (ModuleCat.{u} S)) (a b : ℤ) :
    HasTorAmplitudeCanonical R
        ((ModuleCat.restrictScalars e.toRingHom).mapDerivedCategory.obj E) a b ↔
      HasTorAmplitudeCanonical S E a b := by
  set K := DerivedCategory.Q.objPreimage E
  have eK : DerivedCategory.Q.obj K ≅ E := DerivedCategory.Q.objObjPreimageIso E
  have ei : (ModuleCat.restrictScalars e.toRingHom).mapDerivedCategory.obj E ≅
      DerivedCategory.Q.obj (((ModuleCat.restrictScalars e.toRingHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K) :=
    (ModuleCat.restrictScalars e.toRingHom).mapDerivedCategory.mapIso eK.symm ≪≫
      (ModuleCat.restrictScalars e.toRingHom).mapDerivedCategoryFactors.app K
  rw [← hasTorAmplitudeCanonical_iff_of_iso eK a b]
  exact (hasTorAmplitudeCanonical_iff_of_iso ei a b).trans
    (hasTorAmplitudeCanonical_restrictScalars_ringEquiv_iff e K a b)

open DCAG.TorAmplitude in
/-- The restriction of an object of `D(𝒪_W)` to an open `U` of a ringed space `W` has Tor amplitude
in `[a, b]` if and only if at every point of `U` its stalk has Tor amplitude in `[a, b]` over the
stalk ring of `W` ([Stacks, Tag 09U9]). -/
public theorem hasTorAmplitude_restrictModules_iff_forall_stalk (W : RingedSpace.{u, u})
    (U : Opens W.carrier) (G : DerivedCategory (OXMod.{u, u} W)) (a b : ℤ) :
    DCAG.Cohomology.TorAmplitude.HasTorAmplitude (W.restrict U.isOpenEmbedding)
        ((RingedSpace.restrictModules.{u, u} W U).mapDerivedCategory.obj G) a b ↔
      ∀ y : W.carrier, y ∈ U →
        HasTorAmplitudeCanonical
          (TopCat.Presheaf.stalk (C := RingCat.{u}) (structureSheafOfRings.{u} W).obj y)
          ((AlgebraicGeometry.SheafOfModules.stalkFunctor (structureSheafOfRings.{u} W) y
            ).mapDerivedCategory.obj G) a b := by
  have per : ∀ (y : W.carrier) (hy : y ∈ U),
      HasTorAmplitudeCanonical
          (TopCat.Presheaf.stalk (C := RingCat.{u})
            (structureSheafOfRings.{u} (W.restrict U.isOpenEmbedding)).obj ⟨y, hy⟩)
          ((AlgebraicGeometry.SheafOfModules.stalkFunctor
            (structureSheafOfRings.{u} (W.restrict U.isOpenEmbedding)) ⟨y, hy⟩
              ).mapDerivedCategory.obj
            ((RingedSpace.restrictModules.{u, u} W U).mapDerivedCategory.obj G)) a b ↔
        HasTorAmplitudeCanonical
          (TopCat.Presheaf.stalk (C := RingCat.{u}) (structureSheafOfRings.{u} W).obj y)
          ((AlgebraicGeometry.SheafOfModules.stalkFunctor (structureSheafOfRings.{u} W) y
            ).mapDerivedCategory.obj G) a b := by
    intro y hy
    have hbij : Function.Bijective (RingedSpace.restrictModulesStalkRingIso W U hy).hom.hom :=
      (ConcreteCategory.isIso_iff_bijective
        (RingedSpace.restrictModulesStalkRingIso W U hy).hom).mp inferInstance
    have eobj := ((Dualizing.mapDerivedCategoryCompNatIso _ _ _
        (RingedSpace.restrictModulesStalkNatIso W U hy) ≪≫
      (Dualizing.mapDerivedCategoryCompNatIso _ _ _ (Iso.refl
        (AlgebraicGeometry.SheafOfModules.stalkFunctor (structureSheafOfRings.{u} W) y ⋙
          ModuleCat.restrictScalars.{u}
            (RingedSpace.restrictModulesStalkRingIso W U hy).hom.hom))).symm).app G)
    exact (hasTorAmplitudeCanonical_iff_of_iso eobj a b).trans
      (hasTorAmplitudeCanonical_mapDerivedCategory_ringEquiv_iff
        (RingEquiv.ofBijective _ hbij) _ a b)
  exact (DCAG.SheafOfModules.DerivedTensorStalk.hasTorAmplitudeCanonical_forall_stalk_iff
      (W.restrict U.isOpenEmbedding).sheaf _ a b).trans
    ⟨fun h y hy ↦ (per y hy).1 (h ⟨y, hy⟩), fun h z ↦ (per z.1 z.2).2 (h z.1 z.2)⟩

end DCAG.Thickenings
