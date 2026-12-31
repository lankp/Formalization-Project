/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/DerivedStalk/StalkSpellingFunctorBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Sheaves.ClosedImmersion.StalkRingMapSurjective
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.ClosedImmersionStalkOnImage
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkSpellingBridge
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement

/-!
# Two forms of the derived stalk functor

The derived stalk at a point `x` of a scheme `X` over the local ring `𝒪_{X,x}` is the derived stalk
over the stalk of the structure sheaf in `RingCat`, followed by restriction of scalars along the
isomorphism of these rings.

## Main definitions

* `AlgebraicGeometry.derivedStalkSpellingFunctorIso`: the isomorphism of functors.

## Implementation notes

The functor `modulesRingCatStalkFunctor` is the stalk functor with source `X.Modules` and target the
modules over the stalk of `X.presheaf ⋙ forget₂ CommRingCat RingCat`. In this form instances for its
composite with restriction of scalars are found.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

variable {X : Scheme.{u}} (x : X)

/-! ### The stalk functor over the ring in `RingCat` -/

/-- The stalk functor at `x` with values in modules over the stalk of the structure sheaf in
`RingCat`. -/
def modulesRingCatStalkFunctor :
    X.Modules ⥤ ModuleCat.{u} (ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
      (X.presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u}) x)) :=
  AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x

/-- The stalk functor is additive. -/
instance modulesRingCatStalkFunctor_additive : (modulesRingCatStalkFunctor x).Additive :=
  AlgebraicGeometry.SheafOfModules.stalkFunctor_additive X.ringCatSheaf x

/-- The stalk functor preserves finite limits. -/
instance modulesRingCatStalkFunctor_preservesFiniteLimits :
    PreservesFiniteLimits (modulesRingCatStalkFunctor x) :=
  inferInstanceAs
    (PreservesFiniteLimits (AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x))

/-- The stalk functor preserves finite colimits. -/
instance modulesRingCatStalkFunctor_preservesFiniteColimits :
    PreservesFiniteColimits (modulesRingCatStalkFunctor x) :=
  inferInstanceAs
    (PreservesFiniteColimits (AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x))

/-- The stalk functor over the ring in `RingCat`, followed by restriction of scalars, is the stalk
functor over `𝒪_{X,x}`. -/
def modulesRingCatStalkFunctorIso :
    modulesRingCatStalkFunctor x ⋙
        ModuleCat.restrictScalars.{u, u, u} (ringCatStalkRingEquiv x).symm.toRingHom ≅
      DCAG.ModuleSkyscraper.modulesStalkFunctor X x :=
  AlgebraicGeometry.restrictScalarsStalkFunctorIso x

open DCAG.Cohomology.PerfectComplexTriangles in
/-- The derived stalk functor over `𝒪_{X,x}` is the derived stalk functor over the stalk in
`RingCat`, followed by restriction of scalars. -/
def derivedStalkSpellingFunctorIso :
    AlgebraicGeometry.derivedStalkFunctor x ≅
      AlgebraicGeometry.SheafOfModules.derivedStalkFunctor X.ringCatSheaf x ⋙
        (ModuleCat.restrictScalars.{u, u, u}
          (ringCatStalkRingEquiv x).symm.toRingHom).mapDerivedCategory :=
  (mapDerivedCategoryIsoOfNatIso _ _ (modulesRingCatStalkFunctorIso x)).symm ≪≫
    mapDerivedCategoryCompIso (modulesRingCatStalkFunctor x)
      (ModuleCat.restrictScalars.{u, u, u} (ringCatStalkRingEquiv x).symm.toRingHom)

open DCAG.Cohomology.PerfectComplexTriangles in
/-- `derivedStalkSpellingFunctorIso` at the `structureSheafRing` spelling of
the sheaf of rings of `X`.  That is the spelling
`DCAG.ClosedImmersion.derivedStalkDerivedPushforwardIsoOfSchemes` is stated at, so this is the
form in which the derived stalk of a pushforward along a closed immersion can be whiskered into a
diagram of functors on `DerivedCategory X.Modules`. -/
def derivedStalkSpellingFunctorIsoOfRingSheaf :
    AlgebraicGeometry.derivedStalkFunctor x ≅
      AlgebraicGeometry.SheafOfModules.derivedStalkFunctor
          (structureSheafRing X.toRingedSpace) x ⋙
        (ModuleCat.restrictScalars.{u, u, u}
          (ringCatStalkRingEquiv x).symm.toRingHom).mapDerivedCategory :=
  (mapDerivedCategoryIsoOfNatIso _ _ (modulesRingCatStalkFunctorIso x)).symm ≪≫
    mapDerivedCategoryCompIso (modulesRingCatStalkFunctor x)
      (ModuleCat.restrictScalars.{u, u, u} (ringCatStalkRingEquiv x).symm.toRingHom)

/-! ### The germ square of the two spellings -/

/-- **The germ maps of a morphism of schemes agree across the two spellings of the stalk ring.**
Restricting scalars along `AlgebraicGeometry.ringCatStalkRingEquiv` at `x` and then applying the
`RingCat`-valued germ map of `DCAG.RingedSpace.stalkRingMap` is applying the `CommRingCat`-valued
germ map of the underlying morphism of presheafed spaces and then restricting scalars at `f x`.

This is `DCAG.RingedSpace.stalkRingMap_comp_ringStalkCommIso` with both comparison isomorphisms
moved to the other side; `AlgebraicGeometry.ringCatStalkRingEquiv` and
`DCAG.RingedSpace.ringStalkCommIso` are the same comparison, one as a ring equivalence and one as
an isomorphism of `RingCat`. -/
theorem stalkRingMap_comp_ringCatStalkRingEquiv_symm {Z X : Scheme.{u}} (i : Z ⟶ X) (z : Z) :
    (DCAG.RingedSpace.stalkRingMap i.toLRSHom.toShHom z).hom.comp
        (ringCatStalkRingEquiv (i.toLRSHom.toShHom.hom.base z)).symm.toRingHom =
      (ringCatStalkRingEquiv z).symm.toRingHom.comp
        (i.toLRSHom.toShHom.hom.stalkMap z).hom := by
  have key : ((DCAG.RingedSpace.ringStalkCommIso Z.toRingedSpace z).hom.hom).comp
        (DCAG.RingedSpace.stalkRingMap i.toLRSHom.toShHom z).hom =
      ((i.toLRSHom.toShHom.hom.stalkMap z).hom).comp
        (DCAG.RingedSpace.ringStalkCommIso X.toRingedSpace
          (i.toLRSHom.toShHom.hom.base z)).hom.hom :=
    congrArg RingCat.Hom.hom
      (DCAG.RingedSpace.stalkRingMap_comp_ringStalkCommIso i.toLRSHom.toShHom z)
  refine RingHom.ext fun a => ?_
  have h0 : (ringCatStalkRingEquiv z)
        ((DCAG.RingedSpace.stalkRingMap i.toLRSHom.toShHom z).hom
          ((ringCatStalkRingEquiv (i.toLRSHom.toShHom.hom.base z)).symm a)) =
      (i.toLRSHom.toShHom.hom.stalkMap z).hom
        ((ringCatStalkRingEquiv (i.toLRSHom.toShHom.hom.base z))
          ((ringCatStalkRingEquiv (i.toLRSHom.toShHom.hom.base z)).symm a)) :=
    DFunLike.congr_fun key _
  rw [RingEquiv.apply_symm_apply] at h0
  exact (ringCatStalkRingEquiv z).eq_symm_apply.2 h0

/-- **The germ square, as an isomorphism of restriction-of-scalars functors.**  Restricting
scalars along the `RingCat`-valued germ map and then along
`AlgebraicGeometry.ringCatStalkRingEquiv` at `f z` is restricting scalars along
`ringCatStalkRingEquiv` at `z` and then along the `CommRingCat`-valued germ map.

Both composites are restriction of scalars along one ring homomorphism by
`ModuleCat.restrictScalarsComp'`, and the two homomorphisms are equal by
`stalkRingMap_comp_ringCatStalkRingEquiv_symm`. -/
def restrictScalarsStalkMapSquareIso {Z X : Scheme.{u}} (i : Z ⟶ X) (z : Z) :
    ModuleCat.restrictScalars.{u, u, u}
        (DCAG.RingedSpace.stalkRingMap i.toLRSHom.toShHom z).hom ⋙
      ModuleCat.restrictScalars.{u, u, u}
        (ringCatStalkRingEquiv (i.toLRSHom.toShHom.hom.base z)).symm.toRingHom ≅
    ModuleCat.restrictScalars.{u, u, u} (ringCatStalkRingEquiv z).symm.toRingHom ⋙
      ModuleCat.restrictScalars.{u, u, u} (i.toLRSHom.toShHom.hom.stalkMap z).hom :=
  (ModuleCat.restrictScalarsComp'.{u}
      (ringCatStalkRingEquiv (i.toLRSHom.toShHom.hom.base z)).symm.toRingHom
      (DCAG.RingedSpace.stalkRingMap i.toLRSHom.toShHom z).hom _ rfl).symm ≪≫
    ModuleCat.restrictScalarsComp'.{u} (i.toLRSHom.toShHom.hom.stalkMap z).hom
      (ringCatStalkRingEquiv z).symm.toRingHom _
      (stalkRingMap_comp_ringCatStalkRingEquiv_symm i z)

/-! ### Exactness of restriction of scalars along maps of stalks -/

/-- Restriction of scalars along the isomorphism of stalk rings is additive, for the stalk of
`structureSheafRing`. -/
local instance additive_restrictScalarsRingSheafStalk (W : Scheme.{u}) (w : W) :
    (ModuleCat.restrictScalars.{u, u, u}
      (S := ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
        (structureSheafRing W.toRingedSpace).obj w))
      (ringCatStalkRingEquiv w).symm.toRingHom).Additive :=
  inferInstanceAs ((ModuleCat.restrictScalars.{u, u, u}
    (ringCatStalkRingEquiv w).symm.toRingHom).Additive)

/-- Restriction of scalars along the isomorphism of stalk rings preserves finite limits, for the
stalk of `structureSheafRing`. -/
local instance preservesFiniteLimits_restrictScalarsRingSheafStalk (W : Scheme.{u}) (w : W) :
    PreservesFiniteLimits (ModuleCat.restrictScalars.{u, u, u}
      (S := ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
        (structureSheafRing W.toRingedSpace).obj w))
      (ringCatStalkRingEquiv w).symm.toRingHom) :=
  inferInstanceAs (PreservesFiniteLimits (ModuleCat.restrictScalars.{u, u, u}
    (ringCatStalkRingEquiv w).symm.toRingHom))

/-- Restriction of scalars along the isomorphism of stalk rings preserves finite colimits, for the
stalk of `structureSheafRing`. -/
local instance preservesFiniteColimits_restrictScalarsRingSheafStalk (W : Scheme.{u}) (w : W) :
    PreservesFiniteColimits (ModuleCat.restrictScalars.{u, u, u}
      (S := ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
        (structureSheafRing W.toRingedSpace).obj w))
      (ringCatStalkRingEquiv w).symm.toRingHom) :=
  inferInstanceAs (PreservesFiniteColimits (ModuleCat.restrictScalars.{u, u, u}
    (ringCatStalkRingEquiv w).symm.toRingHom))

/-- Restriction of scalars along the map of stalks of a morphism of ringed spaces preserves finite
limits. -/
local instance preservesFiniteLimits_restrictScalars_stalkRingMap'
    {Z X : AlgebraicGeometry.RingedSpace.{u, u}} (j : Z ⟶ X) (y : Z.carrier) :
    PreservesFiniteLimits (ModuleCat.restrictScalars.{u, u, u}
      (DCAG.RingedSpace.stalkRingMap j y).hom) :=
  DCAG.preservesFiniteLimits_restrictScalars (DCAG.RingedSpace.stalkRingMap j y)

/-- Restriction of scalars along the map of stalks of a morphism of ringed spaces preserves finite
colimits. -/
local instance preservesFiniteColimits_restrictScalars_stalkRingMap'
    {Z X : AlgebraicGeometry.RingedSpace.{u, u}} (j : Z ⟶ X) (y : Z.carrier) :
    PreservesFiniteColimits (ModuleCat.restrictScalars.{u, u, u}
      (DCAG.RingedSpace.stalkRingMap j y).hom) :=
  DCAG.preservesFiniteColimits_restrictScalars (DCAG.RingedSpace.stalkRingMap j y)

/-! ### The derived stalk of a derived pushforward, in the local-ring spelling -/

open DCAG.Cohomology.PerfectComplexTriangles in
/-- **The derived stalk of `Ri_*` on the image, in the local-ring spelling.**  For a closed
immersion of schemes `i : Z ⟶ X` and `z : Z`, the derived stalk at `i z` over the local ring
`𝒪_{X,i z}` of `Ri_* K` is the derived stalk at `z` over `𝒪_{Z,z}` with scalars restricted along
`𝒪_{X,i z} ⟶ 𝒪_{Z,z}` — **as an isomorphism of functors** on `DerivedCategory Z.Modules`.

This is `DCAG.ClosedImmersion.derivedStalkDerivedPushforwardIsoOfSchemes`, which is stated in the
`RingCat`-stalk spelling, carried across `derivedStalkSpellingFunctorIsoOfRingSheaf` at both points
and then along `restrictScalarsStalkMapSquareIso`.  It is the form in which the computation mates
with `AlgebraicGeometry.derivedPullbackStalkIso` and with Stacks 0661,
`RingTheory.TorIndependence.derivedBaseChangeComparison_isIso_of_torIndependent`, which live over
the local rings; with it the chain of isomorphisms Stacks 0E23 needs is a single diagram of
functors. -/
def derivedStalkDerivedPushforwardIsoOfSchemesLocalRing {Z X : Scheme.{u}} (i : Z ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion i] (z : Z) :
    DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward i.toLRSHom.toShHom ⋙
        AlgebraicGeometry.derivedStalkFunctor (i.toLRSHom.toShHom.hom.base z) ≅
      AlgebraicGeometry.derivedStalkFunctor z ⋙
        (ModuleCat.restrictScalars.{u, u, u}
          (i.toLRSHom.toShHom.hom.stalkMap z).hom).mapDerivedCategory :=
  Functor.isoWhiskerLeft _
      (derivedStalkSpellingFunctorIsoOfRingSheaf (i.toLRSHom.toShHom.hom.base z)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (DCAG.ClosedImmersion.derivedStalkDerivedPushforwardIsoOfSchemes i z) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      ((mapDerivedCategoryCompIso
            (ModuleCat.restrictScalars.{u, u, u}
              (DCAG.RingedSpace.stalkRingMap i.toLRSHom.toShHom z).hom)
            (ModuleCat.restrictScalars.{u, u, u}
              (ringCatStalkRingEquiv (i.toLRSHom.toShHom.hom.base z)).symm.toRingHom)).symm ≪≫
        mapDerivedCategoryIsoOfNatIso _ _ (restrictScalarsStalkMapSquareIso i z) ≪≫
        mapDerivedCategoryCompIso
          (ModuleCat.restrictScalars.{u, u, u} (ringCatStalkRingEquiv z).symm.toRingHom)
          (ModuleCat.restrictScalars.{u, u, u} (i.toLRSHom.toShHom.hom.stalkMap z).hom)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (derivedStalkSpellingFunctorIsoOfRingSheaf z).symm _

end AlgebraicGeometry

end
