/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/DerivedStalk/StalkSpellingFunctorBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ModuleStalkFunctor
public import Preliminaries.CohomologyOfSheaves.Perfect.DerivedStalk.ClosedImmersionPushforward
public import Preliminaries.SheavesOnSpaces.RingedSpace.StalkModulePullback
public import Preliminaries.SheavesOfModules.Colimits
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Triangles
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkSpellingBridge
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Sheaves.ClosedImmersion.StalkLength

/-!
# The two spellings of the derived stalk, compared as functors

The derived stalk at a point `x` of a scheme `X` is taken in two spellings:

* `AlgebraicGeometry.derivedStalkFunctor x`, over the local ring `𝒪_{X,x}`, which is
  `DCAG.ModuleSkyscraper.modulesStalkFunctor X x` on derived categories.  This is the spelling
  `AlgebraicGeometry.derivedPullbackStalkIso` and everything about Tor independence — in
  particular `RingTheory.TorIndependence.derivedBaseChangeComparison_isIso_of_torIndependent` —
  are stated in.
* `AlgebraicGeometry.SheafOfModules.derivedStalkFunctor X.ringCatSheaf x`, over the
  `RingCat`-valued stalk of the sheaf of rings.  This is the spelling of the stalkwise criterion
  for invertibility and of the derived stalk of a pushforward along a closed immersion
  (`DCAG.ClosedImmersion.derivedStalkDerivedPushforwardIsoOfSchemes`).

`AlgebraicGeometry.restrictScalarsStalkFunctorIso` compares the two *underived* stalk functors.
This file carries that comparison to the derived categories, as an isomorphism of functors.

## Main definitions

* `AlgebraicGeometry.modulesRingCatStalkFunctor`: the `RingCat`-stalk functor with its source
  written `X.Modules` and its target written at the stalk ring that
  `AlgebraicGeometry.ringCatStalkRingEquiv` is stated for.

## Main results

* `AlgebraicGeometry.derivedStalkSpellingFunctorIso`: the derived stalk over the local ring
  `𝒪_{X,x}` is the derived stalk over the `RingCat`-valued stalk of the sheaf of rings, followed
  by restriction of scalars along `AlgebraicGeometry.ringCatStalkRingEquiv`, **as an isomorphism
  of functors** out of `DerivedCategory X.Modules`.

## What this enables

`AlgebraicGeometry.isIso_derivedStalkFunctor_map_iff` compares the two derived stalks of a single
*morphism*.  That is enough to conclude that a map is invertible, and not enough to *state* a
diagram: Stacks 0E23 needs the stalk of the derived pullback
(`AlgebraicGeometry.derivedPullbackStalkIso`, local-ring spelling), the Tor-independent base
change comparison (Stacks 0661, local-ring spelling) and the derived stalk of `Ri_*`
(`DCAG.ClosedImmersion.derivedStalkDerivedPushforwardIsoOfSchemes`, `RingCat` spelling)
composed into one chain of isomorphisms of functors.  With
`derivedStalkSpellingFunctorIsoOfRingSheaf` the third can be whiskered into the spelling of the
first two, so the chain is a single diagram of functors on `DerivedCategory X.Modules`.
`derivedStalkDerivedPushforwardIsoOfSchemesLocalRing` carries that out for the third: it is
`DCAG.ClosedImmersion.derivedStalkDerivedPushforwardIsoOfSchemes` with every category and every
stalk ring in it rewritten to the local-ring spelling, so it composes with the first two directly.

## Implementation notes

*The clash.*  `X.Modules` is a `def` unfolding to `SheafOfModules X.ringCatSheaf`, and
`AlgebraicGeometry.Scheme.Modules.Hom` is a `def` unfolding to `SheafOfModules.Hom`, so the two
categories carry two instance paths — `Scheme.Modules.instCategory` against
`SheafOfModules.instCategory`, and `Scheme.Modules.instAbelian.toPreadditive` against
`SheafOfModules.instPreadditive`.  Each pair is definitionally equal at default transparency and
neither is equal to the other at *reducible* transparency, which is the transparency instance
synthesis runs at.  The same is true one category along: the target of
`AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x` is `ModuleCat` of the stalk of
`X.ringCatSheaf.obj`, while the source of restriction of scalars along
`AlgebraicGeometry.ringCatStalkRingEquiv` is `ModuleCat` of the stalk of
`X.presheaf ⋙ forget₂ CommRingCat RingCat`; `sheafCompose` stands between them, so the two
`Ring` instances on the stalk ring are two terms as well.

The consequence is not that some instance is missing but that it is not *found*: with both
spellings present in one composite, `CategoryTheory.Functor.instAdditiveComp` reports a hard
synthesis failure for `Additive` of the composite — and likewise `PreservesFiniteLimits` and
`PreservesFiniteColimits` — even though each factor's instance is found on its own.  That is what
blocks `DCAG.Cohomology.PerfectComplexTriangles.mapDerivedCategoryIsoOfNatIso`, whose
hypotheses are exactly those three on each of its two functors.

*The resolution.*  `modulesRingCatStalkFunctor` is the `RingCat`-stalk functor restated at both
of the spellings the local-ring side uses — source `X.Modules`, target the stalk of
`X.presheaf ⋙ forget₂ CommRingCat RingCat` — with its three exactness instances re-seated there.
It is the same functor, accepted by definitional unfolding, and after it every composite in sight
is presented in one spelling, so all three instances fire and the derived comparison is the
underived one carried along `mapDerivedCategoryIsoOfNatIso` with
`DCAG.Cohomology.PerfectComplexTriangles.mapDerivedCategoryCompIso` splitting the composite.
This is the idiom of `DCAG.TildeStalk.specStalkFunctor`, where the stalk functor had to be
restated at `(Spec R).Modules` for the same reason.

The statements then need no restated vocabulary:
`(modulesRingCatStalkFunctor x).mapDerivedCategory` *is*
`AlgebraicGeometry.SheafOfModules.derivedStalkFunctor X.ringCatSheaf x`, so the results below are
stated with the library's own derived stalk functor and the restated one appears only in their
proofs.

*Routes not taken.*  Making the local-ring spelling reducible to the other is not available:
`Scheme.Modules.instCategory` is already `instance_reducible`, and what would have to become
reducible is `AlgebraicGeometry.Scheme.Modules.Hom` together with `sheafCompose` — definitions on
`main` and in Mathlib, whose reducibility is not this file's to change, and changing it would
alter instance search for every consumer of `X.Modules`.  An additive equivalence between the two
categories would be a second way to say that they are one category, and would still leave the
stalk-ring half of the clash untouched.  Restating the `RingCat`-spelling *results* in the
local-ring spelling would duplicate them; restating the one *functor* they are built from, which
is what is done here, does not.

## References

* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
* [Stacks Project, Tag 01AH](https://stacks.math.columbia.edu/tag/01AH)
* [Stacks Project, Tag 0E23](https://stacks.math.columbia.edu/tag/0E23)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

namespace AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

variable {X : Scheme.{u}} (x : X)

/-! ### The `RingCat`-stalk functor, restated -/

/-- **The `RingCat`-stalk functor at the local-ring side's spelling.**  This is
`AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x` and nothing else, with its
source written `X.Modules` and its target written at the stalk of
`X.presheaf ⋙ forget₂ CommRingCat RingCat` — the two spellings that
`DCAG.ModuleSkyscraper.modulesStalkFunctor` and `AlgebraicGeometry.ringCatStalkRingEquiv`
present. -/
def modulesRingCatStalkFunctor :
    X.Modules ⥤ ModuleCat.{u} (ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
      (X.presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u}) x)) :=
  AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x

/-- `modulesRingCatStalkFunctor` is additive, being the stalk functor and nothing else.
Re-seating the instance at this spelling is what lets `Additive` be found for the composite with
restriction of scalars. -/
instance modulesRingCatStalkFunctor_additive : (modulesRingCatStalkFunctor x).Additive :=
  AlgebraicGeometry.SheafOfModules.stalkFunctor_additive X.ringCatSheaf x

/-- `modulesRingCatStalkFunctor` preserves finite limits, being the stalk functor and nothing
else. -/
instance modulesRingCatStalkFunctor_preservesFiniteLimits :
    PreservesFiniteLimits (modulesRingCatStalkFunctor x) :=
  inferInstanceAs
    (PreservesFiniteLimits (AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x))

/-- `modulesRingCatStalkFunctor` preserves finite colimits, being the stalk functor and nothing
else. -/
instance modulesRingCatStalkFunctor_preservesFiniteColimits :
    PreservesFiniteColimits (modulesRingCatStalkFunctor x) :=
  inferInstanceAs
    (PreservesFiniteColimits (AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x))

/-- `AlgebraicGeometry.restrictScalarsStalkFunctorIso` read at the restated spelling: both of its
sides are functors out of `X.Modules` here, so the exactness instances of both are found. -/
def modulesRingCatStalkFunctorIso :
    modulesRingCatStalkFunctor x ⋙
        ModuleCat.restrictScalars.{u, u, u} (ringCatStalkRingEquiv x).symm.toRingHom ≅
      DCAG.ModuleSkyscraper.modulesStalkFunctor X x :=
  AlgebraicGeometry.restrictScalarsStalkFunctorIso x

/-! ### The derived comparison -/

open DCAG.Cohomology.PerfectComplexTriangles in
/-- **The two derived stalk functors differ by restriction of scalars.**  The derived stalk at `x`
over the local ring `𝒪_{X,x}` is the derived stalk over the `RingCat`-valued stalk of the sheaf of
rings, followed by restriction of scalars along `AlgebraicGeometry.ringCatStalkRingEquiv`.

This is `modulesRingCatStalkFunctorIso` carried along `mapDerivedCategoryIsoOfNatIso`, with
`mapDerivedCategoryCompIso` splitting the composite.  Both are available because every functor
occurring is presented at one spelling; see the implementation notes. -/
def derivedStalkSpellingFunctorIso :
    AlgebraicGeometry.derivedStalkFunctor x ≅
      AlgebraicGeometry.SheafOfModules.derivedStalkFunctor X.ringCatSheaf x ⋙
        (ModuleCat.restrictScalars.{u, u, u}
          (ringCatStalkRingEquiv x).symm.toRingHom).mapDerivedCategory :=
  (mapDerivedCategoryIsoOfNatIso _ _ (modulesRingCatStalkFunctorIso x)).symm ≪≫
    mapDerivedCategoryCompIso (modulesRingCatStalkFunctor x)
      (ModuleCat.restrictScalars.{u, u, u} (ringCatStalkRingEquiv x).symm.toRingHom)

/-! ### Exactness instances re-seated at the `structureSheafRing` spelling of the stalk ring

The source of restriction of scalars along `AlgebraicGeometry.ringCatStalkRingEquiv` is
`ModuleCat` of the stalk of `X.presheaf ⋙ forget₂ CommRingCat RingCat`, while the target of the
`RingCat`-valued germ map is `ModuleCat` of the stalk of the `structureSheafRing` of `X` — two
spellings of one ring.  In the composite the second wins, and at that spelling none of the
three exactness classes is found even though each is found at the first spelling; these three
re-seat them, by `inferInstanceAs` and nothing else.  The two for the germ map re-seat the `local`
instances of `ClosedImmersionStalkOnImage.lean`, which do not reach here. -/

/-- `Additive` for restriction of scalars along `ringCatStalkRingEquiv`, at the
`structureSheafRing` spelling of the stalk ring. -/
local instance additive_restrictScalarsRingSheafStalk (W : Scheme.{u}) (w : W) :
    (ModuleCat.restrictScalars.{u, u, u}
      (S := ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
        (structureSheafRing W.toRingedSpace).obj w))
      (ringCatStalkRingEquiv w).symm.toRingHom).Additive :=
  inferInstanceAs ((ModuleCat.restrictScalars.{u, u, u}
    (ringCatStalkRingEquiv w).symm.toRingHom).Additive)

/-- `PreservesFiniteLimits` for restriction of scalars along `ringCatStalkRingEquiv`, at the
`structureSheafRing` spelling of the stalk ring. -/
local instance preservesFiniteLimits_restrictScalarsRingSheafStalk (W : Scheme.{u}) (w : W) :
    PreservesFiniteLimits (ModuleCat.restrictScalars.{u, u, u}
      (S := ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
        (structureSheafRing W.toRingedSpace).obj w))
      (ringCatStalkRingEquiv w).symm.toRingHom) :=
  inferInstanceAs (PreservesFiniteLimits (ModuleCat.restrictScalars.{u, u, u}
    (ringCatStalkRingEquiv w).symm.toRingHom))

/-- `PreservesFiniteColimits` for restriction of scalars along `ringCatStalkRingEquiv`, at the
`structureSheafRing` spelling of the stalk ring. -/
local instance preservesFiniteColimits_restrictScalarsRingSheafStalk (W : Scheme.{u}) (w : W) :
    PreservesFiniteColimits (ModuleCat.restrictScalars.{u, u, u}
      (S := ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
        (structureSheafRing W.toRingedSpace).obj w))
      (ringCatStalkRingEquiv w).symm.toRingHom) :=
  inferInstanceAs (PreservesFiniteColimits (ModuleCat.restrictScalars.{u, u, u}
    (ringCatStalkRingEquiv w).symm.toRingHom))

/-- Restriction of scalars along the `RingCat`-valued germ map preserves finite limits. -/
local instance preservesFiniteLimits_restrictScalars_stalkRingMap'
    {Z X : AlgebraicGeometry.RingedSpace.{u, u}} (j : Z ⟶ X) (y : Z.carrier) :
    PreservesFiniteLimits (ModuleCat.restrictScalars.{u, u, u}
      (DCAG.RingedSpace.stalkRingMap j y).hom) :=
  DCAG.preservesFiniteLimits_restrictScalars (DCAG.RingedSpace.stalkRingMap j y)

/-- Restriction of scalars along the `RingCat`-valued germ map preserves finite colimits. -/
local instance preservesFiniteColimits_restrictScalars_stalkRingMap'
    {Z X : AlgebraicGeometry.RingedSpace.{u, u}} (j : Z ⟶ X) (y : Z.carrier) :
    PreservesFiniteColimits (ModuleCat.restrictScalars.{u, u, u}
      (DCAG.RingedSpace.stalkRingMap j y).hom) :=
  DCAG.preservesFiniteColimits_restrictScalars (DCAG.RingedSpace.stalkRingMap j y)

end AlgebraicGeometry

end

end
