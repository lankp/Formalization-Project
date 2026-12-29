/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/ExtensionByZeroExactnessEssentiallySmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.Localization.RestrictionKInjectiveEssentiallySmall
public import Preliminaries.SitesAndSheaves.AbelianSheafificationExistence

/-!
# Exactness of extension by zero over a site with large objects

Let `(C, J)` be a site whose objects form a type in an arbitrary universe `c` while its
morphisms, its sheaf of rings `R` and its modules all live in one universe `u`, let `C` be
essentially `u`-small, and let `U` be an object of `C`. This file carries the two exactness
properties of extension by zero `j_{U!}` over to that configuration: that `j_{U!}` is exact
(Stacks 03DJ) and that it *reflects* exactness as well (Stacks 0E8G).

The single-universe versions of both statements concern a site whose objects, morphisms and
ring sections lie in one universe. The small étale ringed site of an algebraic space is an
`AlgebraicGeometry.RingedSite.{u + 1, u, u}` — its objects sit one universe above its
morphisms — so those statements cannot be instantiated at it; taking the object universe to be
`u + 1` here recovers exactly that configuration.

Exactness of `j_{U!}` in this setting is
`DCAG.Sites.ExtensionByZero.OfEssentiallySmall.extensionByZero_exact`.

## Implementation notes

Every proof here is the single-universe one, with its two inputs replaced by their essentially
small versions: `presheafRestrictionSheafIsRightAdjoint`, which is where essential smallness is
spent, and `extensionByZeroPresheafSectionIso`, the direct-sum formula of Stacks 03DI. Neither
exactness argument touches the universe of the objects of the site: right exactness is formal,
because `j_{U!}` is a left adjoint; left exactness is preservation of monomorphisms together
with preservation of cokernels; and the reflection is faithfulness, which comes from the unit
being a monomorphism, itself read off the direct-sum formula, whose index type `V ⟶ U` lies in
`Type u` whatever the universe of the objects.

`isZero_of_isZero_extensionByZero` is the reflection applied to the short complex `0 ⟶ M ⟶ 0`;
it is derived directly from the unit being a monomorphism rather than through
`extensionByZero_exact_iff`.

## References

* [Stacks Project, Tag 03DJ](https://stacks.math.columbia.edu/tag/03DJ)
* [Stacks Project, Tag 0E8G](https://stacks.math.columbia.edu/tag/0E8G)
* [Stacks Project, Tag 03DI](https://stacks.math.columbia.edu/tag/03DI)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.Sites.ExtensionByZero.OfEssentiallySmall

universe u c

variable {C : Type c} [Category.{u} C] [EssentiallySmall.{u} C]
  (J : GrothendieckTopology C) (R : Sheaf J RingCat.{u}) (U : C)
  [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Abelian presheaves on the slice site sheafify: `Over U` is essentially `u`-small because
`C` is and `C` is locally `u`-small. The module category of the slice site has to be abelian
for the exactness statements below to be about anything, and over a site with large objects
that is not an instance. -/
local instance sliceHasSheafify : HasSheafify (J.over U) AddCommGrpCat.{u} :=
  have := essentiallySmall_over U
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{u, _, _} (J.over U)

/-- On the slice site the maps of abelian presheaves inverted by sheafification are exactly the
locally bijective ones, again by essential smallness of `Over U`. -/
local instance sliceWEqualsLocallyBijective :
    (J.over U).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  have := essentiallySmall_over U
  .ofEssentiallySmall (J.over U)

/-- Restriction of presheaves of modules along `Over.forget U` is a right adjoint, restated in
the elaboration context of this file so that the instance the adjunctions below are formed
through is found by synthesis rather than carried by hand. Both spellings of the morphism of
presheaves of rings are needed: the sheaf-level adjunction of
`SheafOfModules.PullbackConstruction` asks for the one whose source is read off the sheaf
pushforward, which is not the spelling the statements about `R.over U` produce. -/
local instance presheafRestrictionIsRightAdjoint' :
    (PresheafOfModules.pushforward.{u} (F := Over.forget U)
      (𝟙 ((Over.forget U).op ⋙ R.obj))).IsRightAdjoint :=
  presheafRestrictionIsRightAdjoint U R.obj

/-- The same at the spelling that takes the identity morphism of `R.over U`. -/
local instance presheafRestrictionSheafIsRightAdjoint' :
    (PresheafOfModules.pushforward.{u} (F := Over.forget U) (R := R.obj)
      (S := (R.over U).obj)
      (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)).hom).IsRightAdjoint :=
  presheafRestrictionSheafIsRightAdjoint J R U

/-- Extension by zero preserves finite limits. -/
instance instPreservesFiniteLimitsExtensionByZero :
    PreservesFiniteLimits (SheafOfModules.pullback.{u}
      (F := Over.forget U) (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))) :=
  ((exactFunctor_iff _).mp (extensionByZero_exact J R U)).1

/-- **Restriction between slices is additive**, being computed on sections. -/
instance additive_overMap {V W : C} (p : W ⟶ V) :
    (SheafOfModules.overMap.{u} R p).Additive where
  map_add := by intros; ext; rfl

end DCAG.Sites.ExtensionByZero.OfEssentiallySmall

end
