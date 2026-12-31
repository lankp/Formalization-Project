/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/ExtensionByZeroExactnessEssentiallySmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.Localization.RestrictionKInjectiveEssentiallySmall
public import Preliminaries.ModulesOnSites.Sheaf.OverFiniteFree

/-!
# Extension by zero over an essentially small site preserves finite limits

Let `(C, J)` be an essentially `u`-small site with objects in an arbitrary universe, and `U` an
object of `C`. The étale site of an algebraic space is an example with objects in `Type (u + 1)`.

## Main results

* `DCAG.Sites.ExtensionByZero.OfEssentiallySmall.instPreservesFiniteLimitsExtensionByZero`:
  extension by zero from `C/U` preserves finite limits.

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

/-- Abelian presheaves on the slice site have a sheafification. -/
local instance sliceHasSheafify : HasSheafify (J.over U) AddCommGrpCat.{u} :=
  have := essentiallySmall_over U
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{u, _, _} (J.over U)

/-- On the slice site, sheafification inverts exactly the locally bijective maps of abelian
presheaves. -/
local instance sliceWEqualsLocallyBijective :
    (J.over U).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  have := essentiallySmall_over U
  .ofEssentiallySmall (J.over U)

/-- Restriction of presheaves of modules along `Over.forget U` is a right adjoint. -/
local instance presheafRestrictionIsRightAdjoint' :
    (PresheafOfModules.pushforward.{u} (F := Over.forget U)
      (𝟙 ((Over.forget U).op ⋙ R.obj))).IsRightAdjoint :=
  presheafRestrictionIsRightAdjoint U R.obj

/-- Restriction of presheaves of modules over the underlying presheaf of `R` is a right adjoint. -/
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

end DCAG.Sites.ExtensionByZero.OfEssentiallySmall

end
