/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/LocallyBijectiveUniverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.AbelianSheafificationExistence
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Sheafification above the universe of the site

A site that is essentially small in the universe `z`, with morphisms in the universe `v`, has
sheafification of presheaves of abelian groups in the universe `max v z`, which need not contain
the universe of its objects.

## Main results

* `CategoryTheory.essentiallySmall_lift`: an essentially `z`-small category is essentially
  `max z t`-small.
* `CategoryTheory.hasSheafify_addCommGrpCat_of_essentiallySmall`: sheafification of abelian
  presheaves with sections in `max v z`.

## References

* [Stacks Project, Tag 00WI](https://stacks.math.columbia.edu/tag/00WI)
* [Stacks Project, Tag 00ZS](https://stacks.math.columbia.edu/tag/00ZS)
-/

@[expose] public section

universe t z u₁ v₁

namespace CategoryTheory

/-- An essentially `z`-small category is essentially `max z t`-small. -/
theorem essentiallySmall_lift (C : Type u₁) [Category.{v₁} C] [EssentiallySmall.{z} C] :
    EssentiallySmall.{max z t} C :=
  EssentiallySmall.mk' ((equivSmallModel C).trans
    (AsSmall.equiv : SmallModel.{z} C ≌ AsSmall.{t} (SmallModel.{z} C)))

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C) [EssentiallySmall.{z} C]

/-- On a site that is essentially `z`-small, presheaves of abelian groups in the universe `max v₁ z`
have a sheafification that preserves finite limits. -/
@[sga "3 IV 4.3.16" "partial"]
theorem hasSheafify_addCommGrpCat_of_essentiallySmall :
    HasSheafify J AddCommGrpCat.{max v₁ z} :=
  have : EssentiallySmall.{max v₁ z} C := essentiallySmall_lift C
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{max v₁ z, v₁, u₁} J

end CategoryTheory
