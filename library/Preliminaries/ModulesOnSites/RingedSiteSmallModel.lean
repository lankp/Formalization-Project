/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/RingedSiteSmallModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.DenseSubsiteModules

/-!
# A small model of an essentially small ringed site

Let `X` be a ringed site whose category is essentially small, with morphisms and rings of sections
in `Type u`. The étale site of an algebraic space is an example with objects in `Type (u + 1)`.

## Main definitions

* `AlgebraicGeometry.RingedSite.smallModel`: an equivalent ringed site with objects in `Type u`.
* `AlgebraicGeometry.RingedSite.smallModelModulesEquiv`: the equivalence of the categories of
  sheaves of modules.

## References

* [Stacks Project, Tag 03A0](https://stacks.math.columbia.edu/tag/03A0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.DenseSubsiteModules

universe c u

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{c, u, u}) [EssentiallySmall.{u} X.C]

/-- The equivalence of the category of `X` with a small model. -/
abbrev smallModelEquiv : X.C ≌ SmallModel.{u} X.C :=
  equivSmallModel.{u} X.C

/-- The topology on the small model that is induced by that of `X`. -/
abbrev smallModelTopology : GrothendieckTopology (SmallModel.{u} X.C) :=
  (smallModelEquiv X).inverse.inducedTopology X.J

/-- The restriction of the structure sheaf of `X` to the small model. -/
abbrev smallModelStructureSheaf : Sheaf (smallModelTopology X) CommRingCat.{u} :=
  ((smallModelEquiv X).inverse.sheafPushforwardContinuous CommRingCat.{u}
    (smallModelTopology X) X.J).obj X.O

/-- The small model of `X`, a ringed site with objects in `Type u`. -/
abbrev smallModel : RingedSite.{u, u, u} where
  C := SmallModel.{u} X.C
  J := smallModelTopology X
  O := smallModelStructureSheaf X

/-- A category with limits has the limits that compute right Kan extensions along the equivalence
with the small model. -/
instance hasLimitsOfShape_structuredArrow_smallModelEquiv_inverse_op
    (W : X.Cᵒᵖ) (A : Type (u + 1)) [Category.{u} A] [HasLimits A] :
    HasLimitsOfShape (StructuredArrow W (smallModelEquiv X).inverse.op) A :=
  have : EssentiallySmall.{u} (StructuredArrow W (smallModelEquiv X).inverse.op) :=
    inferInstance
  hasLimitsOfShape_of_essentiallySmall _ _

/-- Restriction to the small model is an equivalence of the categories of sheaves of modules. -/
def smallModelModulesEquiv :
    SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) ≌
      SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (smallModel X).O) :=
  moduleRestrictionEquivalence.{u} (smallModelTopology X) X.J (smallModelEquiv X).inverse
    (DCAG.SheafOfModules.Tensor.ringSheaf X.O)

end AlgebraicGeometry.RingedSite

end
