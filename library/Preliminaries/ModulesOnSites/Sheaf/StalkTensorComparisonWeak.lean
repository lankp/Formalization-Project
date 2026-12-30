/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/StalkTensorComparisonWeak.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Colimits
public import Preliminaries.ModulesOnSites.Sheaf.StalkTensorComparison
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.ModulesOnSites.Flat

/-!
# Flatness of sheaves of modules on stalks, under weak sheafification

A sheaf of modules over a sheaf of commutative rings is flat if and only if its stalks at a
conservative family of points are flat modules, assuming only that weak sheafification of abelian
groups exists and that the weak equivalences are the locally bijective morphisms.

## Main results

* `DCAG.isFlat_iff_forall_isFlatModuleStalk_of_weakSheafify`: a sheaf of modules is flat if and
  only if its stalks at a conservative family of points are flat, under
  `HasWeakSheafify J AddCommGrpCat.{w}` and `J.WEqualsLocallyBijective AddCommGrpCat.{w}`.

## References

* [Stacks Project, Tag 05VC](https://stacks.math.columbia.edu/tag/05VC)
-/

@[expose] public section

open CategoryTheory

universe w v u

namespace DCAG

/-- A sheaf of modules is flat if and only if its stalks at a conservative family of points are
flat, assuming `HasWeakSheafify J AddCommGrpCat.{w}` and
`J.WEqualsLocallyBijective AddCommGrpCat.{w}`. -/
@[stacks 05VC, sga "4 V 1.6" "2)"]
theorem isFlat_iff_forall_isFlatModuleStalk_of_weakSheafify {C : Type u} [Category.{v} C]
    [LocallySmall.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
    {t : Type*} (p : t → J.Point.{w})
    (hp : (ObjectProperty.ofObj p).IsConservativeFamilyOfPoints) (O : Sheaf J CommRingCat.{w})
    (F : SheafOfModules.{w} (commRingSheafToRingSheaf O)) :
    AlgebraicGeometry.SheafOfModules.IsFlat F ↔ ∀ i, IsFlatModuleStalk (p i) O F := by
  let : HasSheafify J AddCommGrpCat.{w} :=
    AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  exact isFlat_iff_forall_isFlatModuleStalk O F p hp

end DCAG

end
