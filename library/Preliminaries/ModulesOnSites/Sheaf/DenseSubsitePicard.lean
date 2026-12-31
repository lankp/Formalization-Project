/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DenseSubsitePicard.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.CohomologyOnSites.Torsors.PicardGroupOfARingedSite
public import Preliminaries.ModulesOnSites.DenseSubsiteRingedSite
public import Preliminaries.ModulesOnSites.Sheaf.DenseSubsiteSheafTensor

/-!
# Restriction of modules to a dense subsite is an equivalence

## References

* [Stacks Project, Tag 03DG](https://stacks.math.columbia.edu/tag/03DG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits DCAG.SheafOfModules

universe w u₁ v₁ u₂ v₂

namespace AlgebraicGeometry.RingedSite

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
  (X : RingedSite.{u₂, v₂, w}) (G : C ⥤ X.C) [G.IsDenseSubsite J X.J]

/-- Presheaves of abelian groups on the subsite have a sheafification. -/
instance hasWeakSheafify_denseRestrict [HasWeakSheafify J AddCommGrpCat.{w}] :
    HasWeakSheafify (denseRestrict J X G).J AddCommGrpCat.{w} :=
  inferInstanceAs (HasWeakSheafify J AddCommGrpCat.{w})

/-- Sheafification on the subsite inverts the locally bijective morphisms. -/
instance wEqualsLocallyBijective_denseRestrict
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}] :
    (denseRestrict J X G).J.WEqualsLocallyBijective AddCommGrpCat.{w} :=
  inferInstanceAs (J.WEqualsLocallyBijective AddCommGrpCat.{w})

/-- The Picard group of the subsite is an abelian group. -/
instance addCommGroupPicardGroupDenseRestrict [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}] :
    AddCommGroup (Picard.PicardGroup (denseRestrict J X G).O.obj
      (DCAG.SheafOfModules.Tensor.ringSheaf (denseRestrict J X G).O).property) :=
  DCAG.Cohomology.Torsors.Generators.picardGroupAddCommGroup (denseRestrict J X G)

/-- The restriction of sheaves of modules to a dense subsite. -/
abbrev denseRestrictModules :
    SheafOfModules.{w} (TensorSheafification.structureSheaf X.O.obj
        (DCAG.SheafOfModules.Tensor.ringSheaf X.O).property) ⥤
      SheafOfModules.{w} (TensorSheafification.structureSheaf (denseRestrict J X G).O.obj
        (DCAG.SheafOfModules.Tensor.ringSheaf (denseRestrict J X G).O).property) :=
  DCAG.DenseSubsiteModules.moduleRestriction J X.J G (DCAG.SheafOfModules.Tensor.ringSheaf X.O)

/-- Restriction to a dense subsite is faithful. -/
instance faithful_denseRestrictModules : (denseRestrictModules J X G).Faithful :=
  inferInstanceAs (DCAG.DenseSubsiteModules.moduleRestriction J X.J G
    (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).Faithful

/-- Restriction to a dense subsite is full. -/
instance full_denseRestrictModules : (denseRestrictModules J X G).Full :=
  inferInstanceAs (DCAG.DenseSubsiteModules.moduleRestriction J X.J G
    (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).Full

/-- Restriction to a dense subsite is essentially surjective, if it is an equivalence on sheaves of
abelian groups. -/
instance essSurj_denseRestrictModules
    [(G.sheafPushforwardContinuous AddCommGrpCat.{w} J X.J).IsEquivalence] :
    (denseRestrictModules J X G).EssSurj :=
  inferInstanceAs (DCAG.DenseSubsiteModules.moduleRestriction J X.J G
    (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).EssSurj

end AlgebraicGeometry.RingedSite
