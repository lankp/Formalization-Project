/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Monoidal/DerivedCategoryModelComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.Monoidal.DerivedCategory
public import Preliminaries.DerivedCategories.DerivedCategory.Monoidal.ModelComparisonMonoidal
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.ModelComparisonLocalizedMonoidal

/-!
# The monoidal derived category of a ringed site does not depend on the model

For two models `h₁`, `h₂` of `D(Mod(O))` and a functor `Φ : D₁ ⥤ D₂` compatible with the
localization functors, `Φ` is monoidal for the derived monoidal structures
`DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal` at the two models.

## Main definitions

* `DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidalModelComparison`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe d₁ d₂ u

namespace DCAG.SheafOfModules.DerivedMonoidal

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor
  CochainComplex.symmetricCategory

variable {C : Type u} [SmallCategory.{u} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u})
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (h₁ : HasDerivedCategory.{d₁} (Mod R)) (h₂ : HasDerivedCategory.{d₂} (Mod R))
  (Φ : @DerivedCategory (Mod R) _ _ h₁ ⥤ @DerivedCategory (Mod R) _ _ h₂)
  (e : @DerivedCategory.Qh (Mod R) _ _ h₁ ⋙ Φ ≅ @DerivedCategory.Qh (Mod R) _ _ h₂)

/-- **A comparison of two models of `D(Mod(O))` is monoidal** for the derived tensor product of
Tag 0FPT at both models. -/
@[instance_reducible]
def derivedMonoidalModelComparison :
    letI := @derivedMonoidal C _ J R _ _ h₁
    letI := @derivedMonoidal C _ J R _ _ h₂
    Φ.Monoidal :=
  CochainComplex.KFlatMonoidal.modelComparisonMonoidal h₁ h₂ (exists_kFlat_resolution R) Φ e

end DCAG.SheafOfModules.DerivedMonoidal

end
