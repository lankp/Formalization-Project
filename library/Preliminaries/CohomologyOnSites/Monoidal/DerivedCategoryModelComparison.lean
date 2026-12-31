/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Monoidal/DerivedCategoryModelComparison.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/Monoidal/DerivedModelComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; two files joined; for sites with
objects in any universe; docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.ModelComparisonLocalizedMonoidal

/-!
# The monoidal derived category of a ringed site does not depend on the model

Two models of the derived category `D(O)` of a ringed site are equivalent. The equivalence is
monoidal for the derived tensor products.

## Main definitions

* `DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidalModelComparison`,
  `DCAG.SheafOfModules.DerivedMonoidal.modelEquivMonoidal`: this monoidal structure.

## References

* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe d₁ d₂ c u

namespace DCAG.SheafOfModules.DerivedMonoidal

variable {C : Type c} [Category.{u} C] {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{u})
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  CochainComplex.symmetricCategory

variable (h₁ : HasDerivedCategory.{d₁} (Mod R)) (h₂ : HasDerivedCategory.{d₂} (Mod R))

/-- A functor between two models of `D(O)` that commutes with the localization functors is monoidal
for the derived tensor product. -/
@[instance_reducible]
def derivedMonoidalModelComparison
    (Φ : @DerivedCategory (Mod R) _ _ h₁ ⥤ @DerivedCategory (Mod R) _ _ h₂)
    (e : @DerivedCategory.Qh (Mod R) _ _ h₁ ⋙ Φ ≅ @DerivedCategory.Qh (Mod R) _ _ h₂) :
    letI := @derivedMonoidal C _ J R _ _ h₁
    letI := @derivedMonoidal C _ J R _ _ h₂
    Φ.Monoidal :=
  CochainComplex.KFlatMonoidal.modelComparisonMonoidal h₁ h₂ (exists_kFlat_resolution R) Φ e

/-- The equivalence of two models of `D(O)` is monoidal for the derived tensor product. -/
@[instance_reducible]
def modelEquivMonoidal :
    @Functor.Monoidal _ _ (@derivedMonoidal _ _ _ R _ _ h₁) _ _ (@derivedMonoidal _ _ _ R _ _ h₂)
      (Perfect.derivedEquivalence h₁ h₂).functor :=
  modelEquivFunctorMonoidal (exists_kFlat_resolution R) h₁ h₂

end DCAG.SheafOfModules.DerivedMonoidal

end
