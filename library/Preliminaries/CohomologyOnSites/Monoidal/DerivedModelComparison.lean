/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Monoidal/DerivedModelComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.Monoidal.DerivedCategory
public import Preliminaries.DerivedCategories.DerivedCategory.Monoidal.ModelComparisonMonoidal

/-!
# The derived tensor product does not depend on the model of `D(Mod(O))`

For a ringed site `(C, O)` the monoidal structure
`DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal` of [Stacks, Tag 0FPT] is defined at any
chosen model of the derived category `D(Mod(O))`. The comparison equivalence
`DCAG.Perfect.derivedEquivalence` of two models is a strong monoidal functor for the two
structures.

## Main definitions

* `DCAG.SheafOfModules.DerivedMonoidal.modelEquivMonoidal` — the comparison is monoidal.

## References

* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory DCAG.DerivedModel

universe w w' u

namespace DCAG.SheafOfModules.DerivedMonoidal

variable {C : Type u} [SmallCategory.{u} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u})
variable [HasSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor
  CochainComplex.symmetricCategory

/-- **The comparison of two models of `D(Mod(O))` is a strong monoidal functor** for the derived
tensor products `DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal` at the two models. -/
@[instance_reducible]
def modelEquivMonoidal (h₁ : HasDerivedCategory.{w} (Mod R))
    (h₂ : HasDerivedCategory.{w'} (Mod R)) :
    @Functor.Monoidal _ _ (@derivedMonoidal _ _ _ R _ _ h₁) _ _ (@derivedMonoidal _ _ _ R _ _ h₂)
      (Perfect.derivedEquivalence h₁ h₂).functor :=
  modelEquivFunctorMonoidal (exists_kFlat_resolution R) h₁ h₂

end DCAG.SheafOfModules.DerivedMonoidal

end
