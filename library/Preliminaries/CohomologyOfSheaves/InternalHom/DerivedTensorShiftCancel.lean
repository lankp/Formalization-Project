/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorShiftCancel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Monoidal.InvertibleObjectShift
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedMonoidalStructure
public import Preliminaries.CohomologyOfSheaves.InternalHom.MonoidalStructure
public import Preliminaries.CohomologyOnSites.Monoidal.DerivedCategory
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.CurriedTensorCommShift

/-!
# The derived tensor product commutes with the shift

## Main definitions

* `DCAG.SheafOfModules.DerivedMonoidal.commShiftDerivedTensorLeft`,
  `DCAG.SheafOfModules.DerivedMonoidal.commShiftDerivedTensorRight`: on the derived category of a
  ringed site, the functors `K ⊗^L -` and `- ⊗^L L` commute with the shift.

## References

* [Stacks Project, Tag 0FPG](https://stacks.math.columbia.edu/tag/0FPG)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

namespace DCAG.SheafOfModules.DerivedMonoidal

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor
  CochainComplex.symmetricCategory

universe d

variable {C : Type u} [SmallCategory.{u} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u})
variable [HasSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasDerivedCategory.{d} (Mod R)]

/-- The functor `K ⊗^L -` on the derived category of a ringed site commutes with the shift. -/
@[instance_reducible]
def commShiftDerivedTensorLeft (K : DerivedModules R) :
    letI := derivedMonoidal R
    (MonoidalCategory.tensorLeft K).CommShift ℤ :=
  CochainComplex.KFlatMonoidal.derivedMonoidalTensorLeftCommShift (Mod R)
    (exists_kFlat_resolution R) K

/-- The functor `- ⊗^L L` on the derived category of a ringed site commutes with the shift. -/
@[instance_reducible]
def commShiftDerivedTensorRight (L : DerivedModules R) :
    letI := derivedMonoidal R
    (MonoidalCategory.tensorRight L).CommShift ℤ :=
  CochainComplex.KFlatMonoidal.derivedMonoidalTensorRightCommShift (Mod R)
    (exists_kFlat_resolution R) L

end DCAG.SheafOfModules.DerivedMonoidal

end
