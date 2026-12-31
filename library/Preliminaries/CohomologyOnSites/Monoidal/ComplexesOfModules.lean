/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Monoidal/ComplexesOfModules.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; shorter statements and docstrings.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
public import Preliminaries.DerivedCategories.KoszulSymmetric
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalSheafTensor
import Preliminaries.Tags.StacksAttribute

/-!
# Symmetric monoidal complexes of modules on a ringed site

The complexes of modules on a ringed site `(C, O)` form a symmetric monoidal category.  The tensor
product is the total complex of `- ⊗_O -`, and the unit is `O` in degree zero.

## Main definitions

* `DCAG.Cohomology.MonoidalComplexesOfModules.symmetricMonoidalComplexes`: this structure.

## References

* [Stacks Project, Tag 0FPQ](https://stacks.math.columbia.edu/tag/0FPQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe v u

namespace DCAG.Cohomology.MonoidalComplexesOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{max u v})

/-- The category `Mod(O)` of `O`-modules on the ringed site `(C, O)`. -/
abbrev Mod := SheafOfModules.{max u v} (DCAG.SheafOfModules.Tensor.ringSheaf R)

/-- The category `Comp(Mod(O))` of cochain complexes of `O`-modules. -/
abbrev Complexes := CochainComplex (Mod R) ℤ

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor

local instance : HasWeakSheafify J AddCommGrpCat.{max u v} := inferInstance

local instance : J.WEqualsLocallyBijective AddCommGrpCat.{max u v} := inferInstance

/-- `Mod(O)` is monoidal. -/
@[instance_reducible] local instance monoidalMod : MonoidalCategory (Mod R) :=
  SheafOfModules.monoidalCategorySheafTensor R

/-- A symmetric monoidal structure on the complexes of `O`-modules whose tensor product is the
total complex of `- ⊗_O -` and whose unit is `O` in degree zero. -/
structure SymmetricMonoidalComplexes where
  /-- The monoidal structure. -/
  monoidal : MonoidalCategory (Complexes R)
  /-- The symmetry. -/
  symmetric : SymmetricCategory (Complexes R)
  /-- The tensor product is the total complex of `- ⊗_O -`. -/
  tensor_eq_total : curriedTensor (Complexes R) =
    DCAG.SheafOfModules.Tensor.tensorComplex R
  /-- The unit is `O` in degree zero. -/
  unit_eq_structureSheaf : 𝟙_ (Complexes R) = (CochainComplex.singleFunctor (Mod R) 0).obj
    (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf R))

/-- The complexes of modules on a ringed site form a symmetric monoidal category, whose tensor
product is the total complex of `- ⊗_O -`. -/
@[stacks 0FPQ, sga "4 XVII 4.1.6" "⊗ on complexes"]
def symmetricMonoidalComplexes : SymmetricMonoidalComplexes R where
  monoidal := inferInstance
  symmetric := CochainComplex.symmetricCategory (Mod R)
  tensor_eq_total := rfl
  unit_eq_structureSheaf := rfl

/-- The monoidal structure on the complexes of modules on a ringed site. -/
@[instance_reducible]
def cochainComplexMonoidalCategory : MonoidalCategory (Complexes R) :=
  (symmetricMonoidalComplexes R).monoidal

end DCAG.Cohomology.MonoidalComplexesOfModules

end
