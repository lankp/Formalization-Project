/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; the cartesian structure on sheaves of sets is a file of its
own.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Sites.Limits

/-!
# The cartesian structure on sheaves of sets

The category of sheaves of sets on a site is symmetric monoidal by its finite products.  The
instances are those of the scope `DCAG.SheafLimitsProd`.

## Main definitions

* `DCAG.sheafCartesian`: the cartesian monoidal structure.
* `DCAG.sheafBraided`: its symmetry.
-/

@[expose] public section

universe v u w

namespace DCAG

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- Finite products `⨯` make the category of sheaves of sets cartesian monoidal. -/
@[instance_reducible]
noncomputable def sheafCartesian : CartesianMonoidalCategory (Sheaf J (Type w)) :=
  .ofHasFiniteProducts

/-- The monoidal structure underlying `sheafCartesian`. -/
@[instance_reducible]
noncomputable def sheafMonoidal : MonoidalCategory (Sheaf J (Type w)) :=
  (sheafCartesian J).toMonoidalCategory

/-- The tensor data underlying `sheafCartesian`. -/
@[instance_reducible]
noncomputable def sheafMonoidalStruct : MonoidalCategoryStruct (Sheaf J (Type w)) :=
  (sheafMonoidal J).toMonoidalCategoryStruct

/-- Products of sheaves of sets for `sheafCartesian` are symmetric. -/
@[instance_reducible]
noncomputable def sheafBraided : @BraidedCategory (Sheaf J (Type w)) _ (sheafMonoidal J) :=
  @BraidedCategory.ofCartesianMonoidalCategory _ _ (sheafCartesian J)

scoped[DCAG.SheafLimitsProd] attribute [instance high] DCAG.sheafCartesian
  DCAG.sheafMonoidal DCAG.sheafMonoidalStruct DCAG.sheafBraided

end DCAG
