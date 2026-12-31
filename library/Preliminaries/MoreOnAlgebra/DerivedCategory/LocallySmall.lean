/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/LocallySmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedTriangulated
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Injective.InjectiveObject
public import Mathlib.CategoryTheory.Preadditive.Injective.LiftingProperties
public import Preliminaries.DerivedCategories.BrownRepresentability
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.Injectives.DerivedCategory.Existence
public import Preliminaries.Injectives.KInjective.Enlargement
public import Preliminaries.MoreOnAlgebra.KFlat.FilteredColimitShifts
import Mathlib.CategoryTheory.Localization.FiniteProducts

/-!
# The locally small derived category of sheaves of modules

Let `C` be a Grothendieck abelian category that is locally small in the universe `w`. It has a
derived category with morphisms in `w`. This file names it for modules over a ring, for sheaves of
modules on a site and for modules on a scheme, and shows that derived categories of Grothendieck
abelian categories have coproducts indexed by the types in `w`.

## Main definitions

* `ModuleCat.hasDerivedCategory`, `SheafOfModules.hasDerivedCategory`,
  `AlgebraicGeometry.Scheme.Modules.hasDerivedCategory`: the derived categories with morphisms in
  `Type u`.

## Main results

* `DCAG.SmallDerivedCategory.hasCoproducts_derivedCategory`: the derived category of a Grothendieck
  abelian category has coproducts.

## Implementation notes

Brown representability (Stacks 0A8G) needs coproducts indexed by the types in the universe of the
morphisms. So it applies to the derived categories defined here, but not to the standard ones, with
morphisms in `Type (u + 1)`. The definitions are not global instances: a file chooses its derived
category by `attribute [local instance]` or by `open scoped DCAG.SmallDerivedModel`.

## References

* [Stacks Project, Tag 079Q](https://stacks.math.columbia.edu/tag/079Q)
* [Stacks Project, Tag 07D9](https://stacks.math.columbia.edu/tag/07D9)
* [Stacks Project, Tag 0A8G](https://stacks.math.columbia.edu/tag/0A8G)
* [M. Hovey, *Model category structures on chain complexes of sheaves*][hovey-2001]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
  CategoryTheory.Pretriangulated Opposite

universe w' w v u

namespace DCAG.SmallDerivedCategory

variable (C : Type u) [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]
  [HasDerivedCategory.{w'} C]

/-- The localization functor of a Grothendieck abelian category preserves coproducts indexed by the
types in `w`, for every choice of the derived category. -/
theorem derivedCategoryQ_preservesCoproducts (J : Type w) :
    PreservesColimitsOfShape (Discrete J) (DerivedCategory.Q (C := C)) :=
  DerivedCategory.preservesColimitsOfShape_discrete_Q C J

/-- The derived category of a Grothendieck abelian category has coproducts indexed by a type in `w`.
-/
theorem hasColimitsOfShape_discrete_derivedCategory (J : Type w) :
    HasColimitsOfShape (Discrete J) (DerivedCategory C) := by
  have := derivedCategoryQ_preservesCoproducts C J
  refine ⟨fun F ↦ ?_⟩
  let K : Discrete J ⥤ CochainComplex C ℤ :=
    Discrete.functor fun j ↦ DerivedCategory.Q.objPreimage (F.obj ⟨j⟩)
  have : HasColimit (K ⋙ DerivedCategory.Q) := inferInstance
  exact hasColimit_of_iso (F := K ⋙ DerivedCategory.Q)
    (Discrete.natIso fun j ↦ (DerivedCategory.Q.objObjPreimageIso (F.obj j)).symm)

/-- The derived category of a Grothendieck abelian category has coproducts indexed by the types in
`w`. -/
theorem hasCoproducts_derivedCategory : HasCoproducts.{w} (DerivedCategory C) := fun J ↦
  hasColimitsOfShape_discrete_derivedCategory C J

end DCAG.SmallDerivedCategory

/-! ### Modules over a ring -/

namespace ModuleCat

/-- The derived category of modules over a ring, with morphisms in `Type u`. -/
abbrev hasDerivedCategory {R : Type u} [Ring R] : HasDerivedCategory.{u} (ModuleCat.{u} R) :=
  DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian _

end ModuleCat

/-! ### Sheaves of modules on a site -/

namespace SheafOfModules

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})

/-- The derived category of sheaves of modules on a site, with morphisms in `Type u`. -/
abbrev hasDerivedCategory : HasDerivedCategory.{u} (SheafOfModules.{u} R) :=
  DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian _

attribute [local instance] hasDerivedCategory

/-- The derived category of sheaves of modules has coproducts indexed by a type in `Type u`. -/
instance hasColimitsOfShape_discrete_derivedCategory (I : Type u) :
    HasColimitsOfShape (Discrete I) (DerivedCategory (SheafOfModules.{u} R)) :=
  DCAG.SmallDerivedCategory.hasColimitsOfShape_discrete_derivedCategory _ I

end SheafOfModules

/-! ### Sheaves of modules on a scheme -/

namespace AlgebraicGeometry.Scheme.Modules

variable (X : Scheme.{u})

/-- The derived category of `𝒪_X`-modules, with morphisms in `Type u`. -/
abbrev hasDerivedCategory : HasDerivedCategory.{u} X.Modules :=
  DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian _

attribute [local instance] hasDerivedCategory

/-- The derived category of `𝒪_X`-modules has coproducts indexed by a type in `Type u`. -/
instance hasColimitsOfShape_discrete_derivedCategory (I : Type u) :
    HasColimitsOfShape (Discrete I) (DerivedCategory X.Modules) :=
  DCAG.SmallDerivedCategory.hasColimitsOfShape_discrete_derivedCategory _ I

end AlgebraicGeometry.Scheme.Modules

/-! ### The locally small derived categories as scoped instances

After `open scoped DCAG.SmallDerivedModel` the three derived categories of this file are instances.
-/
namespace DCAG.SmallDerivedModel

attribute [scoped instance] ModuleCat.hasDerivedCategory SheafOfModules.hasDerivedCategory
  AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

end DCAG.SmallDerivedModel
