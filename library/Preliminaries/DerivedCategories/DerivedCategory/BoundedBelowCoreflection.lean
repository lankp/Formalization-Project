/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/BoundedBelowCoreflection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowNaturalTransformations
public import Preliminaries.DerivedCategories.DerivedCategory.TruncGELTSingle
public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology

/-!
# The functor on bounded below derived categories induced by an exact functor

## Main results

* `CategoryTheory.Functor.isGE_obj_mapDerivedCategory`: an exact functor carries `D^{≥ n}` into
  `D^{≥ n}`.
* `CategoryTheory.Functor.isTriangulated_mapDerivedCategoryPlus`: the functor that it induces on
  bounded below derived categories is triangulated.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated

universe v u v' u'

namespace CategoryTheory.Functor

section Exact

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- An exact functor carries `D^{≥ n}` into `D^{≥ n}`. -/
theorem isGE_obj_mapDerivedCategory (X : DerivedCategory C) (n : ℤ) (hX : X.IsGE n) :
    (F.mapDerivedCategory.obj X).IsGE n := by
  rw [DerivedCategory.isGE_iff]
  intro i hi
  exact (F.map_isZero ((DerivedCategory.isGE_iff X n).1 hX i hi)).of_iso
    ((F.mapDerivedCategoryHomologyIso i).app X)

/-- The functor that an exact functor induces on bounded below derived categories commutes with the
shift. -/
noncomputable instance instCommShiftMapDerivedCategoryPlus :
    (F.mapDerivedCategoryPlus).CommShift ℤ := by
  dsimp only [Functor.mapDerivedCategoryPlus]
  infer_instance

/-- The functor that an exact functor induces on bounded below derived categories is triangulated.
-/
instance isTriangulated_mapDerivedCategoryPlus :
    (F.mapDerivedCategoryPlus).IsTriangulated := by
  dsimp only [Functor.mapDerivedCategoryPlus]
  infer_instance

end Exact

end CategoryTheory.Functor

end
