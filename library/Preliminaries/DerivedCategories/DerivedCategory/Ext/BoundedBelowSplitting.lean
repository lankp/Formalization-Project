/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/Ext/BoundedBelowSplitting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.TruncationLevelHomology
public import Preliminaries.DerivedCategories.Duality.CompactGeneration.HomologyDirectSums
public import Preliminaries.DerivedCategories.Elementary

/-!
# The cohomology of an object placed in a single degree

## Main results

* `isZero_homologyFunctor_obj_singleFunctor_obj`: an object placed in degree `j` has no cohomology
  in the degrees `i ≠ j`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w w' w'' v u

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w'} C]

/-- An object placed in degree `j ≠ i` has no cohomology in degree `i`. -/
private theorem isZero_homologyFunctor_obj_singleFunctor_obj_aux (A : C) {i j : ℤ}
    (hij : j ≠ i) : IsZero ((homologyFunctor C i).obj ((singleFunctor C j).obj A)) := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact isZero_of_isLE _ j i hlt
  · exact isZero_of_isGE _ j i hgt

variable [HasExt.{w''} C]

omit [HasExt C] in
/-- An object placed in degree `j ≠ i` has no cohomology in degree `i`. -/
theorem isZero_homologyFunctor_obj_singleFunctor_obj (A : C) {i j : ℤ} (hij : j ≠ i) :
    IsZero ((homologyFunctor C i).obj ((singleFunctor C j).obj A)) :=
  isZero_homologyFunctor_obj_singleFunctor_obj_aux A hij

end DerivedCategory
