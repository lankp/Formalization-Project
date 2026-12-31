/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/DerivedTensorFlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.TensorComplex.Monoidal
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.MoreOnAlgebra.KFlat.Flat
public import Preliminaries.MoreOnAlgebra.KFlat.LargeUniverse

/-!
# Flat modules in degree zero

A flat module, placed in degree zero, is a K-flat complex.

## References

* [Stacks Project, Tag 06Y1](https://stacks.math.columbia.edu/tag/06Y1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CochainComplex.DerivedTensor

/-- A flat module, placed in degree zero, is a K-flat complex. -/
theorem kFlat_single_of_flat {A : Type u} [CommRing A] (M : ModuleCat.{u} A) [Module.Flat A M] :
    CochainComplex.KFlat.{u, u} ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj M) := by
  have (i : ℤ) :
      Module.Flat A (((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj M).X i) := by
    by_cases hi : i = 0
    · subst hi
      exact .of_linearEquiv (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).toLinearEquiv
    · have := ModuleCat.subsingleton_of_isZero
        (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M i hi)
      infer_instance
  exact CochainComplex.KFlat.kFlat_of_flat.{u, u} _ 0

end CochainComplex.DerivedTensor
