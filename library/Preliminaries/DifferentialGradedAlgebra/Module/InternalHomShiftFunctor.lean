/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/InternalHomShiftFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.InternalHomCohomology
public import Preliminaries.DifferentialGradedAlgebra.Module.InternalHomShift
public import Preliminaries.DifferentialGradedAlgebra.Module.Triangulated
public import Preliminaries.Tags.StacksAttribute

/-!
# The internal hom functor commutes with the shift

For a differential graded `(A, B)`-bimodule `N` the isomorphism
`Hom^•_B(N, P)[k] ≅ Hom^•_B(N, P[k])` is natural in the right differential graded `B`-module `P`.

## Main definitions

* `DifferentialGradedModule.homModuleFunctorShiftIso`: the isomorphism of functors

## References

* [Stacks Project, Tag 0FQR](https://stacks.math.columbia.edu/tag/0FQR)
* [Stacks Project, Tag 0FQQ](https://stacks.math.columbia.edu/tag/0FQQ)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] (A B : DifferentialGradedAlgebra R)
  (N : DifferentialGradedModule B) (L : BimoduleStructure A B N)
  {P P' : DifferentialGradedModule B}

/-- The isomorphism `Hom^•_B(N, P)[k] ≅ Hom^•_B(N, P[k])` is natural in `P`. -/
theorem homPresentationShiftIso_naturality (h : P ⟶ P') (k : ℤ) :
    (shiftFunctor A k).map ((homModuleFunctor A B N L).map h) ≫
        (homPresentationShiftIso A B N L P' k).hom =
      (homPresentationShiftIso A B N L P k).hom ≫
        (homModuleFunctor A B N L).map ((shiftFunctor B k).map h) := by
  refine Hom.ext_of_grading fun n f ↦ ?_
  let H := homModulePresentation A B N L (shift P' k)
  let f' : (homModulePresentation A B N L P).module.grading (n + k) := ⟨f.1, f.2⟩
  let α := (homModuleFunctor A B N L).map h
  let β := (homModuleFunctor A B N L).map ((shiftFunctor B k).map h)
  let φ := (homPresentationShiftIso A B N L P k).hom
  let φ' := (homPresentationShiftIso A B N L P' k).hom
  refine H.coe_eq_of_homogeneousEquiv rfl
    ⟨φ'.toFun (α.toFun f.1), φ'.map_grading n _ (α.map_grading (n + k) f.1 f.2)⟩
    ⟨β.toFun (φ.toFun f.1), β.map_grading n _ (φ.map_grading n f.1 f.2)⟩ fun p x ↦ ?_
  refine (homPresentationShiftIso_apply A B N L P' k n p (α.gradedMap (n + k) f') x).trans ?_
  refine (homModuleFunctor_map_homogeneousEquiv_apply A B N L h (n + k) f' x).trans ?_
  refine .trans ?_ (homModuleFunctor_map_homogeneousEquiv_apply A B N L ((shiftFunctor B k).map h)
    n (φ.gradedMap n f) x).symm
  exact (congrArg h.toFun (homPresentationShiftIso_apply A B N L P k n p f' x)).symm

/-- The isomorphism `Hom^•_B(N, P)[k] ≅ Hom^•_B(N, P[k])` of functors of `P`. -/
def homModuleFunctorShiftIso (k : ℤ) :
    homModuleFunctor A B N L ⋙ CategoryTheory.shiftFunctor (DifferentialGradedModule A) k ≅
      CategoryTheory.shiftFunctor (DifferentialGradedModule B) k ⋙ homModuleFunctor A B N L :=
  NatIso.ofComponents (fun P ↦ homPresentationShiftIso A B N L P k)
    fun h ↦ homPresentationShiftIso_naturality A B N L h k

end DifferentialGradedModule

end
