/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/InternalHomCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Linear.Yoneda
public import Preliminaries.DifferentialGradedAlgebra.Module.HomCohomologyNatural
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedRestriction
public import Preliminaries.DifferentialGradedAlgebra.Module.InternalHomFunctor
public import Preliminaries.Tags.StacksAttribute

/-!
# The cohomology of the internal hom

For a differential graded `(A, B)`-bimodule `N` and a right differential graded `B`-module `P` the
isomorphism `H^0(Hom^•_B(N, P)) ≅ Hom_{K(B, d)}(N, P)` is natural in `P`.

## Main definitions

* `DifferentialGradedModule.homCohomologyZeroFunctorIso`: the isomorphism of functors on
  differential graded `B`-modules
* `DifferentialGradedModule.homCohomologyZeroNatIso`: the isomorphism of functors on `K(B, d)`

## References

* [Stacks Project, Tag 09LC](https://stacks.math.columbia.edu/tag/09LC)
* [Stacks Project, Tag 0FQQ](https://stacks.math.columbia.edu/tag/0FQQ)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] (A B : DifferentialGradedAlgebra R)
  (N : DifferentialGradedModule B) (L : BimoduleStructure A B N)
  {P P' : DifferentialGradedModule B}

/-- The internal hom functor acts on homogeneous maps by composition, on elements. -/
theorem homModuleFunctor_map_homogeneousEquiv_apply (h : P ⟶ P') (q : ℤ)
    (v : ((homModuleFunctor A B N L).obj P).grading q) {p : ℤ} (x : N.grading p) :
    (((homModulePresentation A B N L P').homogeneousEquiv q
        (((homModuleFunctor A B N L).map h).gradedMap q v)).1 x : P'.M) =
      h.toFun (((((homModulePresentation A B N L P).homogeneousEquiv q v).1 x) : P.M)) := by
  have key := homPostcompHomogeneousMap_apply A B N L (homModulePresentation A B N L P)
    (homModulePresentation A B N L P') 0 q (cocycleOfHom B h).1 v
  have hv : (((homModuleFunctor A B N L).map h).gradedMap q v).val =
      (((homModulePresentation A B N L P').homogeneousEquiv (0 + q)).symm
        (homogeneousMapComp B (rfl : (0 : ℤ) + q = 0 + q) (cocycleOfHom B h).1
          ((homModulePresentation A B N L P).homogeneousEquiv q v))).val := key
  refine (homogeneousEquiv_val_apply_congr (homModulePresentation A B N L P')
    (show q = 0 + q by lia) _ _ hv x).trans ?_
  exact LinearMap.congr_fun (congrArg Subtype.val (LinearEquiv.apply_symm_apply
    ((homModulePresentation A B N L P').homogeneousEquiv (0 + q)) _)) x

/-- The internal hom functor acts on homogeneous maps by composition. -/
theorem homModuleFunctor_map_homogeneousEquiv (h : P ⟶ P') (q : ℤ)
    (v : ((homModuleFunctor A B N L).obj P).grading q) :
    (homModulePresentation A B N L P').homogeneousEquiv q
        (((homModuleFunctor A B N L).map h).gradedMap q v) =
      homogeneousMapComp B (zero_add q) (cocycleOfHom B h).1
        ((homModulePresentation A B N L P).homogeneousEquiv q v) :=
  homogeneousMap_ext fun _p x ↦ homModuleFunctor_map_homogeneousEquiv_apply A B N L h q v x

/-- The homomorphism `N ⟶ P'` of the image of a cocycle of `Hom^•_B(N, P)` of degree zero is the
homomorphism of the cocycle followed by `h`. -/
theorem homOfCocycle_cocyclesEquiv_gradedCocyclesMap (h : P ⟶ P')
    (c : ((homModuleFunctor A B N L).obj P).gradedCocycles 0) :
    homOfCocycle B ((homModulePresentation A B N L P').cocyclesEquiv 0
        (gradedCocyclesMap ((homModuleFunctor A B N L).map h) 0 c)) =
      homOfCocycle B ((homModulePresentation A B N L P).cocyclesEquiv 0 c) ≫ h := by
  refine Hom.ext ?_
  have hval := homModuleFunctor_map_homogeneousEquiv A B N L h 0 (c : _)
  change ((homModulePresentation A B N L P').homogeneousEquiv 0
      (((homModuleFunctor A B N L).map h).gradedMap 0 (c : _))).1 = _
  exact congrArg Subtype.val hval

/-- The isomorphism `H^0(Hom^•_B(N, -)) ≅ Hom_{K(B, d)}(N, -)` of functors on right differential
graded `B`-modules. -/
def homCohomologyZeroFunctorIso :
    homModuleFunctor A B N L ⋙ gradedCohomologyFunctor A 0 ≅
      toHomotopyCategory B ⋙ (linearCoyoneda R (HomotopyCategory B)).obj
        (Opposite.op ((toHomotopyCategory B).obj N)) :=
  NatIso.ofComponents
    (fun P ↦ (homModulePresentation A B N L P).gradedCohomologyZeroEquiv.toModuleIso)
    fun {P P'} h ↦ by
      refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
      induction z using Submodule.Quotient.induction_on with
      | H c =>
        change (toHomotopyCategory B).map (homOfCocycle B
            ((homModulePresentation A B N L P').cocyclesEquiv 0
              (gradedCocyclesMap ((homModuleFunctor A B N L).map h) 0 c))) =
          (toHomotopyCategory B).map (homOfCocycle B
            ((homModulePresentation A B N L P).cocyclesEquiv 0 c)) ≫ (toHomotopyCategory B).map h
        rw [homOfCocycle_cocyclesEquiv_gradedCocyclesMap, Functor.map_comp]

/-- The restriction to differential graded modules of the identification on the homotopy
category. -/
def homCohomologyZeroRestrictedIso :
    toHomotopyCategory B ⋙ (homHomotopyCategoryFunctor A B N L ⋙
        degreeZeroHomologyOnHomotopy A) ≅
      toHomotopyCategory B ⋙ (linearCoyoneda R (HomotopyCategory B)).obj
        (Opposite.op ((toHomotopyCategory B).obj N)) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (homHomotopyDescent N L) (degreeZeroHomologyOnHomotopy A) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (homModuleFunctor A B N L) (degreeZeroHomologyOnHomotopyIso A) ≪≫
    Functor.isoWhiskerLeft (homModuleFunctor A B N L) (gradedCohomologyFunctorIso A 0) ≪≫
    homCohomologyZeroFunctorIso A B N L

/-- The isomorphism `H^0(Hom^•_B(N, -)) ≅ Hom_{K(B, d)}(N, -)` of functors on `K(B, d)`. -/
@[stacks 09LC "degree-zero cohomology of the internal hom, functorially"]
def homCohomologyZeroNatIso :
    homHomotopyCategoryFunctor A B N L ⋙ degreeZeroHomologyOnHomotopy A ≅
      (linearCoyoneda R (HomotopyCategory B)).obj
        (Opposite.op ((toHomotopyCategory B).obj N)) :=
  CategoryTheory.Quotient.natIsoLift _ (homCohomologyZeroRestrictedIso A B N L)

end DifferentialGradedModule

end
