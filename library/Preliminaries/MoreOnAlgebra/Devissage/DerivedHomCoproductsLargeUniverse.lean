/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Devissage/DerivedHomCoproductsLargeUniverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.Perfect.CompactObjectAnyModel
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDuality
public import Preliminaries.DerivedCategories.RightAdjointCoproducts
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Preliminaries.MoreOnAlgebra.Perfect.LargeUniverse
import all Preliminaries.MoreOnAlgebra.Perfect.Characterizing

/-!
# Perfect complexes in a larger universe

The functor `ULift` from modules to modules in a larger universe preserves perfect complexes and
perfect modules.

## Main results

* `DCAG.Perfect.isPerfect_uliftFunctor`: the statement for complexes.
* `DCAG.Perfect.isPerfectModule_ulift`: the statement for modules.

## References

* [Stacks Project, Tag 07LT](https://stacks.math.columbia.edu/tag/07LT)
* [Stacks Project, Tag 0BZD](https://stacks.math.columbia.edu/tag/0BZD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Functor CategoryTheory.ObjectProperty

universe u v w w' u'

namespace DCAG.Perfect

/-- The image of a perfect complex in a larger universe is perfect. -/
theorem isPerfect_uliftFunctor {R : Type u} [CommRing R]
    [HasDerivedCategory.{w} (ModuleCat.{u'} R)]
    [HasDerivedCategory.{w'} (ModuleCat.{max u' v} R)]
    {K : DerivedCategory (ModuleCat.{u'} R)} (hK : IsPerfect K) :
    IsPerfect ((ModuleCat.uliftFunctor.{v, u'} R).mapDerivedCategory.obj K) := by
  obtain ⟨P, a, b, ha, hb, hf, hp, ⟨ei⟩⟩ := hK
  let F := ModuleCat.uliftFunctor.{v, u'} R
  have := ha
  have := hb
  refine ⟨(F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P, a, b, inferInstance, inferInstance,
    ?_, ?_, ⟨F.mapDerivedCategory.mapIso ei ≪≫ F.mapDerivedCategoryFactors.app P⟩⟩
  · intro i
    have := hf i
    exact Module.Finite.equiv (ULift.moduleEquiv (R := R) (M := P.X i)).symm
  · intro i
    have := hp i
    exact Module.Projective.of_equiv (ULift.moduleEquiv (R := R) (M := P.X i)).symm

/-- A perfect module is perfect in a larger universe. -/
theorem isPerfectModule_ulift {R : Type u} [CommRing R] (M : Type u')
    [AddCommGroup M] [Module R M]
    [HasDerivedCategory.{w} (ModuleCat.{u'} R)]
    [HasDerivedCategory.{w'} (ModuleCat.{max u' v} R)]
    (hM : IsPerfectModule (R := R) M) :
    IsPerfectModule (R := R) (ULift.{v} M) :=
  isPerfect_of_iso
    (((ModuleCat.uliftFunctor.{v, u'} R).mapDerivedCategorySingleFunctor 0).app
      (ModuleCat.of R M)).symm
    (isPerfect_uliftFunctor.{u, v} hM)

end DCAG.Perfect
