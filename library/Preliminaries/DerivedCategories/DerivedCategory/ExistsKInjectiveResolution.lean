/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/ExistsKInjectiveResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Injective.InjectiveObject
public import Mathlib.CategoryTheory.Preadditive.Injective.LiftingProperties
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.Injectives.KInjective.Enlargement
public import Preliminaries.Injectives.KInjective.FunctorialResolution

/-!
# K-injective resolutions in a Grothendieck abelian category

## Main results

* `DCAG.Cohomology.moduleExistsKInjectiveResolution`: every complex in a Grothendieck abelian
  category has a quasi-isomorphism to a K-injective complex.

## References

* [Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
-/

@[expose] public section

open CategoryTheory

namespace DCAG.Cohomology

/-- Every complex in a Grothendieck abelian category has a quasi-isomorphism to a K-injective
complex. -/
theorem moduleExistsKInjectiveResolution (A : Type*) [Category A] [Abelian A]
    [IsGrothendieckAbelian A] (K : CochainComplex A ℤ) :
    ∃ (I : CochainComplex A ℤ) (f : K ⟶ I), I.IsKInjective ∧ QuasiIso f :=
  ⟨(DCAG.Injectives.kInjectiveResolutionFunctor A).obj K,
    (DCAG.Injectives.kInjectiveResolutionInclusion A).app K, inferInstance, inferInstance⟩

end DCAG.Cohomology
