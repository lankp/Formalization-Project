/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModelPseudoCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleModelDerivedEquivalence
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Preliminaries.CohomologyOnSites.PseudoCoherent.BoundedAboveApproximations
public import Preliminaries.CohomologyOnSites.PseudoCoherent.PseudoCoherenceAlongAnEquivalence
public import Preliminaries.CohomologyOnSites.PseudoCoherent.TriangulatedSubcategory
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.FiniteFreeSummands
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Locality

/-!
# Pseudo-coherent and bounded below complexes on the small model of an algebraic space

## Main results

* `AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleModelDerivedEquivalence_functor_obj`,
  `AlgebraicGeometry.Space.isBoundedBelow_smallEtaleModelDerivedEquivalence_functor_obj`: the
  equivalence of the derived categories of an algebraic space and of the small model of its étale
  site preserves pseudo-coherent and bounded below objects.

## References

* [Stacks Project, Tag 08FT](https://stacks.math.columbia.edu/tag/08FT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (X : AlgebraicSpaces B S hS)

/-- The equivalence of derived categories with the model preserves pseudo-coherent objects. -/
theorem isPseudoCoherent_smallEtaleModelDerivedEquivalence_functor_obj
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hE : RingedSite.IsPseudoCoherent (smallEtaleRingedSite B S hS X.1 X.2) E) :
    RingedSite.IsPseudoCoherent (smallEtaleModelRingedSite B S hS X.1 X.2)
      ((smallEtaleModelDerivedEquivalence B S hS X).functor.obj E) :=
  (RingedSite.isPseudoCoherent_iff_forall_isPseudoCoherentFrom _ _).2 fun n =>
    RingedSite.isPseudoCoherentFrom_mapDerivedCategory_pushforwardEquivalenceOfIsIso
      (X := smallEtaleModelRingedSite B S hS X.1 X.2) (Y := smallEtaleRingedSite B S hS X.1 X.2)
      (smallEtaleModelEquivalence B S hS X.1)
      (hfun := smallEtaleModelRingedSite_functor_isContinuous B S hS X.1 X.2)
      (hinv := smallEtaleModelRingedSite_inverse_isContinuous B S hS X.1 X.2)
      (𝟙 _) (hρ := IsIso.id _) E n
      ((RingedSite.isPseudoCoherent_iff_forall_isPseudoCoherentFrom _ _).1 hE n)

/-- The equivalence of derived categories with the model preserves objects that are bounded below.
-/
theorem isBoundedBelow_smallEtaleModelDerivedEquivalence_functor_obj
    (K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hK : DerivedCategoryB.IsBoundedBelow K) :
    DerivedCategoryB.IsBoundedBelow
      ((smallEtaleModelDerivedEquivalence B S hS X).functor.obj K) := by
  obtain ⟨n₀, hn₀⟩ := hK
  exact ⟨n₀, fun n hn => ((DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso
    (smallEtaleModelModulesEquivalence B S hS X).functor n).app K).isZero_iff.mpr
      ((smallEtaleModelModulesEquivalence B S hS X).functor.map_isZero (hn₀ n hn))⟩

end AlgebraicGeometry.Space

end
