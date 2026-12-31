/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechSpectralSequence/SequenceAndSecondPage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Preliminaries.Categories.Abelian.DeltaFunctor.ComponentIso
public import Preliminaries.Categories.Abelian.DeltaFunctor.Transport
public import Preliminaries.Categories.Abelian.RightDerivedPostcompose
public import Preliminaries.CohomologyOfSheaves.CechOfPresheavesOfModules.TermFunctorExactness
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Convergence
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Functoriality
public import Preliminaries.HomologicalAlgebra.Homology.AlternatingCofaceMapComplex
public import Preliminaries.HomologicalAlgebra.Homology.SpectralSequence.Tower
public import Preliminaries.ModulesOnSites.Sheaf.GrothendieckAbelian

/-!
# Extension by zero of complexes is exact

## Main results

* `ComplexShape.Embedding.extendFunctor_preservesLimitsOfShape`,
  `ComplexShape.Embedding.extendFunctor_preservesColimitsOfShape`: the extension by zero along an
  embedding of complex shapes preserves the limits and colimits that exist in the target category.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ComplexShape.Embedding

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c')
  (C : Type*) [Category* C] [Preadditive C] [HasZeroObject C]

/-- Extension by zero along an embedding of complex shapes preserves the limits of every shape that
the target category has. -/
instance extendFunctor_preservesLimitsOfShape
    (J : Type*) [Category* J] [HasLimitsOfShape J C] :
    PreservesLimitsOfShape J (e.extendFunctor C) :=
  HomologicalComplex.preservesLimitsOfShape_of_eval _ fun i' ↦ by
    by_cases h : ∃ i, e.f i = i'
    · obtain ⟨i, hi⟩ := h
      exact preservesLimitsOfShape_of_natIso (e.extendFunctorCompEvalIso C hi).symm
    · refine Functor.preservesLimitsOfShape_of_isZero _ ?_ _
      rw [Functor.isZero_iff]
      exact fun K ↦ K.isZero_extend_X e i' (by tauto)

/-- Extension by zero along an embedding of complex shapes preserves the colimits of every shape
that the target category has. -/
instance extendFunctor_preservesColimitsOfShape
    (J : Type*) [Category* J] [HasColimitsOfShape J C] :
    PreservesColimitsOfShape J (e.extendFunctor C) :=
  HomologicalComplex.preservesColimitsOfShape_of_eval _ fun i' ↦ by
    by_cases h : ∃ i, e.f i = i'
    · obtain ⟨i, hi⟩ := h
      exact preservesColimitsOfShape_of_natIso (e.extendFunctorCompEvalIso C hi).symm
    · refine Functor.preservesColimitsOfShape_of_isZero _ ?_ _
      rw [Functor.isZero_iff]
      exact fun K ↦ K.isZero_extend_X e i' (by tauto)

/-- Extension by zero along a complex-shape embedding preserves finite limits. -/
instance extendFunctor_preservesFiniteLimits [HasFiniteLimits C] :
    PreservesFiniteLimits (e.extendFunctor C) :=
  ⟨by intros; infer_instance⟩

/-- Extension by zero along a complex-shape embedding preserves finite colimits. -/
instance extendFunctor_preservesFiniteColimits [HasFiniteColimits C] :
    PreservesFiniteColimits (e.extendFunctor C) :=
  ⟨by intros; infer_instance⟩

end ComplexShape.Embedding

end
