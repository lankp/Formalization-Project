/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/Monoidal/CurriedTensorCoproducts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Sites.Continuous.PullbackOfRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.Categories.Monoidal.InvertibleObjectShift
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaQCohCoproducts
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorCoproducts
public import Preliminaries.ModulesOnSites.LocallyRingedSites.Morphisms
public import Preliminaries.ModulesOnSites.RingedToposSiteHomOfRingedSite
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.Sites.Localization.RingedSiteMorphismLocalization
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.CurriedTensorCommShift
public import SchemeTheory.CohomologyOfSchemes.Devissage
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.MeromorphicQuasicoherent.Product

/-!
# Tensor products of complexes and direct sums

Let `A` be an abelian monoidal category such that `M ⊗ -` preserves direct sums for every object `M`
of `A`. Then `K ⊗ -` preserves direct sums for every complex `K`, and `K ⊗ᴸ -` does for every object
`K` of `D(A)`.

## Main results

* `CochainComplex.KFlatMonoidal.preservesColimitsOfShape_discrete_tensorLeft_cochainComplex`:
  the tensor product of complexes.
* `CochainComplex.KFlatMonoidal.preservesColimitsOfShape_discrete_derivedMonoidal_tensorLeft`:
  the derived tensor product.

## References

* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CochainComplex.KFlatBifunctor

universe w v u

namespace CochainComplex.KFlatMonoidal

variable (A : Type u) [Category.{v} A] [Abelian A] [MonoidalCategory A]
  [(curriedTensor A).Additive] [∀ X : A, ((curriedTensor A).obj X).Additive]
  [∀ (X₁ X₂ : GradedObject ℤ A), GradedObject.HasTensor X₁ X₂]
  [∀ X₁ : A, PreservesColimit (Functor.empty.{0} A) ((curriedTensor A).obj X₁)]
  [∀ X₂ : A, PreservesColimit (Functor.empty.{0} A) ((curriedTensor A).flip.obj X₂)]
  [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ A, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A, GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A, GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

/-- The functor `K ⊗ -` on complexes is the total complex of the tensor bifunctor at `K`. -/
theorem tensorLeft_eq_map₂HomologicalComplex_obj (K : CochainComplex A ℤ) :
    tensorLeft K =
      ((curriedTensor A).map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)).obj K :=
  rfl

/-- If `M ⊗ -` preserves direct sums for every object `M` of `A`, then `K ⊗ -` does for every
complex `K`. -/
theorem preservesColimitsOfShape_discrete_tensorLeft_cochainComplex
    (J : Type*) [HasCoproducts.{0} A] [HasColimitsOfShape (Discrete J) A]
    [∀ M : A, PreservesColimitsOfShape (Discrete J) (tensorLeft M)]
    (K : CochainComplex A ℤ) :
    PreservesColimitsOfShape (Discrete J) (tensorLeft K) := by
  rw [tensorLeft_eq_map₂HomologicalComplex_obj]
  open DCAG.Cohomology in
  exact ProjectionFormulaQCohCoproducts.preservesColimitsOfShape_map₂HomologicalComplex_obj
    (curriedTensor A) K

section Derived

variable [HasDerivedCategory.{w} A] [SymmetricCategory (CochainComplex A ℤ)]
  (hres : ∀ G : CochainComplex A ℤ, ∃ (P : CochainComplex A ℤ) (f : P ⟶ G),
    CochainComplex.KFlatBifunctor.KFlat (curriedTensor A) P ∧ QuasiIso f)
  (J : Type*) [HasCoproducts.{0} A] [HasColimitsOfShape (Discrete J) A]
  [∀ M : A, PreservesColimitsOfShape (Discrete J) (tensorLeft M)]
  [HasColimitsOfShape (Discrete J) (CochainComplex A ℤ)]
  [PreservesColimitsOfShape (Discrete J) (DerivedCategory.Q (C := A))]

include hres in
/-- If `M ⊗ -` preserves direct sums for every object `M` of `A`, then `K ⊗ᴸ -` does for every
object `K` of `D(A)`. -/
theorem preservesColimitsOfShape_discrete_derivedMonoidal_tensorLeft
    (K : DerivedCategory A) :
    letI := kFlatQ_isLocalization (curriedTensor A) hres
    letI := derivedMonoidal A hres
    PreservesColimitsOfShape (Discrete J) (tensorLeft K) := by
  let : ∀ P : CochainComplex A ℤ, PreservesColimitsOfShape (Discrete J) (tensorLeft P) :=
    fun P ↦ preservesColimitsOfShape_discrete_tensorLeft_cochainComplex A J P
  exact preservesColimitsOfShape_tensorLeft A hres K J

end Derived

end CochainComplex.KFlatMonoidal

end
