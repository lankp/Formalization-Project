/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/ProjectionFormulaCoproducts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Sites.Continuous.PullbackOfRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafPullbackUnitSections
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.Bicategory.Modification.Lax
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Limits.FormalCoproducts.Basic
public import Mathlib.CategoryTheory.LocallyCartesianClosed.Over
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Preliminaries.Categories.Adjunction.ConjugateNaturality
public import Preliminaries.Categories.Adjunction.ProjectionFormulaMapEquivalence
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackExistence
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackTensorOfToposHom
public import Preliminaries.CohomologyOnSites.DerivedPullback.PullbackTensorComplex
public import Preliminaries.CohomologyOnSites.DerivedTensor.BraidingNatIso
public import Preliminaries.CohomologyOnSites.DerivedTensor.CanonicalBifunctorComparison
public import Preliminaries.CohomologyOnSites.DerivedTensor.ProjectionFormula
public import Preliminaries.CohomologyOnSites.DerivedTensor.RightUnitorNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorHomAdjunction
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectComplexes
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.TensorOfStrictlyPerfectComplexes
public import Preliminaries.CohomologyOnSites.TorAmplitude.FlatRepresentatives
public import Preliminaries.DerivedCategories.ComponentwiseInvertibility
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedComplexInduction
public import Preliminaries.ModulesOnSites.FlatTensorProduct
public import Preliminaries.ModulesOnSites.LocallyRingedSites.Morphisms
public import Preliminaries.ModulesOnSites.RingedToposSiteHomOfRingedSite
public import Preliminaries.ModulesOnSites.Sheaf.FlatRetract
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraUnitEssentiallySmall
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardEssentialSurjectivity
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.Sites.Localization.RingedSiteMorphismLocalization
public import Preliminaries.ModulesOnSites.TensorUnit
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits
public import Preliminaries.SheavesOfModules.Duality.RightUnitorCoherenceInvariance
public import Preliminaries.SheavesOfModules.Quasicoherent
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproducts
public import Preliminaries.SitesAndSheaves.SemiRepresentable.PushPullNaturality
public import SchemeTheory.Schemes.TopoiBridge.ClosedImmersion

/-!
# The derived tensor product on a ringed site preserves colimits

On a ringed site the functor `- ⊗^L B` on the derived category is left adjoint to `RSheafHom(B, -)`,
so it commutes with the colimits that exist, in particular with direct sums.

## Main results

* `DCAG.Cohomology.ProjectionFormulaCoproducts.preservesColimitsOfSize_tensor_flip_obj`: the
  statement.

## References

* [Stacks Project, Tag 0B56](https://stacks.math.columbia.edu/tag/0B56)
* [Stacks Project, Tag 08IN](https://stacks.math.columbia.edu/tag/08IN)
* [Stacks Project, Tag 08J8](https://stacks.math.columbia.edu/tag/08J8)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPullbackPushforwardAdjunction
open DCAG.DerivedTensor.RingedSite

namespace DCAG.Cohomology.ProjectionFormulaCoproducts

universe u

attribute [local instance] HasDerivedCategory.standard

section Site

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [∀ (K L : CochainComplex (Modules X.O) ℤ),
    HomologicalComplex.HasMapBifunctor K L (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]

/-- `- ⊗^L B` commutes with colimits: it is left adjoint to `RSheafHom(B, -)`. -/
theorem preservesColimitsOfSize_tensor_flip_obj (B : DerivedModules X.O) :
    PreservesColimitsOfSize.{u, u} ((derivedTensorProductFunctor X.O).flip.obj B) := by
  have : PreservesColimitsOfSize.{u, u} (RingedSite.derivedTensorRight X B) :=
    (RingedSite.derivedTensorSheafHomAdjunction X B).leftAdjoint_preservesColimits
  exact preservesColimits_of_natIso
    (show RingedSite.derivedTensorRight X B ≅ (derivedTensorProductFunctor X.O).flip.obj B from
    NatIso.ofComponents (fun A => ((RingedSite.derivedTensorFunctorIso X).app A).app B)
      (fun g =>
        NatTrans.congr_app ((RingedSite.derivedTensorFunctorIso X).hom.naturality g) B))

end Site

end DCAG.Cohomology.ProjectionFormulaCoproducts

end
