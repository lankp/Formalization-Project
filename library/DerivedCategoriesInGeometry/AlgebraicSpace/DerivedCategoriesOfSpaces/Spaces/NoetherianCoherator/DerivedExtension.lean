/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NoetherianCoherator/DerivedExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineDirectImageQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedModulePushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesGlobalSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentSeparator
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentSheavesAbelian
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.Injectives.DerivedCategory.ArbitraryModel
public import Preliminaries.Injectives.KInjective.FunctorialResolution
public import Preliminaries.Injectives.Spaltenstein.RightDerivedFunctor
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeBridge
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import SchemeTheory.ProEtaleCohomology.Spaces.ProetaleComparison

/-!
# K-injective complexes of quasi-coherent modules

## Main results

* `isIso_app_quotient_quasicoherentSheaves_of_isKInjective_of_termwise_injective`: a natural
  transformation on complexes of quasi-coherent modules that is an isomorphism at the complexes with
  injective terms is one at the K-injective complexes.

## References

* [Stacks Project, Tag 09TM](https://stacks.math.columbia.edu/tag/09TM)
* [Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `α` be a natural transformation of functors on the homotopy category of complexes of
quasi-coherent modules. If `α` is an isomorphism at every complex with injective terms, then it is
one at every K-injective complex. -/
theorem isIso_app_quotient_quasicoherentSheaves_of_isKInjective_of_termwise_injective
    (Z : AlgebraicSpaces B S hS) {H : Type*} [Category* H]
    {F₁ F₂ : HomotopyCategory (QuasicoherentSheaves.{u, u} B S hS Z.1 Z.2) (ComplexShape.up ℤ) ⥤ H}
    (τ : F₁ ⟶ F₂)
    (hτ : ∀ K : CochainComplex (QuasicoherentSheaves.{u, u} B S hS Z.1 Z.2) ℤ,
      (∀ n, Injective (K.X n)) →
        IsIso (τ.app ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K)))
    (I : CochainComplex (QuasicoherentSheaves.{u, u} B S hS Z.1 Z.2) ℤ) (hI : I.IsKInjective) :
    IsIso (τ.app ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)) := by
  have := quasicoherentSheaves_isGrothendieckAbelian B S hS Z.1 Z.2
  have := hI
  have : ((𝟭 (CochainComplex (QuasicoherentSheaves.{u, u} B S hS Z.1 Z.2) ℤ)).obj I).IsKInjective :=
    hI
  have hq : IsIso ((HomotopyCategory.quotient (QuasicoherentSheaves.{u, u} B S hS Z.1 Z.2)
      (ComplexShape.up ℤ)).map
        ((DCAG.Injectives.kInjectiveResolutionInclusion _).app I)) :=
    HomotopyCategory.quotient_inverts_homotopyEquivalences _ _ _
      ((CochainComplex.IsKInjective.quasiIso_iff
        ((DCAG.Injectives.kInjectiveResolutionInclusion _).app I)).1 inferInstance)
  exact (τ.isIso_app_iff_of_iso (asIso ((HomotopyCategory.quotient _ _).map
    ((DCAG.Injectives.kInjectiveResolutionInclusion _).app I)))).2
      (hτ _ fun _ => inferInstance)

end AlgebraicGeometry.Space

end
