/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NoetherianCoherator/DerivedExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffinePushforwardQuasicoherentUnconditional
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoheratorFlatPushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesGlobalSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentSeparator
public import Preliminaries.Injectives.KInjective.FunctorialResolution
public import Preliminaries.Injectives.Spaltenstein.RightDerivedFunctor

/-!
# The right derived extension of the direct image on quasi-coherent modules

Let `f : X ⟶ Y` be a morphism of algebraic spaces whose direct image preserves
quasi-coherence.  The category `QCoh(𝒪_X)` is Grothendieck abelian (Stacks 077V), so every
complex of quasi-coherent modules has a K-injective resolution (Stacks 079P), and the direct image
`f_* : QCoh(𝒪_X) ⥤ QCoh(𝒪_Y)` has a total right derived functor
`Φ : D(QCoh(𝒪_X)) ⥤ D(QCoh(𝒪_Y))`.

This file builds `Φ`, and reduces the commutativity of the square

`D(QCoh(𝒪_X)) ⟶ D_QCoh(𝒪_X) ⟶^{Rf_*} D(𝒪_Y)`,
`D(QCoh(𝒪_X)) ⟶^{Φ} D(QCoh(𝒪_Y)) ⟶ D_QCoh(𝒪_Y) ⟶ D(𝒪_Y)`

to the invertibility of the comparison `f_* I ⟶ Rf_* I` at complexes `I` of quasi-coherent modules
with injective terms.  Both composites of the square are then right derived functors of the one
functor `K(QCoh(𝒪_X)) ⥤ D(𝒪_Y)` given by termwise direct image followed by forgetting
quasi-coherence, and they are identified by the uniqueness of right derived functors.

## Implementation notes

The square is stated after the fully faithful inclusion `D_QCoh(𝒪_Y) ⥤ D(𝒪_Y)`, so that `Rf_*`
may be an arbitrary right derived functor of the direct image of all modules; this is the same
arrangement as `AlgebraicGeometry.Space.derivedQuasicoherentComparisonSquare`.  The comparison
functors are those of Stacks 08F1,
`AlgebraicGeometry.Space.quasicoherentDerivedComparisonSchemeUniverse`, which is stated in the
standard model of the derived categories; that is why this file installs
`HasDerivedCategory.standard`, as the file of Stacks 08F1 does.

## References

* [Stacks Project, Tag 09TM](https://stacks.math.columbia.edu/tag/09TM)
* [Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
* [Stacks Project, Tag 077V](https://stacks.math.columbia.edu/tag/077V)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A natural transformation of functors on the homotopy category of complexes of
quasi-coherent modules is invertible at every K-injective complex as soon as it is invertible at
the complexes with injective terms: a K-injective complex is homotopy equivalent to its chosen
K-injective resolution, whose terms are injective. -/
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
