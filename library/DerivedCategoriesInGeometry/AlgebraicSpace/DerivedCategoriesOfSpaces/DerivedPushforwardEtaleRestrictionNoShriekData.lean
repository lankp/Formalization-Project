/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/DerivedPushforwardEtaleRestrictionNoShriekData.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModuleExtensionByZeroExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.DerivedPushforwardEtaleRestriction
import Preliminaries.Tags.StacksAttribute

/-!
# The derived direct image commutes with étale restriction

For a cartesian square of algebraic spaces with `g : Y' ⟶ Y` étale and base change `i : X' ⟶ X` of
`g`, restriction along `g` of the derived direct image along `f` is the derived direct image along
`f'` of the restriction along `i`: `(Rf_*E)|_{Y'} ≅ Rf'_*(E|_{X'})`. Restriction along an étale
morphism preserves K-injective complexes.

## Main results

* `AlgebraicGeometry.Space.isKInjective_etaleModulePullback_of_isEtale`: restriction along an
  étale morphism of algebraic spaces preserves K-injective complexes.

## References

* [Stacks Project, Tag 08GE](https://stacks.math.columbia.edu/tag/08GE)
* [Stacks Project, Tag 08FI](https://stacks.math.columbia.edu/tag/08FI)
* [Stacks Project, Tag 03DJ](https://stacks.math.columbia.edu/tag/03DJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance] etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

/-- Restriction of modules along an étale morphism `f : X ⟶ Y` of algebraic spaces carries a
K-injective complex of `𝒪_Y`-modules to a K-injective complex of `𝒪_X`-modules. -/
theorem isKInjective_etaleModulePullback_of_isEtale
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    (I : CochainComplex (Modules.{u, u} B S hS Y.1 Y.2) ℤ) (hI : I.IsKInjective) :
    CochainComplex.IsKInjective
      (((etaleModulePullback.{u, u} B S hS f hf).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I) :=
  isKInjective_etaleModulePullback B S hS f hf (etaleModuleLowerShriekAdjunction B S hS f hf) I hI

end AlgebraicGeometry.Space

end
