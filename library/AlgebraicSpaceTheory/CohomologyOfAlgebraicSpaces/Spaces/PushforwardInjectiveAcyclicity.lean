/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PushforwardInjectiveAcyclicity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineChartCohomologyVanishing
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineMorphismCohomologyCollapse
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineMorphismCohomologyIso
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineMorphismHigherDirectImageVanishing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeRestrictionEtalePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InjectivePushforwardAcyclicity
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpacesEtaleEssentiallySmall
public import Preliminaries.CohomologyOnSites.Acyclicity.TotallyAcyclicAnySite
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedExactFunctor
public import Preliminaries.CohomologyOnSites.Acyclicity.TotallyAcyclicGlobalSections
public import Preliminaries.CohomologyOnSites.ObjectSections.DerivedSectionsVanishing
public import Preliminaries.MoreOnAlgebra.CompositeCollapse

/-!
# The direct image of an injective module along a morphism of algebraic spaces is acyclic

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` contained in a big fppf site
`B`, and let `𝓘` be an injective `𝒪_X`-module. This file proves that `f_*𝓘` has no higher
cohomology on `Y`: it is acyclic for the global sections functor of `𝒪_Y`-modules on the small
étale site of `Y`. That is Stacks 072Z read through part (3) of Stacks 0731, and it is exactly
`AlgebraicGeometry.Space.AcyclicPushforwardOfInjective`, the second input of the Leray collapse
`AlgebraicGeometry.Space.cohomologyCollapseIsoOfIsAffineHomOfChartwise`. With it and Stacks 073H,
Stacks 0D2U holds unconditionally.

## Main results

* `AlgebraicGeometry.Space.isTotallyAcyclic_modulePushforward_of_injective`: the abelian sheaf
  underlying `f_*𝓘` is totally acyclic — **Stacks 072Z** for the small étale ringed topoi of
  algebraic spaces.
* `AlgebraicGeometry.Space.acyclicPushforwardOfInjective`: **the hypothesis `h072Z`,
  discharged**, for every morphism of algebraic spaces.
* `AlgebraicGeometry.Space.cohomologyCollapseIsoOfIsAffineHomOfIsQuasicoherent`: the collapse
  isomorphism `H^i(X, 𝓕) = H^i(Y, f_*𝓕)` for an affine morphism `f` and a quasi-coherent `𝓕`,
  in every degree, with no hypothesis:
  `AlgebraicGeometry.Space.cohomologyCollapseIsoOfIsAffineHomOfChartwise` with both inputs
  discharged.

## Implementation notes

*Why the library's general form of Stacks 072Z does not apply.* The small étale site of an algebraic
space over a `Scheme.{u}` has its objects in `Type (u + 1)` and its morphisms, structure sheaf and
modules at `u`. `DCAG.Cohomology.isTotallyAcyclic_pushforwardModules_of_injective` needs a source
ringed topos with all three universes equal, and
`DCAG.Cohomology.isTotallyAcyclic_rightAcyclic_globalSections` needs a small site. Both
obstructions are removed without any universe transport:
`DCAG.Cohomology.isTotallyAcyclic_abelianPushforward_of_injective` is Stacks 072Z for a morphism
of topoi whose source site need not be small, and
`GlobalSectionsLargeSite.isZero_rightDerived_globalSectionsFunctor_of_isTotallyAcyclic`, in the
namespace `DCAG.Cohomology`, is part (3) of Stacks 0731 on such a site.

*The adjunction data.* `AlgebraicGeometry.Space.smallEtaleRingedToposHom` is an
`AlgebraicGeometry.RingedToposHom`, which records the structure map in its direct-image form
only. That is no obstruction: Stacks 072Z uses only the underlying morphism of topoi, with its
inverse image and the adjunction `f⁻¹ ⊣ f_*`, and that morphism of topoi,
`AlgebraicGeometry.Space.smallToposMorphismTypeU`, carries both. The sheaf of sets underlying
`f_*𝓘` is, on the nose, the direct image along it of the sheaf of sets underlying `𝓘`, so the
two abelian sheaves are identified by
`DCAG.Cohomology.abelianSheafNatIsoOfUnderlying` applied to the identity.

*Quasi-coherence.* The acyclicity of `f_*𝓘` holds for every morphism of algebraic spaces and
every injective `𝓘`. Quasi-coherence of `𝓕` enters the collapse isomorphism only through the
vanishing of the higher direct images, Stacks 073H,
`AlgebraicGeometry.Space.isZero_rightDerived_modulePushforward_of_isAffineHom_of_isQuasicoherent`.

## References

* [Stacks Project, Lemma 21.14.1 (Tag 072Z)](https://stacks.math.columbia.edu/tag/072Z)
* [Stacks Project, Lemma 21.14.3 (Tag 0731)](https://stacks.math.columbia.edu/tag/0731)
* [Stacks Project, Lemma 69.6.3 (Tag 0D2U)](https://stacks.math.columbia.edu/tag/0D2U)
* [Stacks Project, Lemma 69.3.3 (Tag 073H)](https://stacks.math.columbia.edu/tag/073H)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open DCAG.Cohomology.SiteModules DCAG.Topos.AbelianPushforward

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance] AlgebraicGeometry.Space.enoughInjectives_sheaf_smallEtale
  AlgebraicGeometry.Space.hasExt_sheaf_smallEtale
  AlgebraicGeometry.Space.enoughInjectives_sheaf_smallEtaleRingedSite
  AlgebraicGeometry.Space.hasExt_sheaf_smallEtaleRingedSite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- **The collapse of Stacks 0D2U, with no hypothesis.** Let `f : X ⟶ Y` be an affine morphism
of algebraic spaces over `S` and `𝓕` a quasi-coherent `𝒪_X`-module. Then the cohomology of `𝓕`
on `X` — computed as the derived functor of `Γ(Y, f_* −)` — is the cohomology of `f_*𝓕` on `Y`,
in every degree.

This is `AlgebraicGeometry.Space.cohomologyCollapseIsoOfIsAffineHomOfChartwise` with both of its
hypotheses discharged: the vanishing of the higher direct images is Stacks 073H,
`AlgebraicGeometry.Space.isZero_rightDerived_modulePushforward_of_isAffineHom_of_isQuasicoherent`,
and the acyclicity of the direct image of an injective is
`AlgebraicGeometry.Space.acyclicPushforwardOfInjective`. -/
def cohomologyCollapseIsoOfIsAffineHomOfIsQuasicoherent (f : X ⟶ Y)
    (hf : IsAffineHom B S hS f.hom) (F : Modules.{u, u} B S hS X.1 X.2)
    (hF : F.IsQuasicoherentOnSite) (i : ℕ) :
    have := hasInjectiveResolutions_modules B S hS X.1 X.2
    have := enoughInjectives_modules B S hS Y.1 Y.2
    (((modulePushforward B S hS f ⋙ globalSectionsFunctor.{u + 1, u, u, u}
          ((DCAG.SheafOfModules.Tensor.ringSheaf
            (smallEtaleRingedSite B S hS Y.1 Y.2).O))).rightDerived i).obj F ≅
      ((globalSectionsFunctor.{u + 1, u, u, u}
          ((DCAG.SheafOfModules.Tensor.ringSheaf
            (smallEtaleRingedSite B S hS Y.1 Y.2).O))).rightDerived i).obj
        ((modulePushforward B S hS f).obj F)) :=
  have := hasInjectiveResolutions_modules B S hS X.1 X.2
  have := enoughInjectives_modules B S hS Y.1 Y.2
  have := preservesFiniteLimits_globalSectionsFunctor_structureRingSheaf B S hS Y.1 Y.2
  DCAG.RightDerivedComp.objIsoOfAcyclicImage _ _
    (fun n hn => isZero_rightDerived_modulePushforward_of_isAffineHom_of_isQuasicoherent
      B S hS f hf F hF n hn)
    (acyclicPushforwardOfInjective B S hS f) i

end AlgebraicGeometry.Space
