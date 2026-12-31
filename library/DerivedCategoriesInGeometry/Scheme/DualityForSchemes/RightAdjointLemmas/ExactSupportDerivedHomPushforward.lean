/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RightAdjointLemmas/ExactSupportDerivedHomPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportDerived
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedComposition
public import Preliminaries.Injectives.KInjective.RightDerivedCriterion
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CohomologyOfSheaves.HomComplexAndStrictPerfection.InternalHomComplex
public import Preliminaries.DerivedCategories.ComponentIso
public import Preliminaries.HomologicalAlgebra.Homology.QuasiIso

/-!
# Sheaf Hom with exact support on the ringed sites of two spaces

Let `i : Z ⟶ X` be a closed quotient morphism of ringed spaces, so that pushforward
`i_* : Mod(𝒪_Z) ⥤ Mod(𝒪_X)` is exact and left adjoint to sheaf Hom with exact support
`ℰom(𝒪_Z, -) : Mod(𝒪_X) ⥤ Mod(𝒪_Z)` ([Stacks, Tag 0A75]). This file writes the two functors over the
ringed sites of `X` and `Z`, on which the derived internal Hom is defined, and shows that
`ℰom(𝒪_Z, -)` preserves K-injective complexes. This is used for the isomorphism

`R ℋom_{𝒪_X}(Ri_* M, K) ≅ Ri_* R ℋom_{𝒪_Z}(M, R ℰom(𝒪_Z, K))`

([Stacks, Tag 0E2I]), which is
`RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.derivedSheafHomPushforwardNatIso`.

All names are in the namespace `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces`.

## Main definitions

* `ambientSite` and `closedSite`: the two ringed spaces as ringed sites.
* `siteModulePushforward` and `siteSheafHomExactSupport`: the functors `i_*` and `ℰom(𝒪_Z, -)` over
  the sheaves of rings of these sites.
* `siteAdjunction`: their adjunction.

## Main results

* `isKInjective_mapHomologicalComplex_siteSheafHomExactSupport`: `ℰom(𝒪_Z, -)` preserves K-injective
  complexes, because its left adjoint `i_*` is exact ([Stacks, Tag 08BJ]).

## Implementation notes

The sheaf of rings `AlgebraicGeometry.RingedSite.ringSheaf` of the ringed site of a space and
`structureSheafRing` are the same expression, but instance search does not unfold the second. A
complex is therefore written over the first.

## References

* [Stacks Project, Tag 0E2I](https://stacks.math.columbia.edu/tag/0E2I)
* [Stacks Project, Tag 0A75](https://stacks.math.columbia.edu/tag/0A75)
* [Stacks Project, Tag 08BJ](https://stacks.math.columbia.edu/tag/08BJ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open RingedSpaceModuleAdjunction

attribute [local instance] HasDerivedCategory.standard

universe u

namespace RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces

variable (S : ClosedQuotientMorphismOfRingedSpaces.{u})

/-! ### The two ringed spaces as ringed sites -/

/-- The ambient ringed space `X`, read as a ringed site: the site of its opens with the
open-cover topology, together with its structure sheaf. -/
abbrev ambientSite : RingedSite.{u, u, u} := DCAG.SheafOfModules.ringedSite S.X.sheaf

/-- The closed ringed subspace `Z`, read as a ringed site. -/
abbrev closedSite : RingedSite.{u, u, u} := DCAG.SheafOfModules.ringedSite S.Z.sheaf

/-- Pushforward `i_* : Mod(𝒪_Z) ⥤ Mod(𝒪_X)`, with its type written over the ring sheaves of the
two ringed sites. -/
def siteModulePushforward :
    SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf S.closedSite.O) ⥤
      SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf S.ambientSite.O) :=
  modulePushforward S.i

/-- Sheaf Hom with exact support `ℰom(𝒪_Z, -) : Mod(𝒪_X) ⥤ Mod(𝒪_Z)`, the functor
`RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.sheafHomExactSupport` with its
type written over the ring sheaves of the two ringed sites. -/
def siteSheafHomExactSupport :
    SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf S.ambientSite.O) ⥤
      SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf S.closedSite.O) :=
  S.sheafHomExactSupport

/-- Additivity of `i_*`, registered at the retyped functor, which is what
`CategoryTheory.Functor.mapHomologicalComplex` and `CategoryTheory.Functor.mapDerivedCategory`
consume. -/
instance additive_siteModulePushforward : S.siteModulePushforward.Additive :=
  inferInstanceAs (modulePushforward S.i).Additive

/-- Additivity of `ℰom(𝒪_Z, -)`, registered at the retyped functor. -/
instance additive_siteSheafHomExactSupport : S.siteSheafHomExactSupport.Additive :=
  inferInstanceAs S.sheafHomExactSupport.Additive

/-- Left exactness of `i_*`, registered at the retyped functor. -/
instance preservesFiniteLimits_siteModulePushforward :
    PreservesFiniteLimits S.siteModulePushforward :=
  inferInstanceAs (PreservesFiniteLimits (modulePushforward S.i))

/-- Right exactness of `i_*` along a closed quotient morphism ([Stacks, Tag 08KS]), registered at
the retyped functor. -/
instance preservesFiniteColimits_siteModulePushforward :
    PreservesFiniteColimits S.siteModulePushforward :=
  inferInstanceAs (PreservesFiniteColimits (modulePushforward S.i))

/-- The adjunction `i_* ⊣ ℰom(𝒪_Z, -)` ([Stacks, Tag 0A75]) over the ringed sites of the two spaces.
-/
def siteAdjunction : S.siteModulePushforward ⊣ S.siteSheafHomExactSupport :=
  S.modulePushforwardSheafHomExactSupportAdjunction

/-! ### Sheaf Hom with exact support preserves K-injective complexes -/

/-- **Stacks Project, Tag 08BJ for sheaf Hom with exact support.** If `𝒦` is a K-injective
complex of `𝒪_X`-modules then `ℰom(𝒪_Z, 𝒦)` is a K-injective complex of `𝒪_Z`-modules: sheaf
Hom with exact support is the right adjoint of the exact functor `i_*`. -/
instance isKInjective_mapHomologicalComplex_siteSheafHomExactSupport
    (I : CochainComplex
        (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf S.ambientSite.O)) ℤ)
    [I.IsKInjective] :
    CochainComplex.IsKInjective
      ((S.siteSheafHomExactSupport.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
  CochainComplex.isKInjective_mapHomologicalComplex_of_exact S.siteSheafHomExactSupport
    S.siteModulePushforward S.siteAdjunction I

end RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces

end
