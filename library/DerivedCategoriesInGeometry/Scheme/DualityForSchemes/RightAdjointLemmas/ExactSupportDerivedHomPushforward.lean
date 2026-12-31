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
# Derived internal Hom out of a derived pushforward along a closed quotient morphism

Let `i : Z ⟶ X` be a closed quotient morphism of ringed spaces, so that pushforward
`i_* : Mod(𝒪_Z) ⥤ Mod(𝒪_X)` is exact and left adjoint to sheaf Hom with exact support
`ℰom(𝒪_Z, -) : Mod(𝒪_X) ⥤ Mod(𝒪_Z)`. For `M` in `D(𝒪_Z)` and `K` in `D(𝒪_X)` the derived
internal Hom out of `Ri_* M` is the pushforward of a derived internal Hom computed on `Z`:

`R ℋom_{𝒪_X}(Ri_* M, K) ≅ Ri_* R ℋom_{𝒪_Z}(M, R ℰom(𝒪_Z, K))` in `D(𝒪_X)`.

The mechanism is the one of [Stacks, Tag 0E2I]. Derived internal Hom is computed by a K-injective
representative of its target, and sheaf Hom with exact support carries K-injective complexes to
K-injective complexes because its left adjoint `i_*` is exact ([Stacks, Tag 08BJ]). Hence, for a
K-injective complex `𝒦` of `𝒪_X`-modules and any complex `ℳ` of `𝒪_Z`-modules, both sides of the
displayed isomorphism are classes of ordinary internal Hom complexes: the left-hand side is the
class of `ℋom^•_{𝒪_X}(i_* ℳ, 𝒦)` and the right-hand side is the class of
`i_* ℋom^•_{𝒪_Z}(ℳ, ℰom(𝒪_Z, 𝒦))`. The identification of those two complexes is the internal
form of the adjunction of [Stacks, Tag 0A75]; it is an underived statement, and it enters below as
the parameter `hom`. The library constructs it as
`ClosedQuotientMorphismOfRingedSpaces.pushforwardSheafHomComplexIsoSite`,
and the isomorphism of [Stacks, Tag 0E2I] as an isomorphism of functors on `D(𝒪_X)` is
`RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.derivedSheafHomPushforwardNatIso`.

All names live in the namespace
`RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces`.

## Main definitions

* `ambientSite` and `closedSite` read the two ringed spaces as ringed sites, which is the setting
  of the derived internal Hom bifunctor.
* `siteModulePushforward`, `siteSheafHomExactSupport` and `siteDerivedSheafHomExactSupport` are
  `i_*`, `ℰom(𝒪_Z, -)` and `R ℰom(𝒪_Z, -)` with their types written over the ring sheaves of
  those sites, as `siteModulePushforward_eq`, `siteSheafHomExactSupport_eq` and
  `siteDerivedSheafHomExactSupport_eq` record.

## Main results

* `isKInjective_mapHomologicalComplex_siteSheafHomExactSupport`: sheaf Hom with exact support
  preserves K-injectivity of complexes. This is [Stacks, Tag 08BJ] applied to the adjunction of
  [Stacks, Tag 0A75], whose left adjoint is exact by [Stacks, Tag 08KS].

## Implementation notes

Nothing is chosen beyond the chosen functorial K-injective resolution that the derived internal
Hom bifunctor is itself built from: the representatives of `M` and `K` used in the construction
are `AlgebraicGeometry.RingedSite.kInjectiveModel`, the same device that defines the bifunctor,
and `Ri_*` is `CategoryTheory.Functor.mapDerivedCategory` of the exact functor `i_*`.

The pushforward, the sheaf Hom with exact support and its right derived functor are retyped over
`AlgebraicGeometry.RingedSite.ringSheaf` of the ringed site of the space rather than over
`structureSheafRing`. The two ring sheaves are the same expression, and each
`_eq` lemma below is `rfl`, but `structureSheafRing` is a `def` and typeclass
synthesis does not unfold it: with a complex typed over it, the K-injectivity hypothesis of
`AlgebraicGeometry.RingedSite.derivedSheafHomComparison` cannot be discharged. The retyping is
what lets the exact-support complex appear as a K-injective target of the internal Hom complex.

The conclusion is stated for each pair of objects separately rather than as an isomorphism of
bifunctors, which is the form of the source statement.

## References

* [Stacks Project, Tag 0E2I](https://stacks.math.columbia.edu/tag/0E2I)
* [Stacks Project, Tag 0A76](https://stacks.math.columbia.edu/tag/0A76)
* [Stacks Project, Tag 0A75](https://stacks.math.columbia.edu/tag/0A75)
* [Stacks Project, Tag 08BJ](https://stacks.math.columbia.edu/tag/08BJ)
* [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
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

/-- Sheaf Hom with exact support `ℰom(𝒪_Z, -) : Mod(𝒪_X) ⥤ Mod(𝒪_Z)` of [Stacks, Tag 0A75],
with its type written over the ring sheaves of the two ringed sites. -/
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

/-- The adjunction `i_* ⊣ ℰom(𝒪_Z, -)` of [Stacks, Tag 0A75], retyped. -/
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
