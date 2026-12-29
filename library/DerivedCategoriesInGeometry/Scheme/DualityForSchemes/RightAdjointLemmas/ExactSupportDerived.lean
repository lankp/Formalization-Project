/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RightAdjointLemmas/ExactSupportDerived.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Preliminaries.DerivedCategories.Duality.RightAdjointLemmas.DerivedAdjunction
public import Preliminaries.SheavesOfModules.ClosedImmersion.DerivedPushforwardComparison
public import Preliminaries.SheavesOfModules.Sheaves.Functors.Module.ExactSupport
public import Preliminaries.Tags.StacksAttribute

/-!
# Derived sheaf Hom with exact support

Let `i : Z ⟶ X` be a closed quotient morphism of ringed spaces, so that pushforward
`i_* : Mod(𝒪_Z) ⥤ Mod(𝒪_X)` is left adjoint to sheaf Hom with exact support
`ℰom(𝒪_Z, -) : Mod(𝒪_X) ⥤ Mod(𝒪_Z)`. The left adjoint is exact, so it induces a functor
`D(𝒪_Z) ⥤ D(𝒪_X)` of unbounded derived categories directly; the right adjoint is only left
exact and acquires a total right derived functor `R ℰom(𝒪_Z, -) : D(𝒪_X) ⥤ D(𝒪_Z)`. This file
shows that the two are again adjoint.

All names below live in the namespace
`RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces`.

## Main definitions

* `derivedSheafHomExactSupport` is the total right derived functor `R ℰom(𝒪_Z, -)`.
* `derivedSheafHomExactSupportComparison` is its comparison map from the underived functor.

## Implementation notes

Both derived functors are the canonical ones: `Ri_*` is `Functor.mapDerivedCategory` of the
exact functor `i_*`, and `R ℰom(𝒪_Z, -)` is `Functor.totalRightDerived`, a Kan extension along
the localization. So no choice is made and the adjunction is a definition rather than an
existence statement.

The abstract input is `DCAG.DerivedFunctor.derivedAdjunction`, which derives an adjunction
whose left adjoint is exact as soon as the source of the right adjoint has enough K-injective
complexes; here that is [Stacks, Tag 079P] for the Grothendieck abelian category of sheaves of
modules.

## References

* [Stacks Project, Tag 0A76](https://stacks.math.columbia.edu/tag/0A76)
* [Stacks Project, Tag 0A75](https://stacks.math.columbia.edu/tag/0A75)
* [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u

namespace RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces

variable (S : ClosedQuotientMorphismOfRingedSpaces.{u})

/-- Sheaf Hom with exact support is additive: it is the right adjoint of an additive functor. -/
noncomputable instance additive_sheafHomExactSupport : S.sheafHomExactSupport.Additive :=
  S.modulePushforwardSheafHomExactSupportAdjunction.right_adjoint_additive

/-- **[Stacks, Tag 08KS].** Pushforward along a closed quotient morphism of ringed spaces is
right exact; together with left exactness, which holds for any pushforward, it is exact. -/
instance preservesFiniteColimits_modulePushforward :
    PreservesFiniteColimits (modulePushforward S.i) :=
  DCAG.ClosedImmersion.preservesFiniteColimits_modulePushforward S.i S.isClosedEmbedding

/-- Sheaf Hom with exact support has a pointwise total right derived functor: sheaves of
modules form a Grothendieck abelian category, so every complex of them admits a
quasi-isomorphism into a K-injective complex. -/
instance hasPointwiseRightDerivedFunctor_sheafHomExactSupport :
    (S.sheafHomExactSupport.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasPointwiseRightDerivedFunctor
        (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing S.X))
          (ComplexShape.up ℤ)) :=
  DCAG.DerivedFunctor.hasPointwiseRightDerivedFunctor_of_exists_isKInjective _
    (fun K => DCAG.DerivedFunctor.exists_quasiIso_isKInjective K)

/-- The right derived functor `R ℰom(𝒪_Z, -) : D(𝒪_X) ⥤ D(𝒪_Z)` of sheaf Hom with exact
support along a closed quotient morphism of ringed spaces. -/
noncomputable abbrev derivedSheafHomExactSupport :
    DerivedCategory (SheafOfModules.{u} (structureSheafRing S.X)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing S.Z)) :=
  (S.sheafHomExactSupport.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing S.X)) (ComplexShape.up ℤ))

/-- The canonical map from sheaf Hom with exact support to its right derived functor. -/
noncomputable abbrev derivedSheafHomExactSupportComparison :
    S.sheafHomExactSupport.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ S.derivedSheafHomExactSupport :=
  (S.sheafHomExactSupport.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing S.X)) (ComplexShape.up ℤ))

end RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces

end
