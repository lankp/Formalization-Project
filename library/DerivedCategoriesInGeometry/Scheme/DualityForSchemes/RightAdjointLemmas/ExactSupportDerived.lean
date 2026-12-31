/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RightAdjointLemmas/ExactSupportDerived.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Preliminaries.DerivedCategories.Duality.RightAdjointLemmas.DerivedAdjunction
public import Preliminaries.SheavesOfModules.ClosedImmersion.DerivedPushforwardComparison
public import Preliminaries.SheavesOfModules.Sheaves.Functors.Module.ExactSupport

/-!
# Derived sheaf Hom with exact support

Let `i : Z ⟶ X` be a closed immersion of ringed spaces with `𝒪_Z` a quotient of `i⁻¹𝒪_X`. The right
adjoint `ℋom(𝒪_Z, -)` of `i_*` has a right derived functor `Rℋom(𝒪_Z, -) : D(𝒪_X) ⥤ D(𝒪_Z)`.

## Main definitions

* `derivedSheafHomExactSupport`, in the namespace
  `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces`: the functor `Rℋom(𝒪_Z, -)`.
* `derivedSheafHomExactSupportComparison`: the natural transformation from `ℋom(𝒪_Z, -)`.

## References

* [Stacks Project, Tag 0A75](https://stacks.math.columbia.edu/tag/0A75)
* [Stacks Project, Tag 0A76](https://stacks.math.columbia.edu/tag/0A76)
* [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
* [Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u

namespace RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces

variable (S : ClosedQuotientMorphismOfRingedSpaces.{u})

/-- The functor `ℋom(𝒪_Z, -)` is additive. -/
noncomputable instance additive_sheafHomExactSupport : S.sheafHomExactSupport.Additive :=
  S.modulePushforwardSheafHomExactSupportAdjunction.right_adjoint_additive

/-- The functor `i_*` is right exact ([Stacks, Tag 08KS]). -/
instance preservesFiniteColimits_modulePushforward :
    PreservesFiniteColimits (modulePushforward S.i) :=
  DCAG.ClosedImmersion.preservesFiniteColimits_modulePushforward S.i S.isClosedEmbedding

/-- The functor `ℋom(𝒪_Z, -)` has a pointwise right derived functor on unbounded complexes. -/
instance hasPointwiseRightDerivedFunctor_sheafHomExactSupport :
    (S.sheafHomExactSupport.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasPointwiseRightDerivedFunctor
        (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing S.X))
          (ComplexShape.up ℤ)) :=
  DCAG.DerivedFunctor.hasPointwiseRightDerivedFunctor_of_exists_isKInjective _
    (fun K ↦ DCAG.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian _ K)

/-- The right derived functor `Rℋom(𝒪_Z, -) : D(𝒪_X) ⥤ D(𝒪_Z)`. -/
noncomputable abbrev derivedSheafHomExactSupport :
    DerivedCategory (SheafOfModules.{u} (structureSheafRing S.X)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing S.Z)) :=
  (S.sheafHomExactSupport.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing S.X)) (ComplexShape.up ℤ))

/-- The natural transformation from `ℋom(𝒪_Z, -)` to its right derived functor. -/
noncomputable abbrev derivedSheafHomExactSupportComparison :
    S.sheafHomExactSupport.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ S.derivedSheafHomExactSupport :=
  (S.sheafHomExactSupport.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing S.X)) (ComplexShape.up ℤ))

end RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces

end
