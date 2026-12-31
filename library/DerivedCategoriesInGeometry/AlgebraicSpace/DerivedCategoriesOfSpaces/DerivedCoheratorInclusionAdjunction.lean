/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/DerivedCoheratorInclusionAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentSheavesAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentSeparator
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentWeakSerreUnconditional
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartSchemeSiteLimits
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCoheratorQuasiInverse
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ComparisonEquivalence
public import Preliminaries.CohomologyOnSites.Cech.ComplexOverTheTerminalSlice
public import Preliminaries.DerivedCategories.DerivedCategory.ExactInclusionDerivedPushforward

/-!
# The derived coherator as a right adjoint

The inclusion `ι : QCoh(𝒪_Z) ⥤ Mod(𝒪_Z)` for an algebraic space `Z` has a right adjoint, the
coherator. Its total right derived functor `RQ_Z` is right adjoint to `D(ι)`.

## Main definitions

* `AlgebraicGeometry.Space.spaceCoherator`, `AlgebraicGeometry.Space.spaceCoheratorAdjunction`: the
  coherator and its adjunction.
* `AlgebraicGeometry.Space.spaceDerivedCoherator`,
  `AlgebraicGeometry.Space.spaceDerivedCoheratorUnit`: the derived coherator with its map from the
  coherator.
* `AlgebraicGeometry.Space.spaceDerivedInclusionAdjunction`: the adjunction `D(ι) ⊣ RQ_Z`.

## Main results

* `AlgebraicGeometry.Space.isIso_of_isIso_mapDerivedCategory_quasicoherentSheavesι`: the functor
  `D(ι)` reflects isomorphisms.
* `AlgebraicGeometry.Space.quasicoherentDerivedComparison_isEquivalence_of_isIso_counit`: if the
  counit of `D(ι) ⊣ RQ_Z` is an isomorphism on `D_QCoh(𝒪_Z)`, then `D(QCoh(𝒪_Z)) ⥤ D_QCoh(𝒪_Z)` is
  an equivalence.

## Implementation notes

The adjunction is constructed with `CategoryTheory.Adjunction.derived` at the localizations
`DerivedCategory.Qh`, so that its unit on complexes is known.

## References

* [Stacks Project, Tag 077V](https://stacks.math.columbia.edu/tag/077V)
* [Stacks Project, Tag 09T5](https://stacks.math.columbia.edu/tag/09T5)
* [Stacks Project, Tag 08F1](https://stacks.math.columbia.edu/tag/08F1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (Z : AlgebraicSpaces B S hS)

/-- The inclusion of the quasi-coherent modules on an algebraic space has a right adjoint. -/
instance isLeftAdjoint_quasicoherentSheavesι : (quasicoherentSheavesι B S hS Z).IsLeftAdjoint :=
  isLeftAdjoint_ι_quasicoherentSheaves B S hS Z.1 Z.2

/-- The coherator of the algebraic space `Z`, a right adjoint of the inclusion of the quasi-coherent
modules. -/
abbrev spaceCoherator :
    Modules.{u, u} B S hS Z.1 Z.2 ⥤ QuasicoherentSheaves.{u, u} B S hS Z.1 Z.2 :=
  (quasicoherentSheavesι B S hS Z).rightAdjoint

/-- The adjunction of the inclusion of the quasi-coherent modules and the coherator. -/
def spaceCoheratorAdjunction : quasicoherentSheavesι B S hS Z ⊣ spaceCoherator B S hS Z :=
  Adjunction.ofIsLeftAdjoint _

/-- The coherator is additive. -/
instance spaceCoherator_additive : (spaceCoherator B S hS Z).Additive :=
  (spaceCoheratorAdjunction B S hS Z).right_adjoint_additive

/-- The category of modules on an algebraic space is Grothendieck abelian. -/
instance isGrothendieckAbelian_modules_algebraicSpace :
    IsGrothendieckAbelian.{u} (Modules.{u, u} B S hS Z.1 Z.2) :=
  isGrothendieckAbelian_modules B S hS Z.1 Z.2

/-- The category of quasi-coherent modules on an algebraic space is Grothendieck abelian. -/
instance isGrothendieckAbelian_quasicoherentSheaves_algebraicSpace :
    IsGrothendieckAbelian.{u} (QuasicoherentSheaves.{u, u} B S hS Z.1 Z.2) :=
  quasicoherentSheaves_isGrothendieckAbelian B S hS Z.1 Z.2

/-- The coherator has a total right derived functor. -/
instance hasRightDerivedFunctor_spaceCoherator :
    ((spaceCoherator B S hS Z).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasRightDerivedFunctor
        (HomotopyCategory.quasiIso (Modules.{u, u} B S hS Z.1 Z.2) (ComplexShape.up ℤ)) :=
  DCAG.DerivedCoherator.hasRightDerivedFunctor_of_isGrothendieckAbelian.{u} _

/-- The derived coherator `RQ_Z : D(𝒪_Z) ⥤ D(QCoh(𝒪_Z))`, the total right derived functor of the
coherator. -/
abbrev spaceDerivedCoherator :
    DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2) ⥤
      DerivedCategory (QuasicoherentSheaves.{u, u} B S hS Z.1 Z.2) :=
  ((spaceCoherator B S hS Z).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS Z.1 Z.2) (ComplexShape.up ℤ))

/-- The map from the coherator of a complex to its derived coherator. -/
abbrev spaceDerivedCoheratorUnit :
    (spaceCoherator B S hS Z).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ spaceDerivedCoherator B S hS Z :=
  ((spaceCoherator B S hS Z).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS Z.1 Z.2) (ComplexShape.up ℤ))

/-- The functor `D(ι)` of the inclusion of the quasi-coherent modules has a right adjoint. -/
instance isLeftAdjoint_mapDerivedCategory_quasicoherentSheavesι :
    (quasicoherentSheavesι B S hS Z).mapDerivedCategory.IsLeftAdjoint := by
  obtain ⟨RQ, η, hRQ⟩ := exists_rightDerivedCoherator B S hS Z.1 Z.2 (spaceCoherator B S hS Z)
  have adj := derivedCoheratorAdjunction B S hS Z.1 Z.2 (spaceCoherator B S hS Z)
    (spaceCoheratorAdjunction B S hS Z) RQ η
  have : (DCAG.DerivedModel.derivedFunctorOfExact (quasicoherentSheavesι B S hS Z)
      (DerivedCategory.Q (C := Modules.{u, u} B S hS Z.1 Z.2))
      (DerivedCategory.Q (C := QuasicoherentSheaves.{u, u} B S hS Z.1 Z.2))).IsLeftAdjoint :=
    ⟨_, ⟨adj⟩⟩
  exact Functor.isLeftAdjoint_of_iso
    (DCAG.DerivedQCoh.derivedFunctorOfExactIsoMapDerivedCategory (quasicoherentSheavesι B S hS Z))

/-- The adjunction `D(ι) ⊣ RQ_Z` of the inclusion of the quasi-coherent modules and the derived
coherator. -/
def spaceDerivedInclusionAdjunction :
    (quasicoherentSheavesι B S hS Z).mapDerivedCategory ⊣ spaceDerivedCoherator B S hS Z :=
  DCAG.DerivedCoherator.inclusionDerivedAdjunction (quasicoherentSheavesι B S hS Z)
    (spaceCoheratorAdjunction B S hS Z) (spaceDerivedCoherator B S hS Z)
    (spaceDerivedCoheratorUnit B S hS Z)

/-- A morphism of `D(QCoh(𝒪_Z))` is an isomorphism if its image in `D(𝒪_Z)` is one. -/
lemma isIso_of_isIso_mapDerivedCategory_quasicoherentSheavesι
    {K L : DerivedCategory (QuasicoherentSheaves.{u, u} B S hS Z.1 Z.2)} (f : K ⟶ L)
    (h : IsIso ((quasicoherentSheavesι B S hS Z).mapDerivedCategory.map f)) : IsIso f :=
  DCAG.DerivedCoherator.isIso_of_isIso_mapDerivedCategory_map_of_reflectsIsomorphisms
    (quasicoherentSheavesι B S hS Z) f h

/-- If the counit of `D(ι) ⊣ RQ_Z` is an isomorphism at every complex with quasi-coherent
cohomology, then `D(QCoh(𝒪_Z)) ⥤ D_QCoh(𝒪_Z)` is an equivalence. -/
theorem quasicoherentDerivedComparison_isEquivalence_of_isIso_counit
    (h : ∀ M : DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2),
      DerivedCategoryB.derivedCategoryB
        (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
          ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Z.1 Z.2).O))) M →
      IsIso ((spaceDerivedInclusionAdjunction B S hS Z).counit.app M)) :
    (quasicoherentDerivedComparison B S hS Z.1 Z.2).IsEquivalence := by
  set J := (DerivedCategoryB.derivedCategoryB
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Z.1 Z.2).O)))).ι
  let a : quasicoherentDerivedComparison B S hS Z.1 Z.2 ⊣ J ⋙ spaceDerivedCoherator B S hS Z :=
    (spaceDerivedInclusionAdjunction B S hS Z).restrictFullyFaithful
      (Functor.FullyFaithful.id _) (Functor.FullyFaithful.ofFullyFaithful J)
      (Functor.leftUnitor _ ≪≫ (quasicoherentDerivedComparisonCompιIso B S hS Z.1 Z.2).symm)
      (Functor.rightUnitor _).symm
  have hc : ∀ E, IsIso (a.counit.app E) := by
    intro E
    have h1 : IsIso ((spaceDerivedInclusionAdjunction B S hS Z).counit.app (J.obj E)) :=
      h E.obj E.property
    have h2 : IsIso (J.map (a.counit.app E)) := by
      dsimp only [a]
      rw [Adjunction.map_restrictFullyFaithful_counit_app]
      infer_instance
    exact isIso_of_reflects_iso _ J
  have := NatIso.isIso_of_isIso_app a.counit
  have : (quasicoherentDerivedComparison B S hS Z.1 Z.2).ReflectsIsomorphisms := ⟨fun f _ =>
    isIso_of_isIso_mapDerivedCategory_quasicoherentSheavesι B S hS Z f
      ((NatIso.isIso_map_iff (quasicoherentDerivedComparisonCompιIso B S hS Z.1 Z.2) f).1
        (J.map_isIso ((quasicoherentDerivedComparison B S hS Z.1 Z.2).map f)))⟩
  exact DCAG.DerivedQCoh.isEquivalence_of_reflectsIsomorphisms_of_isIso_counit a

end AlgebraicGeometry.Space

end
