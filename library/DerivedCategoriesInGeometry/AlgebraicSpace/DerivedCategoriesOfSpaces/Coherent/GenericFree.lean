/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IsoInvariance
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardExactSequence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasMorphismDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportedModules
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.FlatTensorProduct
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MorphismsOfSchemes.Birational.DenseOpenIso
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.GenericTrivialization
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingClosedSubspaces
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealGeometricStalk
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceFromQuasicoherentIdeal
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleLocalRingFibreProduct
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EmptyOpenSubspace
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAssociatedModule
import Preliminaries.ModulesOnSites.LocallyBijective
import SchemeTheory.Divisors.NormInvertible.Recognition
import SchemeTheory.MorphismsOfSchemes.QuasiAffineSource.Basic
import SchemeTheory.ProEtaleCohomology.Spaces.ProetaleComparison
import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
import SchemeTheory.TopologiesOnSchemes.AssociatedModuleAffineBaseChange

/-!
# A coherent module is free over a nonempty open subspace

Let `X` be a nonempty reduced Noetherian algebraic space.  Every coherent module on `X` is free of
finite rank over a nonempty open subspace.

## Main results

* `DCAG.AlgebraicSpace.exists_isOpenImmersion_etaleModulePullback_iso_biproduct`

## References

* [Lan26m], the proof of Lemma 3.10 (`lem:triangulated-generic-pushforward`)
* [Stacks Project, Tag 07UQ](https://stacks.math.columbia.edu/tag/07UQ)

## Tags

coherent module, free module, open subspace
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace

attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}

/-- Finitely many global sections of a module which form a basis of its sections over every affine
étale chart identify the module with a finite power of the structure sheaf. -/
private theorem nonempty_iso_pi_unit_of_bijective (M : Space.Modules.{u, u} B S hS X.1 X.2) {n : ℕ}
    (s : Fin n → M.sections)
    (h : ∀ P : SmallEtale B S hS X.1, IsAffine (chartScheme P) →
      Function.Bijective fun a : Fin n → chartRing B S hS X.1 X.2 P ↦
        ∑ k, a k • (show M.val.obj (op P) from (s k).val (op P))) :
    Nonempty ((∏ᶜ fun _ : Fin n ↦ (SheafOfModules.unit _ :
      Space.Modules.{u, u} B S hS X.1 X.2)) ≅ M) := by
  let F : Fin n → Space.Modules.{u, u} B S hS X.1 X.2 := fun _ ↦ SheafOfModules.unit _
  let φ : ∏ᶜ F ⟶ M := ∑ k, Pi.π F k ≫ M.unitHomEquiv.symm (s k)
  have : IsIso φ := by
    refine SmallEtale.isIso_of_bijective_app_of_isAffineChart B S hS X.1 X.2 φ fun P hP ↦ ?_
    have hφ (x : (∏ᶜ F).val.obj (op P)) : (φ.val.app (op P)).hom x =
        ∑ k, (show chartRing B S hS X.1 X.2 P from ((Pi.π F k).val.app (op P)).hom x) •
          (show M.val.obj (op P) from (s k).val (op P)) := by
      exact _root_.SheafOfModules.sum_val_app_apply Finset.univ _ _ x
    rw [funext hφ]
    exact (h P hP).comp (bijective_pi_π_val_app_fin B S hS F (op P))
  exact ⟨asIso φ⟩

/-- Let `X` be a nonempty reduced Noetherian algebraic space and `G` a coherent module on `X`.  Then
the restriction of `G` to some nonempty open subspace of `X` is isomorphic to a finite power of the
structure sheaf (AxiomMath's `AlgebraicGeometry.Space.exists_generic_basis`, see Stacks,
Tag 07UQ). -/
theorem exists_isOpenImmersion_etaleModulePullback_iso_biproduct (hX : IsNoetherianSpace X)
    (hred : HasEtaleLocalProperty B S hS X.1 fun T : Scheme.{u} ↦ IsReduced T)
    [Nonempty (Pts X)] {G : Space.Modules.{u, u} B S hS X.1 X.2}
    (hG : IsCoherent B S hS X.1 X.2 G) :
    ∃ (U : AlgebraicSpaces B S hS) (j : U ⟶ X) (hj : IsOpenImmersion B S hS j.hom) (n : ℕ),
      (Set.range (ptsMap j)).Nonempty ∧
      Nonempty ((etaleModulePullback B S hS j (isEtale_of_isOpenImmersion B S hS hj)).obj G ≅
        ⨁ fun _ : Fin n ↦ (SheafOfModules.unit _ : Space.Modules.{u, u} B S hS U.1 U.2)) := by
  obtain ⟨J, n, s, -, hJ, hs⟩ :=
    exists_generic_basis B S hS X hX hred inferInstance G hG
  obtain ⟨e⟩ := nonempty_iso_pi_unit_of_bijective
    ((restrictToIdealComplement B S hS X J).obj G) s hs
  refine ⟨idealComplement B S hS X J, idealComplementι B S hS X J,
    (isOpenSubspace_idealComplementSubfunctor B S hS X J).2, n, ?_,
    ⟨e.symm ≪≫ (biproduct.isoProduct _).symm⟩⟩
  exact (range_pointsMap_idealComplementι B S hS X J).symm ▸ hJ

end DCAG.AlgebraicSpace
