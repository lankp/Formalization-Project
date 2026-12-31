/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SheafOfDifferentialsRepresented.lean,
SheafOfDifferentialsQuasicoherent.lean, SheafOfDifferentialsSchemeComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Flat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartSchemeModuleComparison
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOnSites.Localization.RestrictionPreservesInjectivesEssentiallySmall
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleFiniteType

/-!
# Modules on the algebraic space of a scheme

Let `U` be an object of the big fppf site over `S`.  The modules on the small étale site of the
algebraic space represented by `U` are those on the small étale site of the scheme `U`, and each
module `M` on `U` has an associated module `Mᵃ` there.

## Main results

* `isQuasicoherentOnSite_representedAssociatedModule`: `Mᵃ` is quasi-coherent if `M` is.
* `isZero_representedAssociatedModule_iff`: `Mᵃ = 0` if and only if `M = 0`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03DV, 08H8
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : BigFppfOver B S hS)

/-- The equivalence between the small étale sites of the algebraic space represented by `U` and of
the scheme `U` identifies the topologies. -/
private theorem inducedTopology_representedSmallEtaleEquivalence_inverse :
    (representedSmallEtaleEquivalence B S hS U).inverse.inducedTopology
        (SmallEtale.topology B S hS (yoneda.obj U)) =
      AlgebraicGeometry.SmallEtale.topology (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property :=
  inducedTopology_symm_of_equivalence (representedSmallEtaleEquivalence B S hS U) _ _
    (representedSmallEtaleEquivalence_topology B S hS U)

/-- The small étale site of the scheme `U` is a dense subsite of that of the algebraic space
represented by `U`. -/
instance isDenseSubsite_representedSmallEtaleEquivalence_inverse :
    Functor.IsDenseSubsite
      (AlgebraicGeometry.SmallEtale.topology (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property)
      (SmallEtale.topology B S hS (yoneda.obj U))
      (representedSmallEtaleEquivalence B S hS U).inverse := by
  rw [← inducedTopology_representedSmallEtaleEquivalence_inverse B S hS U]
  infer_instance

/-- The module `Mᵃ` associated with a quasi-coherent module `M` on the scheme `U` is quasi-coherent
on the algebraic space represented by `U`. -/
theorem isQuasicoherentOnSite_representedAssociatedModule
    (hU : IsAlgebraicSpace B S hS (yoneda.obj U))
    (M : ((BigFppfOver.toScheme B S hS).obj U).Modules)
    (hM : SheafOfModules.IsQuasicoherent M) :
    ((representedAssociatedModule B S hS U hU).obj M).IsQuasicoherentOnSite :=
  have : ((AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property).obj M).IsQuasicoherentOnSite :=
    AlgebraicGeometry.SmallEtale.isQuasicoherentOnSite_associatedModule_of_isQuasicoherent
      (associatedBigEtaleSite B) _ U.left.property M hM
  DCAG.SheafOfModules.isQuasicoherentOnSite_reindex
    (J' := SmallEtale.topology B S hS (yoneda.obj U)) (representedSmallEtaleEquivalence B S hS U)
    (AlgebraicGeometry.SmallEtale.structureSheaf (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property) _

/-- The functor from modules on the small étale site of `U` to modules on the algebraic space
represented by `U` is full. -/
instance full_representedModulePushforward : (representedModulePushforward B S hS U).Full :=
  inferInstanceAs (representedModuleEquivalence B S hS U).functor.Full

/-- The functor from modules on the small étale site of `U` to modules on the algebraic space
represented by `U` is faithful. -/
instance faithful_representedModulePushforward :
    (representedModulePushforward B S hS U).Faithful :=
  inferInstanceAs (representedModuleEquivalence B S hS U).functor.Faithful

/-- Let `M` be a module on the scheme `U`.  The module `Mᵃ` on the algebraic space
represented by `U` is zero if and only if `M` is. -/
theorem isZero_representedAssociatedModule_iff
    (M : ((BigFppfOver.toScheme B S hS).obj U).Modules) :
    IsZero ((representedAssociatedModule B S hS U (schemeSpace U).property).obj M) ↔ IsZero M := by
  have := additive_representedAssociatedModule B S hS U (schemeSpace U).property
  refine ⟨fun h ↦ AlgebraicGeometry.SmallEtale.isZero_of_isZero_associatedModule
    (associatedBigEtaleSite B) _ U.left.property M ?_, fun h ↦ Functor.map_isZero _ h⟩
  exact (IsZero.iff_id_eq_zero _).mpr
    ((representedModulePushforward B S hS U).map_injective (h.eq_of_src _ _))

end AlgebraicGeometry.Space
