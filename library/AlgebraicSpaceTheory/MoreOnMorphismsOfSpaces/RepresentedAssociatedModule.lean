/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedAssociatedModuleFullyFaithful.lean,
SheafOfDifferentialsSchemeComparisonMapTranspose.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RepresentedModules
public import Preliminaries.ModulesOnSites.GrothendieckAbelian

/-!
# Modules on a scheme and on the algebraic space it represents

Let `U` be an object of the big fppf site.  A module on the Zariski site of the scheme `U` has an
associated module on the small étale site of the algebraic space represented by `U`.

## Main definitions

* `Space.representedAssociatedModuleAdjunction`: this functor is a left adjoint.

## Main results

* `Space.bijective_representedAssociatedModule_map`: it is bijective on morphisms to quasi-coherent
  modules.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03DU, 03DX, 0GN7
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- Let `M` and `N` be modules on a scheme with `N` quasi-coherent.  The morphisms from `M` to `N`
are those of the associated modules on the small étale site. -/
theorem SmallEtale.bijective_associatedModule_map_of_isQuasicoherent (B : BigEtaleSite.{u})
    (S : Scheme.{u}) (hS : B.Contains S) (M N : S.Modules) [N.IsQuasicoherent] :
    Function.Bijective fun β : M ⟶ N ↦ (associatedModule B S hS).map β :=
  (associatedModuleAdjunction B S hS).bijective_map_of_isIso_unit_app M
    (unitIsoOnQuasicoherent B S hS ⟨N, inferInstance⟩)

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : BigFppfOver B S hS)

/-- Let `M` and `N` be modules on the scheme `U` with `N` quasi-coherent.  The morphisms from `M` to
`N` are those of the associated modules on the small étale site of the algebraic space `U`. -/
theorem bijective_representedAssociatedModule_map (hF : IsAlgebraicSpace B S hS (yoneda.obj U))
    (M N : ((BigFppfOver.toScheme B S hS).obj U).Modules) [N.IsQuasicoherent] :
    Function.Bijective fun β : M ⟶ N ↦ (representedAssociatedModule B S hS U hF).map β := by
  have : (representedModulePushforward B S hS U).Full :=
    Equivalence.full_functor (DCAG.SheafOfModules.reindexEquivalence
      (J' := SmallEtale.topology B S hS (yoneda.obj U))
      (representedSmallEtaleEquivalence B S hS U)
      (_root_.AlgebraicGeometry.SmallEtale.structureSheaf (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property))
  let A := SmallEtale.associatedModule (associatedBigEtaleSite B)
    ((BigFppfOver.toScheme B S hS).obj U) U.left.property
  have h : Function.Bijective fun β : A.obj M ⟶ A.obj N ↦
      (representedModulePushforward B S hS U).map β :=
    ⟨Functor.map_injective _, Functor.map_surjective _⟩
  exact h.comp (SmallEtale.bijective_associatedModule_map_of_isQuasicoherent
    (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj U) U.left.property M N)

/-- The functor of associated modules is left adjoint to the restriction of modules to the Zariski
site. -/
def representedAssociatedModuleAdjunction :
    representedAssociatedModule B S hS U (schemeSpace U).property ⊣
      (representedModuleEquivalence B S hS U).inverse ⋙
        _root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
          ((BigFppfOver.toScheme B S hS).obj U) U.left.property :=
  (_root_.AlgebraicGeometry.SmallEtale.associatedModuleAdjunction (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property).comp
    (representedModuleEquivalence B S hS U).toAdjunction

end Space

end AlgebraicGeometry
