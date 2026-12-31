/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NumericalIntersection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.CohomologyOverBaseUniverseLift
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Representable.Bootstrap.FlatRelationQuotient
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CohomologyDegreeZero
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageUniformBound
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ProperModuleCohomologyFinite
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.QuasicoherentCohomologyUniformVanishing
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AlternatingCech.DiagonalComplementQuasiSeparated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedGlobalFunctions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Preliminaries.ModulesOnSites.Topologies.CoherentSectionUniverseLift
public import Preliminaries.ModulesOnSites.Sheaf.RingPresheaf
public import Preliminaries.ModulesOnSites.Sheaf.TensorProductRightExact
public import Preliminaries.ModulesOnSites.Stacks.Quasicoherent.SectionUniverseLiftDescent
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentCokernels
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import SchemeTheory.MoreOnMorphisms.ThickeningMorphism.Stability
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint

/-!
# Families of invertible modules on an algebraic space

## Main definitions

* `AlgebraicGeometry.Space.uliftForPresentationMapIso`: the lift of an isomorphism to a larger
  universe

## Main results

* `AlgebraicGeometry.Space.isInvertible_cons`: a family of invertible modules extended by one more

## References

* [Stacks Project, Tag 0EDF](https://stacks.math.columbia.edu/tag/0EDF)
-/

@[expose] public noncomputable section

open CategoryTheory Limits

universe u w

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- If `N` and `L₁, …, L_d` are invertible, then so is each member of the family `N, L₁, …, L_d`. -/
instance isInvertible_cons {d : ℕ} (N : Modules.{u, u} B S hS F hF)
    (L : Fin d → Modules.{u, u} B S hS F hF)
    [DCAG.SheafOfModules.IsInvertible (structurePresheaf B S hS F)
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O).property N]
    [∀ j, DCAG.SheafOfModules.IsInvertible (structurePresheaf B S hS F)
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O).property (L j)]
    (p : Fin (d + 1)) :
    DCAG.SheafOfModules.IsInvertible (structurePresheaf B S hS F)
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O).property
      ((Fin.cons N L : Fin (d + 1) → Modules.{u, u} B S hS F hF) p) := by
  induction p using Fin.cases with
  | zero => rw [Fin.cons_zero]; infer_instance
  | succ j => rw [Fin.cons_succ]; infer_instance

/-- The isomorphism `A↑ ≅ A'↑` that an isomorphism `A ≅ A'` of `𝒪_F`-modules gives in a larger
universe of sections. -/
def uliftForPresentationMapIso {A A' : Modules.{u, u} B S hS F hF} (e : A ≅ A') :
    SheafOfModules.uliftForPresentation.{u + 1, u, u, u, max (u + 1) w} A ≅
      SheafOfModules.uliftForPresentation.{u + 1, u, u, u, max (u + 1) w} A' where
  hom := SheafOfModules.uliftForPresentationMap.{u + 1, u, u, u, max (u + 1) w} e.hom
  inv := SheafOfModules.uliftForPresentationMap.{u + 1, u, u, u, max (u + 1) w} e.inv
  hom_inv_id := by
    rw [← SheafOfModules.uliftForPresentationMap_comp, e.hom_inv_id,
      SheafOfModules.uliftForPresentationMap_id]
  inv_hom_id := by
    rw [← SheafOfModules.uliftForPresentationMap_comp, e.inv_hom_id,
      SheafOfModules.uliftForPresentationMap_id]

end AlgebraicGeometry.Space
