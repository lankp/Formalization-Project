/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CoherentDevissage/Coherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.SheavesOfModules.HigherDirectImageCoherent.Basic
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImage.Basic

/-!
# Coherent modules and isomorphisms

Coherence of a sheaf of modules on a ringed space is invariant under isomorphisms, and a zero sheaf
of modules is coherent.

## Main results

* `DCAG.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso`: a module isomorphic to a coherent
  one is coherent.
* `DCAG.AlgebraicGeometry.CoherentDevissage.isCoherent_of_isZero`: a zero module is coherent.
* `DCAG.AlgebraicGeometry.CoherentDevissage.isZero_over_of_isZero`: the restriction of a zero module
  to an open is zero.

## References

* [Stacks Project, Tag 01BV](https://stacks.math.columbia.edu/tag/01BV)
-/

@[expose] public section

open CategoryTheory SheafOfModules Limits TopologicalSpace
open DCAG.AlgebraicGeometry.HigherDirectImage
open DCAG.AlgebraicGeometry.HigherDirectImageCoherent

universe u

namespace DCAG.AlgebraicGeometry.CoherentDevissage

variable {X : Type u} [TopologicalSpace X]
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- Restriction to an open preserves zero sheaves of modules. -/
theorem isZero_over_of_isZero {M : SheafOfModules.{u} R} (hM : IsZero M) (U : Opens X) :
    IsZero (M.over U) := by
  have h1 : PreservesColimitsOfSize.{u, u} (overFunctor R U) :=
    (SheafOfModules.overPushforwardOverAdj.{u} (R := R) U).leftAdjoint_preservesColimits
  exact IsZero.of_iso (isZero_free_pempty (R := R.over U))
    ((overFunctor R U).mapIso (hM.iso (isZero_free_pempty (R := R))) ≪≫
      (mapFreeIso (overFunctor R U) PEmpty.{u + 1} (Iso.refl _)).symm)

/-- Coherence is invariant under isomorphism. -/
theorem isCoherent_of_iso {M N : SheafOfModules.{u} R} (e : M ≅ N) [N.IsCoherent] :
    M.IsCoherent where
  isFiniteType :=
    have := IsCoherent.isFiniteType (M := N)
    isFiniteType_of_iso (R := R) e
  kernel_isFiniteType U I hI φ := by
    have := IsCoherent.kernel_isFiniteType (M := N) U I hI
      (φ ≫ ((overFunctor R U).mapIso e).hom)
    exact isFiniteType_of_iso (R := R.over U)
      (kernelCompMono φ ((overFunctor R U).mapIso e).hom).symm

/-- A zero sheaf of modules is coherent. -/
theorem isCoherent_of_isZero {M : SheafOfModules.{u} R} (hM : IsZero M) : M.IsCoherent where
  isFiniteType := isFiniteType_of_iso (R := R) (hM.iso (isZero_free_pempty (R := R)))
  kernel_isFiniteType U I hI φ := by
    have : Finite I := hI
    exact isFiniteType_of_iso (R := R.over U)
      ((kernelIsoOfEq ((isZero_over_of_isZero hM U).eq_of_tgt φ 0)).trans kernelZeroIsoSource)

end DCAG.AlgebraicGeometry.CoherentDevissage

end
