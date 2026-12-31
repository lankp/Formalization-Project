/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizing/CoherentCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexScheme
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.RingTheory.Dualizing.DerivedTorsion
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Preliminaries.CohomologyOfSheaves.CechOfPresheavesOfModules.TermFunctorExactness
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.Coherence
public import SchemeTheory.CohomologyOfSchemes.CoherentAbelian.HigherDirectImage
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType

/-!
# The cohomology sheaves of a dualizing complex are coherent

A dualizing complex on a locally Noetherian scheme is, on an affine open `U`, the complex of
sheaves of a complex over `Γ(X, U)` with finite cohomology modules.  So its cohomology sheaves are
coherent.

## Main results

* `DCAG.Duality.isFiniteTildeOn_homology_of_hasDualizingModelOn`: on `U` the cohomology sheaves are
  those of finite modules.
* `DCAG.Duality.isCoherent_homology_of_isDualizingComplex`: the cohomology sheaves are coherent.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.AlgebraicGeometry.CoherentTFAE DCAG.AlgebraicGeometry.CoherentOfFiniteType

universe u w

namespace DCAG.Duality

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [HasDerivedCategory.{w} X.Modules]

/-- If a dualizing complex over `Γ(X, U)` gives `K` on the affine open `U`, then `H^i(K)` is on `U`
the sheaf of a finite module. -/
theorem isFiniteTildeOn_homology_of_hasDualizingModelOn {K : DerivedCategory X.Modules}
    {U : X.Opens} {hU : IsAffineOpen U} (h : HasDualizingModelOn K U hU) (i : ℤ) :
    IsFiniteTildeOn ((DerivedCategory.homologyFunctor X.Modules i).obj K) U hU := by
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let := HasDerivedCategory.standard U.toScheme.Modules
  let := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, U))
  obtain ⟨ω, hω, ⟨e⟩⟩ := h
  refine ⟨(DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(X, U)) i).obj ω,
    hω.finiteCohomology i, ⟨?_⟩⟩
  exact ((Dualizing.mapDerivedCategoryHomologyIso
      (Scheme.Modules.restrictFunctor U.ι) i).app K).symm ≪≫
    (DerivedCategory.homologyFunctor _ i).mapIso e ≪≫
    (Dualizing.mapDerivedCategoryHomologyIso
      (tilde.functor Γ(X, U) ⋙ Scheme.Modules.restrictFunctor hU.isoSpec.hom) i).app ω ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback hU.isoSpec.hom).app _

/-- The cohomology sheaves of a dualizing complex on a locally Noetherian scheme are coherent. -/
theorem isCoherent_homology_of_isDualizingComplex {K : DerivedCategory X.Modules}
    (hK : IsDualizingComplex K) (i : ℤ) :
    _root_.SheafOfModules.IsCoherent ((DerivedCategory.homologyFunctor X.Modules i).obj K) := by
  set F := (DerivedCategory.homologyFunctor X.Modules i).obj K with hF
  have hcov : TopologicalSpace.IsOpenCover (fun V : X.affineOpens ↦ V.1) :=
    iSup_affineOpens_eq_top X
  have hfin : ∀ V : X.affineOpens, IsFiniteTildeOn F V.1 V.2 := fun V ↦
    isFiniteTildeOn_homology_of_hasDualizingModelOn (hK V.1 V.2) i
  have _ : F.IsQuasicoherent :=
    isQuasicoherent_of_cover_isFiniteTildeOn F _ hcov (fun V ↦ V.2) hfin
  have _ : F.IsFiniteType :=
    isFiniteType_of_cover_isFiniteTildeOn F _ hcov (fun V ↦ V.2) hfin
  exact DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isQuasicoherent_of_isFiniteType F

end DCAG.Duality
