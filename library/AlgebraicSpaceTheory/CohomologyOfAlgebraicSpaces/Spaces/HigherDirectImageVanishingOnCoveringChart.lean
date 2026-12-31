/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/HigherDirectImageVanishingOnCoveringChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.AffineBaseCoveringSieveStepOne
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineBaseHigherDirectImageAcyclic
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatBaseChangePushforwardCollapse
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackCompIsoEtaleRestriction
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.ModulesOnSites.Sheaf.PullbackInvertible.RingedTopos
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.RlimBasic
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import SchemeTheory.Descent.AffineFlatChartCandidate
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Subcanonical
public import SchemeTheory.Varieties.Geometrically.Reduced
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.GlobalSectionsTerminalChart
import Preliminaries.CohomologyOnSites.Modules.GlobalSectionsTerminalObject

/-!
# A quasi-coherent module without global sections on an affine space

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf)
open DCAG.Cohomology.SiteModules

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A module is zero if each of its sections restricts to zero on some covering. -/
private theorem isZero_of_forall_locally_restrict_eq_zero (Y : AlgebraicSpaces B S hS)
    (K : Modules.{u, u} B S hS Y.1 Y.2)
    (h : ∀ V : SmallEtale B S hS Y.1, ∃ T ∈ (SmallEtale.topology B S hS Y.1) V,
      ∀ ⦃W : SmallEtale B S hS Y.1⦄ (g : W ⟶ V), T g → ∀ x : K.val.obj (op V),
        K.val.map g.op x = 0) :
    IsZero K := by
  rw [SheafOfModules.isZero_iff_forall_isZero_obj]
  intro V
  rw [ModuleCat.isZero_iff_subsingleton]
  obtain ⟨T, hT, hT0⟩ := h V
  exact subsingleton_of_forall_eq 0 fun x ↦
    DCAG.SheafOfModules.eq_zero_of_locally_eq_zero x hT fun _ g hg ↦ hT0 g hg x

/-- A quasi-coherent module on an affine algebraic space is zero if its global sections are. -/
theorem isZero_of_isAffineSpace_of_isZero_globalSections (Y : AlgebraicSpaces B S hS)
    (hY : IsAffineSpace B S hS Y.1) (M : Modules.{u, u} B S hS Y.1 Y.2)
    (hM : M.IsQuasicoherentOnSite)
    (h : IsZero ((globalSectionsFunctor.{u + 1, u, u, u}
      (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)).obj M)) :
    IsZero M := by
  obtain ⟨V, ⟨hV⟩, hVaff⟩ := exists_isTerminal_isAffine_chart B S hS Y hY
  have hzV : IsZero (M.val.obj (op V)) := by
    have hz := h.of_iso ((globalSectionsIsoEvaluation
      (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O) hV).app M).symm
    rw [ModuleCat.isZero_iff_subsingleton] at hz ⊢
    exact ⟨fun a b ↦ congrArg ULift.down (hz.allEq (ULift.up a) (ULift.up b))⟩
  have hcart := isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS Y.1 Y.2 M hM
  have hzaff : ∀ W : SmallEtale B S hS Y.1, IsAffineChart B S hS Y.1 W →
      IsZero (M.val.obj (op W)) := by
    intro W hW
    have hsurj := (hcart V W hVaff hW (hV.from W)).2
    have : Subsingleton (M.val.obj (op V)) := ModuleCat.subsingleton_of_isZero hzV
    rw [ModuleCat.isZero_iff_subsingleton]
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hsurj a
    obtain ⟨y, rfl⟩ := hsurj b
    let := chartAlgebra (hF := Y.2) (hV.from W)
    have hsub : Subsingleton (TensorProduct (chartRing B S hS Y.1 Y.2 V)
        (chartRing B S hS Y.1 Y.2 W) (M.val.obj (op V))) := inferInstance
    rw [@Subsingleton.elim _ hsub x y]
  refine isZero_of_forall_locally_restrict_eq_zero B S hS Y M fun V' ↦
    ⟨_, generate_isAffineChart_mem_topology B S hS Y V', fun {W} g hg x ↦ ?_⟩
  obtain ⟨W', g', g'', hW', rfl⟩ := hg
  have h0 : M.val.map g''.op x = 0 :=
    (ModuleCat.subsingleton_of_isZero (hzaff W' hW')).allEq _ _
  exact (PresheafOfModules.map_comp_apply M.val g''.op g'.op x).trans
    ((congrArg (M.val.map g'.op) h0).trans (map_zero _))

end AlgebraicGeometry.Space
