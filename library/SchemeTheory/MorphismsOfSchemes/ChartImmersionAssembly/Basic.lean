/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ChartImmersionAssembly/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Ample
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.ResidueField
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Criteria
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpace.Dimension.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjPolyChart.Away
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafIsos
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.CommutativeAlgebra.ProjectiveSpectrum.Topology
public import Preliminaries.CommutativeAlgebra.Ideal.GoingUpGoingDown.Defs
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCharts
public import SchemeTheory.MorphismsOfSchemes.AmpleImmersionReduction.Basic

/-!
# The standard charts of projective space over an open of the base

## Main definitions

* `DCAG.ChartImmersionAssembly.chartOpenOver`: the part of the standard open `D₊(Tᵢ)` of `ℙⁿ_S` over
  an open of `S`.

## Main results

* `DCAG.ChartImmersionAssembly.nvCover_le_preimage_chartOpen`: the morphism of sections `s₀, …, sₙ`
  sends `X_{sᵢ}` into `D₊(Tᵢ)`.

## References

* [Stacks Project, Tag 01VS](https://stacks.math.columbia.edu/tag/01VS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.AlgebraicGeometry.ProjPolyChart
open DCAG.ProjectiveFromSections
open DCAG.SectionsToProjectiveSpace

namespace DCAG.ChartImmersionAssembly

open _root_.AlgebraicGeometry.ProjectiveSpace (standardOpen)

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable (n : ℕ) (S : Scheme.{u})

/-- The part of the standard open `D₊(Tᵢ)` of `ℙⁿ_S` over an open `V` of `S`. -/
def chartOpenOver (i : Fin (n + 1)) (V : S.Opens) : (projectiveSpaceOver n S).Opens :=
  standardOpen n S i ⊓
    pullback.fst (terminal.from S) (terminal.from (projectiveSpaceAtUniverse.{u} n)) ⁻¹ᵁ V

variable {X : Scheme.{u}} {L : X.Modules} [DCAG.Ample.IsInvertibleModule X L]

/-- If `p : X ⟶ ℙⁿ_S` is given on `X_{sᵢ}` by the ratios `sₖ / sᵢ`, it sends `X_{sᵢ}` into `D₊(Tᵢ)`.
-/
theorem nvCover_le_preimage_chartOpen {n : ℕ} (s : Fin (n + 1) → Γ(L, ⊤)) {S : Scheme.{u}}
    (p : X ⟶ projectiveSpaceOver n S) (i : Fin (n + 1))
    (hchart : (nvCover s i).ι ≫ p ≫ projectiveSpaceOver.toIntegralAtUniverse n S =
      toProjectiveSpaceAtUniverse (chartRatio s i) (span_range_chartRatio s i)) :
    nvCover s i ≤ p ⁻¹ᵁ standardOpen n S i := by
  have h2 : toProjectiveSpaceAtUniverse (chartRatio s i) (span_range_chartRatio s i) ⁻¹ᵁ
      AlgebraicGeometry.Proj.basicOpen (coordGrading.{u} n) (MvPolynomial.X i) = ⊤ := by
    rw [preimage_basicOpen, chartRatio_self, Scheme.basicOpen_one]
  have key : (nvCover s i).ι ⁻¹ᵁ (p ⁻¹ᵁ standardOpen n S i) = ⊤ :=
    (congrArg (fun q : (nvCover s i).toScheme ⟶ projectiveSpaceAtUniverse.{u} n ↦
      q ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen (coordGrading.{u} n)
        (MvPolynomial.X i)) hchart).trans h2
  intro x hx
  have hr : x ∈ Set.range (nvCover s i).ι.base := by
    rw [Scheme.Opens.range_ι]; exact hx
  obtain ⟨y, hy⟩ := hr
  have hy' : y ∈ (nvCover s i).ι ⁻¹ᵁ (p ⁻¹ᵁ standardOpen n S i) := key ▸ trivial
  rw [← hy]
  exact hy'

end DCAG.ChartImmersionAssembly
