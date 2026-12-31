/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartIdealSheafDataComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeBridge
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.IdealSheafDataFromCartesian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeModuleSemilinear

/-!
# The ideal of a sheaf of ideals over the opens of a chart's scheme

An open `W` of the scheme of an étale chart `A` gives an étale chart in two ways: `openChart`, and
`openChartOfComparison` through the comparison of the sites.  The two charts are equal, and the
sheaf of ideals has the same sections over them.

## Main results

* `openChartIdeal_eq_map_chartSectionIdeal`, `map_chartSectionsRingHom_openChartIdeal`: the ideals
  correspond.
* `isAffine_chartScheme_openChartOfComparison`: the chart of an affine open is affine.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01YB, 04M0, 07UM
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace DCAG.Ideal

/-- If the ring map `g` is a left inverse of `f`, then `g` carries the image of an ideal `I` under
`f` onto `I`. -/
theorem map_map_of_leftInverse {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (g : S →+* R) (hgf : ∀ x, g (f x) = x) (I : _root_.Ideal R) :
    _root_.Ideal.map g (_root_.Ideal.map f I) = I := by
  refine le_antisymm (_root_.Ideal.map_le_iff_le_comap.2
    (_root_.Ideal.map_le_iff_le_comap.2 fun x hx ↦ ?_)) fun x hx ↦ ?_
  · rw [_root_.Ideal.mem_comap, _root_.Ideal.mem_comap, hgf x]
    exact hx
  · have hmem := _root_.Ideal.mem_map_of_mem g (_root_.Ideal.mem_map_of_mem f hx)
    rwa [hgf x] at hmem

end DCAG.Ideal

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-! ### The two directions of the comparison of scalars -/

/-- The ring map `openChartTopRingHom` is a left inverse of `chartSectionsRingHom`. -/
theorem openChartTopRingHom_chartSectionsRingHom (A : SmallEtale B S hS X.1)
    (W : (chartScheme A).Opens) (r : Γ(chartScheme A, W)) :
    openChartTopRingHom B S hS X A W (chartSectionsRingHom B S hS X A W r) = r :=
  W.topIso.inv_hom_id_apply r

/-- The ring map `openChartTopRingHom` is a right inverse of `chartSectionsRingHom`. -/
theorem chartSectionsRingHom_openChartTopRingHom (A : SmallEtale B S hS X.1)
    (W : (chartScheme A).Opens)
    (y : chartRing B S hS X.1 X.2 (openChart B S hS X.1 A W)) :
    chartSectionsRingHom B S hS X A W (openChartTopRingHom B S hS X A W y) = y :=
  W.topIso.hom_inv_id_apply y

/-! ### The ideal of sections over equal charts -/

/-- Membership in the ideal of sections of a sheaf of ideals is preserved under an equality of
charts. -/
theorem mem_chartSectionIdeal_congr (ℐ : IdealSheaves B S hS X.1 X.2)
    {P P' : SmallEtale B S hS X.1} (h : P = P')
    (a : chartRing B S hS X.1 X.2 P) (a' : chartRing B S hS X.1 X.2 P') (ha : HEq a a') :
    (a ∈ chartSectionIdeal B S hS X.1 X.2 ℐ P)
      = (a' ∈ chartSectionIdeal B S hS X.1 X.2 ℐ P') := by
  subst h
  rw [eq_of_heq ha]

/-- The two charts of an open of the chart's scheme have the same ideal of sections. -/
theorem chartSectionIdeal_openChartOfComparison (ℐ : IdealSheaves B S hS X.1 X.2)
    (A : SmallEtale B S hS X.1) (W : (chartScheme A).Opens) :
    chartSectionIdeal B S hS X.1 X.2 ℐ (openChartOfComparison B S hS X A W)
      = chartSectionIdeal B S hS X.1 X.2 ℐ (openChart B S hS X.1 A W) :=
  Submodule.ext fun a ↦
    (mem_chartSectionIdeal_congr B S hS X ℐ
      (openChart_eq_chartLocalization_opensObj B S hS X A W) a a HEq.rfl).to_iff

/-! ### The chart sheaf of ideals at the comparison chart -/

/-- The ideal of `idealSheafDataOfChart` at a Zariski open `W` of the chart scheme is the ideal of
sections of `ℐ` over the comparison chart of `W`, transported along the comparison `Γ(W, ⊤) ≅ Γ(A,
W)`. -/
theorem openChartIdeal_eq_map_chartSectionIdeal (ℐ : IdealSheaves B S hS X.1 X.2)
    (A : SmallEtale B S hS X.1) (W : (chartScheme A).Opens) :
    openChartIdeal B S hS X ℐ A W
      = Ideal.map (openChartTopRingHom B S hS X A W)
          (chartSectionIdeal B S hS X.1 X.2 ℐ (openChartOfComparison B S hS X A W)) :=
  congrArg (fun I ↦ Ideal.map (openChartTopRingHom B S hS X A W) I)
    (chartSectionIdeal_openChartOfComparison B S hS X ℐ A W).symm

/-- The composite scalar map of the chart carries the ideal of `idealSheafDataOfChart` at `W` onto
the ideal of sections of `ℐ` over the comparison chart of `W`.  This is the direction in which the
scheme-side computation of the sections of `ℐⁿ𝒢` is matched with the space-side one. -/
theorem map_chartSectionsRingHom_openChartIdeal (ℐ : IdealSheaves B S hS X.1 X.2)
    (A : SmallEtale B S hS X.1) (W : (chartScheme A).Opens) :
    Ideal.map (chartSectionsRingHom B S hS X A W) (openChartIdeal B S hS X ℐ A W)
      = chartSectionIdeal B S hS X.1 X.2 ℐ (openChartOfComparison B S hS X A W) :=
  (congrArg (fun I ↦ Ideal.map (chartSectionsRingHom B S hS X A W) I)
      (openChartIdeal_eq_map_chartSectionIdeal B S hS X ℐ A W)).trans
    (DCAG.Ideal.map_map_of_leftInverse (openChartTopRingHom B S hS X A W)
      (chartSectionsRingHom B S hS X A W)
      (chartSectionsRingHom_openChartTopRingHom B S hS X A W) _)

/-! ### Affineness of the comparison chart -/

/-- The comparison chart of an affine open of the chart scheme is affine.  Its scheme is the open
subscheme cut out by the open, which is affine exactly when the open is. -/
theorem isAffine_chartScheme_openChartOfComparison (A : SmallEtale B S hS X.1)
    {W : (chartScheme A).Opens} (hW : IsAffineOpen W) :
    IsAffine (chartScheme (openChartOfComparison B S hS X A W)) := hW

end AlgebraicGeometry.Space

end
