/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Category.ModuleCat.Sheaf.DegreeZeroLocalizationArbitraryDegree
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import SchemeTheory.ConstructionsOfSchemes.ModuleHomGlue.Pullback
public import SchemeTheory.ConstructionsOfSchemes.ProjAmple.DegreeOneCover
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.ModuleSheafTwist
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBaseChangeTwist.Iso
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.BaseChangeGluing
public import SchemeTheory.ConstructionsOfSchemes.TwistChartLocality.ChartGamma
public import SchemeTheory.Divisors.CodimOneSubscheme.ProjHeightOne
public import SchemeTheory.Divisors.WeilDivisorClass.RelativeProjQuasiCompact
public import SchemeTheory.MorphismsOfSchemes.RelativeAmple.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.TensorPower
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.PropertiesOfSchemes.AmplePullback.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionExtensionAffineCover.Basic

/-!
# The sheaf O(1) on the relative Proj is relatively ample

Let $\mathcal{A}$ be a quasi-coherent graded algebra on a scheme $X$, generated in degree one and of
finite type over $\mathcal{A}_0$, and let $\pi \colon P \to X$ be its relative Proj.  The invertible
sheaf $\mathcal{O}(1)$ is ample relative to $\pi$.

## Main results

* `DCAG.RelativeProj.Situation.isAmple_twistChart_one`: $\mathcal{O}(1)$ is ample on the chart
  $\operatorname{Proj}(\Gamma(W, \mathcal{A}))$ over an affine open subset $W$.
* `DCAG.RelativeProj.Situation.isRelativelyAmple_twistSheaf_one`: $\mathcal{O}(1)$ is ample
  relative to $\pi$.

## References

* [Lan26l], the proof of Theorem 5.5 (`thm:global_growth`)
* [Stacks, Tags 01PS, 01VH]

## Tags

relative Proj, ample invertible sheaf
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.RelativeProj.Situation

variable {s : Situation.{u}}

/-- Let $W$ be an affine open subset over which $\mathcal{A}$ is generated in degree one and of
finite type over $\mathcal{A}_0$, and $A := \Gamma(W, \mathcal{A})$.  The sheaf $\mathcal{O}(1)$ is
ample on $\operatorname{Proj}(A)$ (`DCAG.ProjDegreeOneCover.isAmple_twistingModule_one`, [Stacks,
Tag 01PS]). -/
theorem isAmple_twistChart_one (W : s.base.affineOpens)
    [Algebra.FiniteType (s.sectionRingGrading W.1 0) (s.sectionRing W.1)]
    (hgen : s.IsLocallyDegreeOneGenerated W.1) :
    have := DCAG.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
      (s.sectionRingGrading W.1) (s.degreeOneCover_sectionRingGrading W hgen) 1
    DCAG.Ample.IsAmple (AlgebraicGeometry.Proj (s.sectionRingGrading W.1))
      (ProjectiveSpectrum.Proj.twistingSheaf (s.sectionRingGrading W.1) 1) :=
  have := DCAG.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (s.sectionRingGrading W.1) (s.degreeOneCover_sectionRingGrading W hgen) 1
  (DCAG.AmpleBridge.isAmple_iff_isAmple _ _).mpr
    (DCAG.ProjDegreeOneCover.isAmple_twistingModule_one _
      (compactSpace_proj_of_finiteType (s.sectionRingGrading W.1)) fun x ↦
        ProjectiveSpectrum.Proj.exists_mem_degreeOne_notMem _
          (s.adjoin_sectionRingGrading_one_eq_top W.1 W.2 hgen)
          (p := x.asHomogeneousIdeal.toIdeal) x.not_irrelevant_le)

/-- The chart $\operatorname{Proj}(\Gamma(W, \mathcal{A}))$ of the relative Proj over an affine open
subset $W$ is isomorphic to the inverse image of $W$. -/
theorem exists_iso_inv_comp_relativeProjChart (W : s.base.affineOpens) :
    ∃ φ : AlgebraicGeometry.Proj (s.sectionRingGrading W.1) ≅
        (relativeProjToBase s ⁻¹ᵁ W.1).toScheme,
      φ.inv ≫ relativeProjChart s W = (relativeProjToBase s ⁻¹ᵁ W.1).ι := by
  have hrange : Set.range (relativeProjChart s W).base =
      Set.range (relativeProjToBase s ⁻¹ᵁ W.1).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact congrArg (fun U : (relativeProj s).Opens ↦ (U : Set (relativeProj s)))
      (opensRange_relativeProjChart s W)
  exact ⟨IsOpenImmersion.isoOfRangeEq _ _ hrange,
    (Iso.inv_comp_eq _).mpr (IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrange).symm⟩

/-- Let $\mathcal{A}$ be a quasi-coherent graded algebra on a scheme $X$, generated in degree one
and of finite type over $\mathcal{A}_0$.  The sheaf $\mathcal{O}(1)$ on the relative Proj is ample
relative to the projection $\pi$ ([Stacks, Tag 01VH]). -/
theorem isRelativelyAmple_twistSheaf_one (h₁ : s.IsFiniteTypeOverDegreeZero)
    (hgen : ∀ W : s.base.affineOpens, s.IsLocallyDegreeOneGenerated W.1) :
    have := s.isInvertibleModule_twistSheaf hgen 1
    DCAG.RelativeAmple.IsRelativelyAmple (relativeProjToBase s) (twistSheaf s 1) := by
  have := s.isInvertibleModule_twistSheaf hgen 1
  refine ⟨quasiCompact_relativeProj s (.inl h₁), fun V hV ↦ ?_⟩
  let W : s.base.affineOpens := ⟨V, hV⟩
  let P := AlgebraicGeometry.Proj (s.sectionRingGrading W.1)
  let O : P.Modules := ProjectiveSpectrum.Proj.twistingSheaf (s.sectionRingGrading W.1) 1
  let c : P ⟶ relativeProj s := relativeProjChart s W
  let ι := (relativeProjToBase s ⁻¹ᵁ V).ι
  obtain ⟨φ, hfac⟩ : ∃ φ : P ≅ (relativeProjToBase s ⁻¹ᵁ V).toScheme, φ.inv ≫ c = ι :=
    exists_iso_inv_comp_relativeProjChart W
  have : DCAG.Ample.IsInvertibleModule P O :=
    DCAG.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
      (s.degreeOneCover_sectionRingGrading W (hgen W)) 1
  have := h₁ W.1 W.2
  have : DCAG.Ample.IsInvertibleModule (relativeProjToBase s ⁻¹ᵁ V).toScheme
      ((Scheme.Modules.pullback φ.inv).obj O) :=
    DCAG.RingedSpace.algebraicGeometryIsInvertible_modulePullback φ.inv.toLRSHom.toShHom _
  have : DCAG.Ample.IsInvertibleModule (relativeProjToBase s ⁻¹ᵁ V).toScheme
      ((Scheme.Modules.pullback ι).obj (twistSheaf s 1)) :=
    DCAG.RingedSpace.algebraicGeometryIsInvertible_modulePullback ι.toLRSHom.toShHom _
  have hA := DCAG.AmplePullback.isAmple_modulePullback_of_isAffineHom φ.inv O
    (isAmple_twistChart_one W (hgen W))
  let e : (Scheme.Modules.pullback φ.inv).obj O ≅
      (Scheme.Modules.pullback ι).obj (twistSheaf s 1) :=
    (Scheme.Modules.pullback φ.inv).mapIso
        ((twistSheafChartIso s 1 W).symm ≪≫
          (Scheme.Modules.restrictFunctorIsoPullback c).app (twistSheaf s 1)) ≪≫
      (Scheme.Modules.pullbackComp φ.inv c).app (twistSheaf s 1) ≪≫
      (Scheme.Modules.pullbackCongr hfac).app (twistSheaf s 1)
  exact (DCAG.RelativeVeryAmple.isAmple_congr _ _ e).mp hA

end DCAG.RelativeProj.Situation
