/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProj/Projective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceFiniteFamilies
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.DegreeZero.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentAlgebras
public import Preliminaries.SheavesOfModules.SymmetricSituation.DegreeOnePiece
public import SchemeTheory.ConstructionsOfSchemes.ProjInvertibleLocus.Locality
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.FiniteTypeConditions
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.ClosedSubschemeProjQuotient.Saturation
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.Divisors.ProjChartKernel.Localization
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.RelativeProjGradedIdeal.ClosedSubscheme
public import SchemeTheory.MoreOnMorphisms.Morphisms.Projective.ProjectiveOverAmpleBase
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmpleTwist.CanonicalSymSurjective
public import SchemeTheory.Schemes.AffinePreimageGluing
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Local projectivity and properness of a relative `Proj`

Let `𝒜` be a quasi-coherent graded algebra on a scheme `S`, with `𝒜₀` of finite type as a module and
`𝒜` of finite type over `𝒜₀`. Then the relative `Proj` of `𝒜` is locally projective over `S`, hence
proper. Over an affine open `U` the chart `Proj 𝒜(U) ⟶ U` is proper and a twist of its structure
sheaf is ample, so it is projective.

## Main results

* `DCAG.RelativeProj.Situation.isProjective_projInclusionToOpen`: the charts are projective.
* `DCAG.RelativeProj.Situation.isLocallyProjective_relativeProjToBase`
* `DCAG.RelativeProj.Situation.isProper_relativeProjToBase_of_isDegreeZeroFiniteType`

## References

* [Stacks Project, Tag 0800](https://stacks.math.columbia.edu/tag/0800)
* [Stacks Project, Tag 01Q2](https://stacks.math.columbia.edu/tag/01Q2)
* [Stacks Project, Tag 01VK](https://stacks.math.columbia.edu/tag/01VK)
* [Stacks Project, Tag 01WC](https://stacks.math.columbia.edu/tag/01WC)
* [Stacks Project, Tag 0B45](https://stacks.math.columbia.edu/tag/0B45)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.RelativeProj.Situation

variable (s : Situation.{u})

/-! ### The chart over an affine open of the base -/

/-- The chart of a relative `Proj` over an affine open is proper if the degree zero part is finite
over the base and the section ring is of finite type over it. -/
theorem isProper_projInclusionToOpen (U : s.base.Opens) (hU : IsAffineOpen U)
    (hzero : (show Γ(s.base, U) →+* s.sectionRingGrading U 0 from
      (s.sectionRingZeroMap U).hom).Finite)
    (hdeg : Algebra.FiniteType (s.sectionRingGrading U 0) (s.sectionRing U)) :
    IsProper (projInclusionToOpen s U hU) := by
  have : IsFinite (Spec.map (sectionRingZeroMap s U)) := (IsFinite.SpecMap_iff _).mpr hzero
  have : Algebra.FiniteType (s.sectionRingGrading U 0) (s.sectionRing U) := hdeg
  change IsProper (Proj.toSpecZero (s.sectionRingGrading U) ≫
    Spec.map (sectionRingZeroMap s U) ≫ hU.isoSpec.inv)
  infer_instance

/-- Under the hypotheses of `isProper_projInclusionToOpen`, the chart is quasi-projective. -/
@[ega "II 4.6.18" "special case"]
theorem isQuasiProjective_projInclusionToOpen (U : s.base.Opens) (hU : IsAffineOpen U)
    (hzero : (show Γ(s.base, U) →+* s.sectionRingGrading U 0 from
      (s.sectionRingZeroMap U).hom).Finite)
    (hdeg : Algebra.FiniteType (s.sectionRingGrading U 0) (s.sectionRing U)) :
    IsQuasiProjective (projInclusionToOpen s U hU) := by
  have : IsAffine U.toScheme := hU
  have hproper : IsProper (projInclusionToOpen s U hU) :=
    isProper_projInclusionToOpen s U hU hzero hdeg
  have hloft : LocallyOfFiniteType (projInclusionToOpen s U hU) := inferInstance
  have hqc : QuasiCompact (projInclusionToOpen s U hU) := inferInstance
  have : CompactSpace (AlgebraicGeometry.Proj (s.sectionRingGrading U)) :=
    QuasiCompact.compactSpace_of_compactSpace (projInclusionToOpen s U hU)
  obtain ⟨d, -, hinv, hample⟩ :=
    DCAG.AlgebraicGeometry.ProjAmpleTwist.exists_isAmple_pullback_twistingSheaf
      (s.sectionRingGrading U) (𝟙 (AlgebraicGeometry.Proj (s.sectionRingGrading U)))
  refine ⟨⟨hloft, hqc⟩, _, hinv, ?_⟩
  have : DCAG.Ample.IsInvertibleModule (AlgebraicGeometry.Proj (s.sectionRingGrading U)) _ :=
    hinv
  exact (DCAG.RelativeAmpleAffineBase.isRelativelyAmple_iff_isAmple _ _).mpr hample

/-- Under the hypotheses of `isProper_projInclusionToOpen`, the chart is projective. -/
theorem isProjective_projInclusionToOpen (U : s.base.Opens) (hU : IsAffineOpen U)
    (hzero : (show Γ(s.base, U) →+* s.sectionRingGrading U 0 from
      (s.sectionRingZeroMap U).hom).Finite)
    (hdeg : Algebra.FiniteType (s.sectionRingGrading U 0) (s.sectionRing U)) :
    IsProjective (projInclusionToOpen s U hU) := by
  have : IsAffine U.toScheme := hU
  have htfae := (isProjective_tfae_seven_of_exists_isAmple (projInclusionToOpen s U hU)
    ⟨DCAG.Ample.unitModule U.toScheme, inferInstance,
      DCAG.Ample.isAmple_unitModule_of_isAffine _⟩).out 3 1
  exact htfae.mp ⟨isQuasiProjective_projInclusionToOpen s U hU hzero hdeg,
    isProper_projInclusionToOpen s U hU hzero hdeg⟩

/-! ### The structure morphism -/

/-- The structure morphism of a relative `Proj` is locally projective if the degree zero part is
finite over the base and the algebra is of finite type over it. -/
theorem isLocallyProjective_relativeProjToBase (h₀ : s.IsDegreeZeroFiniteType)
    (hft : s.IsFiniteTypeOverDegreeZero) :
    IsLocallyProjective (relativeProjToBase s) := by
  refine ⟨s.base.affineOpens, fun U ↦ (U : s.base.Opens), iSup_affineOpens_eq_top s.base,
    fun U ↦ ?_⟩
  have key : IsProjective
      (((chartData s).chartIso U).hom ≫ (chartData s).toBase ∣_ (U : s.base.Opens)) := by
    rw [(chartData s).chartIso_hom_morphismRestrict U]
    exact isProjective_projInclusionToOpen s U.1 U.2 (h₀ U.1 U.2) (hft U.1 U.2)
  have hcancel := IsProjective.comp_iso ((chartData s).chartIso U).symm key
  rw [Iso.symm_hom, Iso.inv_hom_id_assoc] at hcancel
  exact hcancel

/-- Under the hypotheses of `isLocallyProjective_relativeProjToBase`, the structure morphism is
proper. -/
theorem isProper_relativeProjToBase_of_isDegreeZeroFiniteType (h₀ : s.IsDegreeZeroFiniteType)
    (hft : s.IsFiniteTypeOverDegreeZero) :
    IsProper (relativeProjToBase s) :=
  isProper_of_isLocallyProjective (isLocallyProjective_relativeProjToBase s h₀ hft)

end DCAG.RelativeProj.Situation

end
