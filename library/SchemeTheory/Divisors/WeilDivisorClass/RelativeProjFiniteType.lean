/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/WeilDivisorClass/RelativeProjFiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Charts.Descent

/-!
# A relative `Proj` of finite type

Let `𝒜` be a quasi-coherent graded algebra of finite type on a scheme `S`. The relative `Proj` of
`𝒜` is locally of finite type and quasi-compact over `S`. Over an affine open `U` its chart is `Proj
𝒜(U) ⟶ Spec 𝒜₀(U) ⟶ U`.

## Main definitions

* `DCAG.RelativeProj.Situation.IsFiniteType`: the graded algebra is of finite type over the base.

## Main results

* `DCAG.RelativeProj.Situation.relativeProj_locallyOfFiniteType`
* `DCAG.RelativeProj.Situation.relativeProj_quasiCompact`

## References

* [Stacks Project, Tag 07ZY](https://stacks.math.columbia.edu/tag/07ZY)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

universe u

namespace DCAG.RelativeProj.Situation

variable (s : Situation.{u})

/-- If the section ring over an affine open is of finite type, then the chart over it is of finite
type and quasi-compact. -/
private theorem projInclusionToOpen_properties (U : s.base.Opens) (hU : IsAffineOpen U)
    (hft : (show Γ(s.base, U) →+* s.sectionRing U from s.sectionRingBaseMap U).FiniteType) :
    LocallyOfFiniteType (projInclusionToOpen s U hU) ∧
      QuasiCompact (projInclusionToOpen s U hU) := by
  let R := Γ(s.base, U)
  let A := s.sectionRing U
  let A₀ := s.sectionRingGrading U 0
  let φ := (GradedRing.projZeroRingHom' (s.sectionRingGrading U)).comp
    (show R →+* A from s.sectionRingBaseMap U)
  let _ : Algebra R A := (show R →+* A from s.sectionRingBaseMap U).toAlgebra
  let _ : Algebra R A₀ := φ.toAlgebra
  have hcomp : (algebraMap A₀ A).comp φ = algebraMap R A := RingHom.ext fun r ↦
    congrArg Subtype.val (GradedRing.projZeroRingHom'_apply_coe (s.sectionRingGrading U)
      ⟨s.sectionRingBaseMap U r, sectionRingBaseMap_mem_zero s U r⟩)
  let _ : IsScalarTower R A₀ A := IsScalarTower.of_algebraMap_eq' hcomp.symm
  let _ : Algebra.FiniteType R A := RingHom.finiteType_algebraMap.mp hft
  let _ : Algebra.FiniteType A₀ A := Algebra.FiniteType.of_restrictScalars_finiteType R A₀ A
  have _ : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom φ)) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
      (RingHom.FiniteType.comp_surjective hft
        (GradedRing.projZeroRingHom'_surjective (s.sectionRingGrading U)))
  have h : LocallyOfFiniteType (Proj.toSpecZero (s.sectionRingGrading U) ≫
      Spec.map (CommRingCat.ofHom φ) ≫ hU.isoSpec.inv) ∧
      QuasiCompact (Proj.toSpecZero (s.sectionRingGrading U) ≫
        Spec.map (CommRingCat.ofHom φ) ≫ hU.isoSpec.inv) :=
    ⟨inferInstance, inferInstance⟩
  simpa [projInclusionToOpen, sectionRingZeroMap, φ] using h

/-- If the section ring over an affine open `U` is of finite type, then the relative `Proj` is of
finite type and quasi-compact over `U`. -/
private theorem relativeProj_restrict_properties (U : s.base.Opens) (hU : IsAffineOpen U)
    (hft : (show Γ(s.base, U) →+* s.sectionRing U from s.sectionRingBaseMap U).FiniteType) :
    LocallyOfFiniteType (relativeProjToBase s ∣_ U) ∧ QuasiCompact (relativeProjToBase s ∣_ U) := by
  have hchart := relativeProjChart_isPullback s ⟨U, hU⟩
  have hrestrict := (isPullback_morphismRestrict (relativeProjToBase s) U).flip
  have he : (hchart.isoIsPullback _ _ hrestrict).inv ≫ projInclusionToOpen s U hU =
      relativeProjToBase s ∣_ U :=
    hchart.isoIsPullback_inv_snd _ _ hrestrict
  obtain ⟨_, _⟩ := projInclusionToOpen_properties s U hU hft
  rw [← he]
  exact ⟨inferInstance, inferInstance⟩

/-- Every point of the base has an affine neighborhood over which the section ring is of finite
type. -/
def IsFiniteType : Prop :=
  ∀ x : s.base, ∃ U : s.base.Opens, IsAffineOpen U ∧ x ∈ U ∧
    (show Γ(s.base, U) →+* s.sectionRing U from s.sectionRingBaseMap U).FiniteType

/-- Affine neighborhoods of all points cover the base. -/
private theorem iSup_eq_top_of_isFiniteType {U : s.base → s.base.Opens}
    (hU : ∀ x, IsAffineOpen (U x)) (hmem : ∀ x, x ∈ U x) :
    (⨆ x, ((⟨U x, hU x⟩ : s.base.affineOpens) : s.base.Opens)) = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hmem x⟩

/-- The relative `Proj` of a graded algebra of finite type is locally of finite type over the base.
-/
@[ega "II 2.7.1" "more general", ega "II 3.1.3" "partial", ega "II 4.6.18" "partial"]
theorem relativeProj_locallyOfFiniteType (hs : IsFiniteType s) :
    LocallyOfFiniteType (relativeProjToBase s) := by
  choose U hU hmem hft using hs
  let _ : HasAffineProperty @LocallyOfFiniteType _ :=
    HasRingHomProperty.HasAffineProperty @LocallyOfFiniteType
  refine (HasAffineProperty.iff_of_iSup_eq_top (P := @LocallyOfFiniteType)
    (fun x ↦ (⟨U x, hU x⟩ : s.base.affineOpens))
    (iSup_eq_top_of_isFiniteType s hU hmem)).2 fun x ↦ ?_
  let _ : IsAffine (U x).toScheme := hU x
  exact (HasAffineProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp
    (relativeProj_restrict_properties s (U x) (hU x) (hft x)).1

/-- The relative `Proj` of a graded algebra of finite type is quasi-compact over the base. -/
@[ega "II 4.6.18" "partial"]
theorem relativeProj_quasiCompact (hs : IsFiniteType s) :
    QuasiCompact (relativeProjToBase s) := by
  choose U hU hmem hft using hs
  let inst :=
    AlgebraicGeometry.instHasAffinePropertyQuasiCompactCompactSpaceCarrierCarrierCommRingCat
  refine (@HasAffineProperty.iff_of_iSup_eq_top @QuasiCompact (fun X _ _ _ ↦ CompactSpace X)
    inst _ _ _ _ (fun x ↦ (⟨U x, hU x⟩ : s.base.affineOpens))
    (iSup_eq_top_of_isFiniteType s hU hmem)).2 fun x ↦ ?_
  let _ : IsAffine (U x).toScheme := hU x
  exact (@HasAffineProperty.iff_of_isAffine @QuasiCompact (fun X _ _ _ ↦ CompactSpace X)
    inst _ _ _ inferInstance).mp
    (relativeProj_restrict_properties s (U x) (hU x) (hft x)).2

end DCAG.RelativeProj.Situation

end
