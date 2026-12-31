/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/ReesProjBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.FiniteType
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.VanishingCohomology
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Module
public import SchemeTheory.ConstructionsOfSchemes.ProjPresentationCompare.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Assembled
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBridge.SituationComparison
public import SchemeTheory.Divisors.ClassifyingMorphism
public import SchemeTheory.Divisors.ReesSituationComparison
public import SchemeTheory.Divisors.RelativeProjSituation.QuasiCompact
public import SchemeTheory.MoreOnFlatness.BlowingUp.FiniteTypeIdealSheaf
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import SchemeTheory.PropertiesOfSchemes.ClosedSubschemeQuotient
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeIdealSheafDirected.Dictionary
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeIdealSheafDirected.Operations
public import SchemeTheory.Schemes.QuasiCoherent.FiniteTypeIdealSheaf

/-!
# The relative `Proj` of the Rees algebra as a graded algebra of sheaves

The Rees algebra of a quasi-coherent ideal sheaf `I` as a `SheafGradedAlgebra`, the form in which
closed subschemes of a relative `Proj` are described. Its relative `Proj` is the blowup in `I`.

## Main definitions

* `DCAG.Blowup.reesSheafGradedAlgebra`

## Main results

* `DCAG.Blowup.exists_iso_relativeProj_reesSheafGradedAlgebra_blowUp`: its relative `Proj` is the
  blowup.
* `DCAG.Blowup.isFiniteType_reesSheafGradedAlgebra_piece`: its homogeneous parts are of finite type
  if `I` is.

## References

* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
* [Stacks Project, Tag 01OG](https://stacks.math.columbia.edu/tag/01OG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.SheafSymmetricAlgebra

universe u

namespace DCAG.Blowup

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-! ### The Rees algebra as sheaf-level graded algebra data -/

/-- The Rees algebra is commutative. -/
theorem reesIsCommutative : IsCommutative (reesGradedAlgebra I) :=
  (reesAlgebraData I).mul_comm

/-- The Rees algebra vanishes in negative degrees. -/
theorem reesVanishesInNegativeDegrees :
    VanishesInNegativeDegrees (reesGradedAlgebra I) := by
  intro n hn U x
  let E := Scheme.Modules.toPresheafOfModules X ⋙
    PresheafOfModules.evaluation X.ringCatSheaf.obj U
  exact (ModuleCat.subsingleton_of_isZero
    (E.map_isZero (reesPiece_negative_isZero I n hn))).elim _ _

/-- The homogeneous parts of the Rees algebra are quasi-coherent. -/
theorem reesIsQuasicoherent (n : ℤ) :
    (((reesGradedAlgebra I).piece n : X.Modules)).IsQuasicoherent :=
  (reesAlgebraData I).isQuasicoherent n

/-- The Rees algebra `⨁ I ^ n` as a graded algebra of sheaves. -/
def reesSheafGradedAlgebra : SheafGradedAlgebra X :=
  toSheafGradedAlgebra (reesGradedAlgebra I) (reesIsCommutative I)
    (reesVanishesInNegativeDegrees I) (reesIsQuasicoherent I)

/-! ### The two glueings of the relative `Proj` of the Rees algebra agree -/

/-- The sections of the Rees algebra over an open are a graded commutative ring. Instance search
does not unfold `reesSituation`. -/
instance gcommRingReesSituation (U : X.Opens) :
    DirectSum.GCommRing ((reesSituation I).sectionPieces U) :=
  DCAG.RelativeProj.Situation.sectionRingGradedRing (reesSituation I) U

/-- The grading of the ring of sections of the Rees algebra over an open. Instance search does not
unfold `reesSituation`. -/
instance gradedRingReesSituation (U : X.Opens) :
    GradedRing ((reesSituation I).sectionRingGrading U) :=
  DCAG.RelativeProj.Situation.sectionRingGradingGradedRing (reesSituation I) U

/-- The homomorphism from the graded ring of sections of `reesSheafGradedAlgebra` to that of
`reesSituation`. -/
def reesChartHom (U : X.AffineZariskiSite) :
    ((reesSheafGradedAlgebra I).toGradedAlgebra).grading U →+*ᵍ
      (reesSituation I).sectionRingGrading
        (DCAG.AlgebraicGeometry.ProjPresentation.siteAffineOpen U).1 :=
  situationSectionGradedHom (reesGradedAlgebra I) (reesIsCommutative I)
    (reesVanishesInNegativeDegrees I) (reesIsQuasicoherent I) U.toOpens

/-- The inverse of `reesChartHom`. -/
def reesChartInv (U : X.AffineZariskiSite) :
    (reesSituation I).sectionRingGrading
        (DCAG.AlgebraicGeometry.ProjPresentation.siteAffineOpen U).1 →+*ᵍ
      ((reesSheafGradedAlgebra I).toGradedAlgebra).grading U :=
  situationSectionGradedInv (reesGradedAlgebra I) (reesIsCommutative I)
    (reesVanishesInNegativeDegrees I) (reesIsQuasicoherent I) U.toOpens

/-- `reesChartHom` is compatible with the maps from the functions on `U` in degree zero. -/
theorem strZero_comp_reesChartHom (U : X.AffineZariskiSite) :
    ((reesSheafGradedAlgebra I).toGradedAlgebra).strZero U ≫
        CommRingCat.ofHom (reesChartHom I U).gradedZeroRingHom =
      (DCAG.RelativeProj.Situation.chartData (reesSituation I)).base
        (DCAG.AlgebraicGeometry.ProjPresentation.siteAffineOpen U) := by
  refine CommRingCat.hom_ext (RingHom.ext fun r ↦ Subtype.ext ?_)
  refine Eq.trans (congrArg (situationSectionRingEquiv (reesGradedAlgebra I)
    (reesIsCommutative I) (reesVanishesInNegativeDegrees I) (reesIsQuasicoherent I) U.toOpens)
    (((reesSheafGradedAlgebra I).toGradedAlgebra).coe_strZero_apply U r)) ?_
  refine Eq.trans (situationSectionRingEquiv_strHom (reesGradedAlgebra I) (reesIsCommutative I)
    (reesVanishesInNegativeDegrees I) (reesIsQuasicoherent I) U.toOpens r) ?_
  exact (DCAG.AlgebraicGeometry.RelativeProj.projZeroRingHom'_coe_of_mem _
    (DCAG.RelativeProj.Situation.sectionRingBaseMap_mem_zero
      (reesSituation I) U.toOpens r)).symm

/-- The relative `Proj` of `reesSheafGradedAlgebra` and that of `reesSituation` are isomorphic over
`X`. -/
theorem exists_iso_relativeProj_reesSituation :
    ∃ e : (DCAG.AlgebraicGeometry.RelativeProj.relativeProj
          (reesSheafGradedAlgebra I)).scheme ≅
        DCAG.RelativeProj.Situation.relativeProj (reesSituation I),
      e.hom ≫ DCAG.RelativeProj.Situation.relativeProjToBase (reesSituation I) =
        (DCAG.AlgebraicGeometry.RelativeProj.relativeProj (reesSheafGradedAlgebra I)).toBase :=
  DCAG.AlgebraicGeometry.ProjPresentation.exists_iso_relativeProj
    (DCAG.RelativeProj.Situation.chartData (reesSituation I))
    ((reesSheafGradedAlgebra I).toGradedAlgebra)
    (reesChartHom I) (reesChartInv I)
    (fun U ↦ situationSectionGradedInv_comp_hom (reesGradedAlgebra I) (reesIsCommutative I)
      (reesVanishesInNegativeDegrees I) (reesIsQuasicoherent I) U.toOpens)
    (fun U ↦ situationSectionGradedHom_comp_inv (reesGradedAlgebra I) (reesIsCommutative I)
      (reesVanishesInNegativeDegrees I) (reesIsQuasicoherent I) U.toOpens)
    (fun _ _ h ↦ GradedRingHom.ext fun x ↦
      situationSectionRingEquiv_resRingHom (reesGradedAlgebra I) (reesIsCommutative I)
        (reesVanishesInNegativeDegrees I) (reesIsQuasicoherent I) h x)
    (strZero_comp_reesChartHom I)

/-! ### The relative `Proj` of the Rees algebra is the blowup -/

/-- The relative `Proj` of `reesSheafGradedAlgebra` is the blowup in `I`, over `X`. -/
theorem exists_iso_relativeProj_reesSheafGradedAlgebra_blowUp :
    ∃ e : (DCAG.AlgebraicGeometry.RelativeProj.relativeProj
          (reesSheafGradedAlgebra I)).scheme ≅ AlgebraicGeometry.blowUp I,
      e.hom ≫ AlgebraicGeometry.blowUpToBase I =
        (DCAG.AlgebraicGeometry.RelativeProj.relativeProj
          (reesSheafGradedAlgebra I)).toBase := by
  obtain ⟨e, he⟩ := exists_iso_relativeProj_reesSituation I
  refine ⟨e ≪≫ reesSituationBlowUpIso I, ?_⟩
  rwa [Iso.trans_hom, Category.assoc, reesSituationBlowUpIso_hom_blowUpToBase I]

/-! ### Finiteness conditions for the Rees algebra of an ideal of finite type -/

/-- The powers of an ideal sheaf of finite type are of finite type. -/
theorem isFiniteType_pow (hI : I.IsFiniteType) (n : ℕ) : (I ^ n).IsFiniteType := fun U ↦ by
  rw [Scheme.IdealSheafData.ideal_pow]
  exact (hI U).pow

/-- If `I` is of finite type, then so are the homogeneous parts of its Rees algebra. -/
theorem isFiniteType_reesSheafGradedAlgebra_piece (hI : I.IsFiniteType) (n : ℕ) :
    SheafOfModules.IsFiniteType.{u, u, u} ((reesSheafGradedAlgebra I).piece (n : ℤ)) :=
  SheafOfModules.IsFiniteType.of_iso
    (DCAG.FiniteTypeIdealSheaf.isFiniteType_unitSubmodule (I ^ n) (isFiniteType_pow I hI n))
    (DCAG.ClosedSubscheme.unitSubmoduleIsoKernel (I ^ n))

/-- If `I` is of finite type, then the relative `Proj` of its Rees algebra is quasi-compact over
`X`. -/
theorem quasiCompact_relativeProj_reesSheafGradedAlgebra_toBase (hI : I.IsFiniteType) :
    QuasiCompact (DCAG.AlgebraicGeometry.RelativeProj.relativeProj
      (reesSheafGradedAlgebra I)).toBase := by
  obtain ⟨e, he⟩ := exists_iso_relativeProj_reesSheafGradedAlgebra_blowUp I
  have hb : QuasiCompact (AlgebraicGeometry.blowUpToBase I) := quasiCompact_blowUpToBase hI
  rw [← he]
  infer_instance

end DCAG.Blowup

end
