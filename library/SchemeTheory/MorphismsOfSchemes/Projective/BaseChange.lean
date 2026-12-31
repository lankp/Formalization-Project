/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Projective/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.Descent.SectionUniverseLiftColimits
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.Categories.Functor.Bifunctor
public import SchemeTheory.LimitsOfSchemes.RestrictSections
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import SchemeTheory.MorphismsOfSchemes.Projective.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjPresentationCompare.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjPresentationCompare.SymSectionRing
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.ProjectiveBundleBaseChange
public import Preliminaries.SheavesOfModules.FiniteType
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Base change of a projective morphism

## Main results

* `AlgebraicGeometry.projectiveBundlePresentationsAgree`: the projective bundles
  `DCAG.SymGraded.schemeProjectiveBundle` and `DCAG.RelativeProj.projectiveBundle` of a
  quasi-coherent module are isomorphic over the base.
* `AlgebraicGeometry.projectiveBundleBaseChangeComparison`: `𝐏(g^* ℰ) ≅ S' ×_S 𝐏(ℰ)` over `S'`.
* `AlgebraicGeometry.IsProjective.pullback_fst`, `AlgebraicGeometry.IsProjective.of_isPullback`: a
  base change of a projective morphism is projective.
* `AlgebraicGeometry.IsProjective.isLocallyProjective`: a projective morphism is locally projective.

## References

* [Stacks Project, Tag 01O3](https://stacks.math.columbia.edu/tag/01O3)
* [Stacks Project, Tag 01W8](https://stacks.math.columbia.edu/tag/01W8)
* [Stacks Project, Tag 02V6](https://stacks.math.columbia.edu/tag/02V6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.SymGraded DCAG.RelativeProj

universe u

namespace AlgebraicGeometry

/-! ### Projective bundles -/

/-- The projective bundles `DCAG.SymGraded.schemeProjectiveBundle` and
`DCAG.RelativeProj.projectiveBundle` of a quasi-coherent module are isomorphic over the base. -/
theorem projectiveBundlePresentationsAgree {S : Scheme.{u}} (E : S.Modules) [E.IsQuasicoherent]
    (hqc : IsQuasicoherentPieces E) :
    ∃ b : (schemeProjectiveBundle E hqc).scheme ≅ DCAG.RelativeProj.projectiveBundle S E,
      b.hom ≫ DCAG.RelativeProj.projectiveBundleToBase S E =
        (schemeProjectiveBundle E hqc).toBase := by
  refine DCAG.AlgebraicGeometry.ProjPresentation.exists_iso_relativeProj_of_inverse
    (DCAG.RelativeProj.Situation.chartData (symSituation E))
    (situationSheafGradedAlgebra E hqc).toGradedAlgebra
    (fun U ↦ situationGradedHom E hqc U.toOpens)
    (fun U ↦ situationSectionRingHomInv E hqc U.toOpens)
    (fun U ↦ situationSectionRingHomInv_hom E hqc U.toOpens)
    (fun U ↦ situationSectionRingHom_inv E hqc U.toOpens)
    (fun U ↦ situationSectionRingHomInv_mem E hqc U.toOpens)
    (fun U V h ↦ situationGradedHom_res E hqc U.toOpens V.toOpens h) ?_
  intro U
  refine CommRingCat.hom_ext (RingHom.ext fun r ↦ Subtype.ext ?_)
  exact (congrArg (situationSectionRingHom E hqc U.toOpens)
      (((situationSheafGradedAlgebra E hqc).toGradedAlgebra).coe_strZero_apply U r)).trans
    ((situationSectionRingHom_strHom E hqc U.toOpens r).trans
      (DCAG.AlgebraicGeometry.RelativeProj.projZeroRingHom'_coe_of_mem _
        (DCAG.RelativeProj.Situation.sectionRingBaseMap_mem_zero
          (symSituation E) U.toOpens r)).symm)

/-- Let `g : S' ⟶ S` be a morphism, `ℰ` a quasi-coherent `𝒪_S`-module and `ℰ' ≅ g^* ℰ`. Then
`𝐏(ℰ') ≅ S' ×_S 𝐏(ℰ)` over `S'` ([Stacks, Tag 01O3]). -/
@[ega "II 4.1.3"]
theorem projectiveBundleBaseChangeComparison {S S' : Scheme.{u}} (g : S' ⟶ S) (E : S.Modules)
    [E.IsQuasicoherent] (hqc : IsQuasicoherentPieces E) (E' : S'.Modules) [E'.IsQuasicoherent]
    (hqc' : IsQuasicoherentPieces E') (hE : E' ≅ (Scheme.Modules.pullback g).obj E) :
    ∃ e : (schemeProjectiveBundle E' hqc').scheme ≅
        pullback g (schemeProjectiveBundle E hqc).toBase,
      e.hom ≫ pullback.fst g (schemeProjectiveBundle E hqc).toBase =
        (schemeProjectiveBundle E' hqc').toBase := by
  obtain ⟨b, hbase⟩ := projectiveBundlePresentationsAgree E hqc
  obtain ⟨b', hbase'⟩ := projectiveBundlePresentationsAgree E' hqc'
  have key : IsPullback ((schemeProjectiveBundle E' hqc').toBase)
      (b'.hom ≫ DCAG.RelativeProj.projectiveBundleBaseChange g E E' hE ≫ b.inv) g
      ((schemeProjectiveBundle E hqc).toBase) := by
    refine (DCAG.RelativeProj.isPullback_projectiveBundleToBase_baseChange g E E' hE).of_iso
      b'.symm (Iso.refl _) b.symm (Iso.refl _) ?_ ?_ ?_ ?_
    · simp [← hbase']
    · simp
    · simp
    · simp [← hbase]
  exact ⟨key.isoPullback, key.isoPullback_hom_fst⟩

/-! ### Base change of a projective morphism -/

/-- The composite of an isomorphism and a projective morphism is projective. -/
theorem IsProjective.comp_iso {A B S : Scheme.{u}} (e : A ≅ B) {h : B ⟶ S}
    (hh : IsProjective h) : IsProjective (e.hom ≫ h) := by
  obtain ⟨E, hq, hft, hqc, i, hi, rfl⟩ := hh
  exact ⟨E, hq, hft, hqc, e.hom ≫ i, inferInstance, Category.assoc _ _ _⟩

/-- A closed immersion into `S' ×_S 𝐏(ℰ)` composed with the projection to `S'` is projective. -/
private theorem isProjective_comp_fst_of_isClosedImmersion {X S S' : Scheme.{u}} (g : S' ⟶ S)
    (E : S.Modules) [E.IsQuasicoherent] [E.IsFiniteType] (hqc : IsQuasicoherentPieces E)
    {j : X ⟶ pullback g (schemeProjectiveBundle E hqc).toBase} [IsClosedImmersion j] :
    IsProjective (j ≫ pullback.fst g (schemeProjectiveBundle E hqc).toBase) := by
  have : ((Scheme.Modules.pullback g).obj E).IsQuasicoherent :=
    AlgebraicGeometry.Scheme.Modules.isQuasicoherent_pullback g E
  have : ((Scheme.Modules.pullback g).obj E).IsFiniteType :=
    AlgebraicGeometry.SheafOfModules.pullback_isFiniteType g.toLRSHom.toShHom E
  obtain ⟨e, he⟩ := projectiveBundleBaseChangeComparison g E hqc
    ((Scheme.Modules.pullback g).obj E)
    (isQuasicoherentPieces_of_isQuasicoherent _) (Iso.refl _)
  refine ⟨_, inferInstance, inferInstance, isQuasicoherentPieces_of_isQuasicoherent _,
    j ≫ e.inv, inferInstance, ?_⟩
  rw [Category.assoc, ← he, Iso.inv_hom_id_assoc]

/-- For `f : X ⟶ S` projective and `g : S' ⟶ S` arbitrary, the projection `S' ×_S X ⟶ S'` is
projective ([Stacks, Tag 02V6]). -/
@[stacks 02V6 "projective"]
theorem IsProjective.pullback_fst
    {X S S' : Scheme.{u}} {f : X ⟶ S} (g : S' ⟶ S) (hf : IsProjective f) :
    IsProjective (pullback.fst g f) := by
  obtain ⟨E, hq, hft, hqc, i, hi, hfac⟩ := hf
  have hcond : pullback.fst g f ≫ g =
      (pullback.snd g f ≫ i) ≫ (schemeProjectiveBundle E hqc).toBase := by
    rw [Category.assoc, hfac, pullback.condition]
  have hjfst : pullback.lift (pullback.fst g f) (pullback.snd g f ≫ i) hcond ≫
      pullback.fst g (schemeProjectiveBundle E hqc).toBase = pullback.fst g f :=
    pullback.lift_fst _ _ _
  have hjsnd : pullback.lift (pullback.fst g f) (pullback.snd g f ≫ i) hcond ≫
      pullback.snd g (schemeProjectiveBundle E hqc).toBase = pullback.snd g f ≫ i :=
    pullback.lift_snd _ _ _
  have hsq : IsPullback (pullback.snd g f)
      (pullback.lift (pullback.fst g f) (pullback.snd g f ≫ i) hcond) i
      (pullback.snd g (schemeProjectiveBundle E hqc).toBase) := by
    refine IsPullback.of_bot
      (v₂₁ := pullback.fst g (schemeProjectiveBundle E hqc).toBase) ?_ hjsnd.symm
      (IsPullback.of_hasPullback g (schemeProjectiveBundle E hqc).toBase).flip
    rw [hjfst, hfac]
    exact (IsPullback.of_hasPullback g f).flip
  have hj : IsClosedImmersion
      (pullback.lift (pullback.fst g f) (pullback.snd g f ≫ i) hcond) :=
    IsClosedImmersion.isStableUnderBaseChange.of_isPullback hsq hi
  have := isProjective_comp_fst_of_isClosedImmersion g E hqc
    (j := pullback.lift (pullback.fst g f) (pullback.snd g f ≫ i) hcond)
  rwa [hjfst] at this

/-- In a cartesian square, a base change of a projective morphism is projective. -/
theorem IsProjective.of_isPullback
    {T X S S' : Scheme.{u}}
    {p : T ⟶ S'} {q : T ⟶ X} {g : S' ⟶ S} {f : X ⟶ S}
    (sq : IsPullback p q g f) (hf : IsProjective f) : IsProjective p := by
  have h := IsProjective.comp_iso sq.isoPullback (IsProjective.pullback_fst g hf)
  rwa [sq.isoPullback_hom_fst] at h

/-- A projective morphism is locally projective. -/
theorem IsProjective.isLocallyProjective {X S : Scheme.{u}} {f : X ⟶ S} (hf : IsProjective f) :
    IsLocallyProjective f :=
  ⟨PUnit.{u + 1}, fun _ ↦ ⊤, by simp, fun _ ↦
    IsProjective.of_isPullback (isPullback_morphismRestrict f ⊤) hf⟩

end AlgebraicGeometry
