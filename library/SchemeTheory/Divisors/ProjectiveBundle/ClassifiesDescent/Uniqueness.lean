/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/ClassifiesDescent/Uniqueness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.MorphismToProjUniversal
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjDegreeOneRepresents
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.ClassifiesDescent.ExistsClassifies
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.MappingInSheafGraded
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBridge.DegreeOneProductsGlue
public import SchemeTheory.ConstructionsOfSchemes.SymGenDegreeOne.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackRatio.ChartHom
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Sections of a projective bundle are invertible quotients

Let `F` be a quasi-coherent module on a scheme `X`. A section of `𝐏(F) ⟶ X` is determined by the
invertible quotient of `F` that it classifies. Hence sections correspond bijectively to isomorphism
classes of invertible quotients.

Over an affine open `V` on which the quotient `q` is trivial, a section maps into the basic open of
a section `m₀` of `F` with `e (q m₀) = 1`, and there it is given by the ring homomorphism that sends
`m / m₀` to `e (q m)`.

## Main definitions

* `DCAG.RelativeProj.projectiveBundleSectionsEquiv`: the bijection.

## Main results

* `DCAG.RelativeProj.preimage_basicOpen_sectionChartMap_eq_top`: a section maps into the basic open
  of `m₀`.
* `DCAG.RelativeProj.chartHomEquiv_sectionChartMap_localDegreeOne`: the ring homomorphism on `m /
  m₀`.
* `DCAG.RelativeProj.eq_of_classifies_tautologicalDatum`: a section is determined by the quotient.
* `DCAG.RelativeProj.isUniversal_tautologicalDatum`

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open DCAG.AlgebraicGeometry.ModuleHomGlue

universe u

namespace DCAG.RelativeProj

open DCAG.Divisors

variable {X : Scheme.{u}} {F : X.Modules} [F.IsQuasicoherent]

variable {L : X.Modules}
  [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]

/-! ### The image of a section over an affine open -/

section StandardOpen

open Opposite
open DCAG.AlgebraicGeometry.MorphismsIntoProj
open DCAG.AlgebraicGeometry.MorphismToProjUniversal (preimage_basicOpen_eq_nonvanishingOpen)
open DCAG.AlgebraicGeometry.ProjChartAlphaInstance
open DCAG.AlgebraicGeometry.ProjChartCocycleMatch (resTop_pullbackSectionHom)
open DCAG.AlgebraicGeometry.ProjDegreeOneRepresents
open DCAG.AlgebraicGeometry.ProjF1Dehomogenization
open DCAG.Chow.GenuineChern (resTop app_resTop)
open DCAG.SymGraded

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf

variable (V : X.Opens) (hV : IsAffineOpen V) (q : F ⟶ L)
  (e : L.over V ≅ SheafOfModules.unit (X.ringCatSheaf.over V))
  (σ : X ⟶ projectiveBundle X F) (hσ : σ ≫ projectiveBundleToBase X F = 𝟙 X)
  (α : (Scheme.Modules.pullback σ).obj (tautologicalDatumTwist F) ≅ L)

omit [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] in
/-- Let a section `σ` classify `q`. The trivialization over `V` of the pullback of the twisting
sheaf maps the pullback of the section given by `x` to the restriction of `e (q x)`. -/
public theorem classifyingTrivialisationOfSection_hom_pullbackSection_top
    (hα : (tautologicalDatum F).pullbackQuotientMap σ hσ ≫ α.hom = q)
    (hf : V.ι ⁻¹ᵁ V ≤ sectionChartMap V σ hσ hV ⁻¹ᵁ ⊤)
    (ht : (⊤ : V.toScheme.Opens) ≤ sectionChartMap V σ hσ hV ⁻¹ᵁ ⊤) (x : Γ(F, V)) :
    (classifyingTrivialisationOfSection V hV e σ hσ α).hom.val.app (op ⊤)
        (Scheme.Modules.pullbackSection (sectionChartMap V σ hσ hV)
          (AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf
            ((schemeSheafGradedAlgebra F
              (isQuasicoherentPieces_of_isQuasicoherent F)).grading V) 1) ⊤ ⊤ ht
          (DCAG.ProjectiveBundleConormal.chartDegreeOneSection F
            (isQuasicoherentPieces_of_isQuasicoherent F) hV x))
      = resTop (SheafOfModules.unit V.toScheme.ringCatSheaf) V.ι_preimage_self.ge
          (ofPushforwardUnit V.ι ((trivializedQuotientHom V q e).val.app (op V) x)) :=
  (congrArg
      ((classifyingTrivialisationOfSection V hV e σ hσ α).hom.val.app (op ⊤))
      (resTop_pullbackSectionHom (sectionChartMap V σ hσ hV) _ ⊤ hf ht
        V.ι_preimage_self.ge _).symm).trans
    ((app_resTop (classifyingTrivialisationOfSection V hV e σ hσ α).hom
        V.ι_preimage_self.ge _).trans
      (congrArg (resTop (SheafOfModules.unit V.toScheme.ringCatSheaf) V.ι_preimage_self.ge)
        (classifyingTrivialisationOfSection_hom_pullbackSection V hV q e σ hσ α hα hf x)))

/-- The restriction to `⊤` of a function on `V.ι ⁻¹ᵁ V` with value `1` is `1`. -/
private theorem resTop_ofPushforwardUnit_eq_one {x : (pushforwardUnit V.ι).val.obj (op V)}
    (hx : ofPushforwardUnit V.ι x = 1) :
    resTop (SheafOfModules.unit V.toScheme.ringCatSheaf) V.ι_preimage_self.ge
      (ofPushforwardUnit V.ι x) = (1 : Γ(V.toScheme, (⊤ : V.toScheme.Opens))) :=
  (congrArg (resTop (SheafOfModules.unit V.toScheme.ringCatSheaf) V.ι_preimage_self.ge) hx).trans
    (map_one (V.toScheme.presheaf.map (homOfLE V.ι_preimage_self.ge).op).hom)

omit [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] in
/-- Let a section `σ` classify `q` and let `e (q m₀) = 1`. Over `V` the section maps into the basic
open of the element given by `m₀`. -/
public theorem preimage_basicOpen_sectionChartMap_eq_top
    (hα : (tautologicalDatum F).pullbackQuotientMap σ hσ ≫ α.hom = q)
    {m₀ : Γ(F, V)}
    (hm₀ : ofPushforwardUnit V.ι
      ((trivializedQuotientHom V q e).val.app (op V) m₀) = 1) :
    sectionChartMap V σ hσ hV ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen
        ((schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).grading V)
        (localDegreeOne V m₀).1 = ⊤ := by
  have htop : AlgebraicGeometry.Proj.degreeOpen
      ((schemeSheafGradedAlgebra F
        (isQuasicoherentPieces_of_isQuasicoherent F)).grading V) 1 = ⊤ :=
    degreeOpen_one_eq_top _ (adjoin_grading_one_eq_top F V
      (isQuasicoherentPieces_of_isQuasicoherent F) hV)
  have hφ₀ := toProj_factorThroughDegreeOpenOne
    ((schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).grading V)
    htop (sectionChartMap V σ hσ hV)
  have ht : (⊤ : V.toScheme.Opens) ≤ sectionChartMap V σ hσ hV ⁻¹ᵁ ⊤ := le_top
  have hf : V.ι ⁻¹ᵁ V ≤ sectionChartMap V σ hσ hV ⁻¹ᵁ ⊤ := le_top
  have ht0 : (⊤ : V.toScheme.Opens) ≤ toProj _ (factorThroughDegreeOpenOne
      ((schemeSheafGradedAlgebra F
        (isQuasicoherentPieces_of_isQuasicoherent F)).grading V)
      htop (sectionChartMap V σ hσ hV)) ⁻¹ᵁ ⊤ := le_top
  refine (congrArg (fun k : V.toScheme ⟶ AlgebraicGeometry.Proj
      ((schemeSheafGradedAlgebra F
        (isQuasicoherentPieces_of_isQuasicoherent F)).grading V) ↦
      k ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen _ (localDegreeOne V m₀).1) hφ₀).symm.trans ?_
  refine (preimage_basicOpen_eq_nonvanishingOpen _ _ (localDegreeOne V m₀)).trans ?_
  refine nonvanishingOpen_pullbackSection_eq_top hφ₀ _
    (classifyingTrivialisationOfSection V hV e σ hσ α) ht0 ht
    (chartDegreeOneSection_eq_degreeSection_localDegreeOne V hV m₀).symm
    (pullbackDegreeSection_eq_pullbackSection _ _ (localDegreeOne V m₀) ht0) ?_ isUnit_one
  exact (classifyingTrivialisationOfSection_hom_pullbackSection_top
    V hV q e σ hσ α hα hf ht m₀).trans (resTop_ofPushforwardUnit_eq_one V hm₀)

end StandardOpen

/-! ### The ring homomorphism of a section over an affine open -/

section ChartValue

open Opposite
open DCAG.AlgebraicGeometry.ProjF1Dehomogenization
open DCAG.AlgebraicGeometry.ProjF1DegreeOneChart (chartHomEquiv)
open DCAG.Chow.GenuineChern (resTop)
open DCAG.SymGraded
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf

/-- Functions act on the unit module by multiplication. -/
public theorem unit_smul_eq_mul {Y : Scheme.{u}} (U : Y.Opens) (c x : Γ(Y, U)) :
    c • (x : Γ(SheafOfModules.unit Y.ringCatSheaf, U)) = c * x := rfl

/-- If a trivialization maps `u` to `r` and `u₀` to `w`, and `u` is `c` times `u₀`, then `c * w =
r`. -/
public theorem eq_of_smul_frame_app {Y : Scheme.{u}} (M : Y.Modules)
    (ε : M ≅ SheafOfModules.unit Y.ringCatSheaf)
    {v v₀ u u₀ : Γ(M, (⊤ : Y.Opens))} {c r w : Γ(Y, (⊤ : Y.Opens))}
    (hv : v = (M.smul c).asHom.hom v₀) (huv : u = v) (hu0 : u₀ = v₀)
    (h1 : ε.hom.val.app (op ⊤) u = r)
    (h0 : ε.hom.val.app (op ⊤) u₀ = w) : c * w = r := by
  subst huv
  subst hu0
  subst hv
  subst h0
  refine Eq.symm (h1.symm.trans ?_)
  refine Eq.trans (Scheme.Modules.Hom.app_smul ε.hom c u₀) ?_
  exact unit_smul_eq_mul ⊤ c _

variable (V : X.Opens) (hV : IsAffineOpen V) (q : F ⟶ L)
  (e : L.over V ≅ SheafOfModules.unit (X.ringCatSheaf.over V))
  (σ : X ⟶ projectiveBundle X F) (hσ : σ ≫ projectiveBundleToBase X F = 𝟙 X)
  (α : (Scheme.Modules.pullback σ).obj (tautologicalDatumTwist F) ≅ L)

omit [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] in
/-- Let a section `σ` classify `q` and let `e (q m₀) = 1`. The ring homomorphism of `σ` over `V`
maps the fraction `m / m₀` to `e (q m)`. -/
public theorem chartHomEquiv_sectionChartMap_localDegreeOne
    (hα : (tautologicalDatum F).pullbackQuotientMap σ hσ ≫ α.hom = q)
    {m₀ : Γ(F, V)}
    (hm₀ : ofPushforwardUnit V.ι
      ((trivializedQuotientHom V q e).val.app (op V) m₀) = 1)
    (m : Γ(F, V)) :
    (chartHomEquiv ((schemeSheafGradedAlgebra F
            (isQuasicoherentPieces_of_isQuasicoherent F)).grading V)
          (localDegreeOne V m₀).2 Nat.one_pos V.toScheme
          ⟨sectionChartMap V σ hσ hV,
            preimage_basicOpen_sectionChartMap_eq_top V hV q e σ hσ α hα hm₀⟩).hom
        (HomogeneousLocalization.Away.mk _ (localDegreeOne V m₀).2 1
          (localDegreeOne V m).1 (by simp))
      = resTop (SheafOfModules.unit V.toScheme.ringCatSheaf) V.ι_preimage_self.ge
          (ofPushforwardUnit V.ι
            ((trivializedQuotientHom V q e).val.app (op V) m)) := by
  have hg := preimage_basicOpen_sectionChartMap_eq_top V hV q e σ hσ α hα hm₀
  have hf : V.ι ⁻¹ᵁ V ≤ sectionChartMap V σ hσ hV ⁻¹ᵁ ⊤ := le_top
  have ht : (⊤ : V.toScheme.Opens) ≤ sectionChartMap V σ hσ hV ⁻¹ᵁ ⊤ := le_top
  have hsm := DCAG.TwistPullbackRatio.pullbackSection_degreeSection_eq_smul
    ((schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).grading V)
    (localDegreeOne V m).2 (localDegreeOne V m₀).2 (sectionChartMap V σ hσ hV) hg
  have huv := fun x : Γ(F, V) ↦
    (congrArg
        (Scheme.Modules.pullbackSection (sectionChartMap V σ hσ hV) _ ⊤ ⊤ ht)
        (chartDegreeOneSection_eq_degreeSection_localDegreeOne V hV x)).trans
      (Scheme.Modules.pullbackSection_res (sectionChartMap V σ hσ hV) _ le_top ⊤ hg.ge _).symm
  exact (mul_one _).symm.trans
    (eq_of_smul_frame_app _ (classifyingTrivialisationOfSection V hV e σ hσ α)
      hsm (huv m) (huv m₀)
      (classifyingTrivialisationOfSection_hom_pullbackSection_top V hV q e σ hσ α hα hf ht m)
      ((classifyingTrivialisationOfSection_hom_pullbackSection_top
        V hV q e σ hσ α hα hf ht m₀).trans (resTop_ofPushforwardUnit_eq_one V hm₀)))

end ChartValue

/-! ### Uniqueness and the bijection -/

section Uniqueness

open Opposite
open DCAG.AlgebraicGeometry.ProjF1Dehomogenization
open DCAG.AlgebraicGeometry.ProjF1DegreeOneChart (chartHomEquiv)
open DCAG.SymGraded

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf

/-- Every element of degree one of `Γ(V, Sym F)` is given by a section of `F` over `V`. -/
public theorem exists_localDegreeOne_eq (V : X.Opens)
    {z : (schemeSheafGradedAlgebra F
      (isQuasicoherentPieces_of_isQuasicoherent F)).sectionRing V}
    (hz : z ∈ (schemeSheafGradedAlgebra F
      (isQuasicoherentPieces_of_isQuasicoherent F)).grading V 1) :
    ∃ m : Γ(F, V), (localDegreeOne V m).1 = z := by
  obtain ⟨y, rfl⟩ := hz
  refine ⟨(Scheme.Modules.symmetricAlgebraGenIso X F).inv.val.app (op V) y,
    congrArg (DirectSum.of _ 1) ?_⟩
  exact (SheafOfModules.comp_val_app_apply
      (Scheme.Modules.symmetricAlgebraGenIso X F).inv
      (Scheme.Modules.symmetricAlgebraGen X F) (op V) y).symm.trans
    (congrArg
      (fun φ : (Scheme.Modules.symmetricAlgebra X F).piece 1 ⟶
          (Scheme.Modules.symmetricAlgebra X F).piece 1 ↦ φ.val.app (op V) y)
      (Scheme.Modules.symmetricAlgebraGenIso X F).inv_hom_id)

/-- Two sections of `𝐏(F) ⟶ X` that classify `q` agree over an affine open on which `L` is trivial.
-/
public theorem ι_comp_eq_of_classifies (V : X.Opens) (hV : IsAffineOpen V) (q : F ⟶ L) [Epi q]
    (e : L.over V ≅ SheafOfModules.unit (X.ringCatSheaf.over V))
    (σ : X ⟶ projectiveBundle X F) (hσ : σ ≫ projectiveBundleToBase X F = 𝟙 X)
    (α : (Scheme.Modules.pullback σ).obj (tautologicalDatumTwist F) ≅ L)
    (hα : (tautologicalDatum F).pullbackQuotientMap σ hσ ≫ α.hom = q)
    (σ' : X ⟶ projectiveBundle X F) (hσ' : σ' ≫ projectiveBundleToBase X F = 𝟙 X)
    (α' : (Scheme.Modules.pullback σ').obj (tautologicalDatumTwist F) ≅ L)
    (hα' : (tautologicalDatum F).pullbackQuotientMap σ' hσ' ≫ α'.hom = q) :
    V.ι ≫ σ = V.ι ≫ σ' := by
  obtain ⟨m₀, hm₀⟩ := exists_app_trivializedQuotientHom_eq_one V q e
    (surjective_app_of_isAffineOpen_of_epi q hV)
  have hchart : chartHomEquiv ((schemeSheafGradedAlgebra F
            (isQuasicoherentPieces_of_isQuasicoherent F)).grading V)
          (localDegreeOne V m₀).2 Nat.one_pos V.toScheme
          ⟨sectionChartMap V σ hσ hV,
            preimage_basicOpen_sectionChartMap_eq_top V hV q e σ hσ α hα hm₀⟩
      = chartHomEquiv ((schemeSheafGradedAlgebra F
            (isQuasicoherentPieces_of_isQuasicoherent F)).grading V)
          (localDegreeOne V m₀).2 Nat.one_pos V.toScheme
          ⟨sectionChartMap V σ' hσ' hV,
            preimage_basicOpen_sectionChartMap_eq_top V hV q e σ' hσ' α' hα' hm₀⟩ := by
    refine CommRingCat.hom_ext
      (DCAG.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra.away_ringHom_ext_degree_one
        _ V (adjoin_grading_one_eq_top F V (isQuasicoherentPieces_of_isQuasicoherent F) hV)
        (localDegreeOne V m₀).2 fun z hz ↦ ?_)
    obtain ⟨m, hmz⟩ := exists_localDegreeOne_eq V hz
    subst hmz
    exact (chartHomEquiv_sectionChartMap_localDegreeOne V hV q e σ hσ α hα hm₀ m).trans
      (chartHomEquiv_sectionChartMap_localDegreeOne V hV q e σ' hσ' α' hα' hm₀ m).symm
  have hmap := DCAG.AlgebraicGeometry.ProjF1DegreeOneChart.eq_of_chartHomEquiv_eq
    ((schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).grading V)
    (localDegreeOne V m₀).2 Nat.one_pos _ _ hchart
  exact (cancel_mono (bundlePresentationIso F).inv).mp
    ((sectionChartMap_comp_chart V σ hσ hV).trans
      ((congrArg (fun k : V.toScheme ⟶ AlgebraicGeometry.Proj ((schemeSheafGradedAlgebra F
            (isQuasicoherentPieces_of_isQuasicoherent F)).grading V) ↦
          k ≫ (symGradedBundle F).chart V hV) hmap).trans
        (sectionChartMap_comp_chart V σ' hσ' hV).symm))

/-- Two sections of `𝐏(F) ⟶ X` that classify the same invertible quotient are equal. -/
@[ega "II 4.2.3" "partial"]
public theorem eq_of_classifies_tautologicalDatum (σ σ' : X ⟶ projectiveBundle X F)
    (hσ : σ ≫ projectiveBundleToBase X F = 𝟙 X)
    (hσ' : σ' ≫ projectiveBundleToBase X F = 𝟙 X)
    (Q : DCAG.Divisors.InvertibleQuotient X F)
    (h : (tautologicalDatum F).Classifies σ hσ Q)
    (h' : (tautologicalDatum F).Classifies σ' hσ' Q) : σ = σ' := by
  have : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property Q.L :=
    Q.invertible
  have : Epi Q.q := Q.epi
  obtain ⟨α, hα⟩ := h
  obtain ⟨α', hα'⟩ := h'
  have hcov : TopologicalSpace.IsOpenCover (fun Vt : TrivAffineOpens Q.L ↦ Vt.1.1) :=
    top_le_iff.mp fun x _ ↦ by
      obtain ⟨Vt, hxV, -⟩ := exists_trivAffineOpen_mem_le (L := Q.L) (U := ⊤) (x := x) trivial
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨Vt, hxV⟩
  refine Scheme.Cover.hom_ext
    (X.openCoverOfIsOpenCover (fun Vt : TrivAffineOpens Q.L ↦ Vt.1.1) hcov) σ σ' fun Vt ↦ ?_
  exact ι_comp_eq_of_classifies Vt.1.1 Vt.1.2 Q.q Vt.2.some σ hσ α hα σ' hσ' α' hα'

/-- The tautological datum of a projective bundle is universal. -/
@[ega "II 4.2.5" "special case"]
public instance isUniversal_tautologicalDatum : (tautologicalDatum F).IsUniversal where
  exists_classifies := exists_classifies_tautologicalDatum
  eq_of_classifies := eq_of_classifies_tautologicalDatum

/-- The bijection between the sections of `𝐏(F) ⟶ X` and the isomorphism classes of invertible
quotients of `F`, for `F` quasi-coherent. A section `σ` corresponds to the pullback along `σ` of the
tautological quotient. -/
public def projectiveBundleSectionsEquiv :
    { σ : X ⟶ projectiveBundle X F // σ ≫ projectiveBundleToBase X F = 𝟙 X } ≃
      DCAG.Divisors.InvertibleQuotientClass X F :=
  (tautologicalDatum F).sectionsEquivInvertibleQuotients

end Uniqueness

end DCAG.RelativeProj

end
