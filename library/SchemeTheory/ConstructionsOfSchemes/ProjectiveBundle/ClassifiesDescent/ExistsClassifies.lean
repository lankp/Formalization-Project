/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/ClassifiesDescent/ExistsClassifies.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.ClassifiesDescent.SectionChain
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Every invertible quotient is given by a section of the projective bundle

Let `ℱ` be a quasi-coherent sheaf on a scheme `X` and `π : ℙ(ℱ) ⟶ X` its projective bundle. Every
epimorphism `q : ℱ ⟶ ℒ` onto an invertible module is, up to isomorphism, the inverse image of
the tautological map under a section of `π`.

## Main definitions

* `DCAG.RelativeProj.classifyingTrivialisationOfSection`: a trivialization of `ℒ` over an affine
  open `V` gives one of the twisting sheaf of the chart over `V`, pulled back to `V`.

## Main results

* `DCAG.RelativeProj.exists_classifies_tautologicalDatum`: every invertible quotient of `ℱ` is given
  by a section of `π`.
* `DCAG.RelativeProj.classifyingTrivialisationOfSection_hom_pullbackSection`: the trivialization
  carries the section `x` of degree one to the function that `q x` gives.
* `DCAG.RelativeProj.nonvanishingOpen_pullbackSection_eq_top`: an inverse image of a section that a
  trivialization carries to a unit vanishes nowhere.

## References

* [Stacks, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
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

/-! ### The degree-one dictionary at an arbitrary section of `π` -/

section SectionClassify

open Opposite
open DCAG.AlgebraicGeometry.MorphismsIntoProj
open DCAG.AlgebraicGeometry.ProjF1Dehomogenization
open DCAG.AlgebraicGeometry.ProjInvertibleLocus
open DCAG.AlgebraicGeometry.RelativeProjDegreeOne (unitSection)
open DCAG.SymGraded

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf

variable (V : X.Opens) (hV : IsAffineOpen V) (q : F ⟶ L)
  (e : L.over V ≅ SheafOfModules.unit (X.ringCatSheaf.over V))
  (σ : X ⟶ projectiveBundle X F) (hσ : σ ≫ projectiveBundleToBase X F = 𝟙 X)
  (α : (Scheme.Modules.pullback σ).obj (tautologicalDatumTwist F) ≅ L)

/-- Let `σ` be a section of `π`. The restriction to `V` of the inverse image of the tautological map
under `σ` carries the inverse image of `x ∈ Γ(V, ℱ)` to the inverse image, under `σ` and the
inclusion of `V`, of the value of the tautological map at `x`. -/
theorem pullback_map_pullbackQuotientMap_unitSection (V : X.Opens)
    (σ : X ⟶ projectiveBundle X F) (hσ : σ ≫ projectiveBundleToBase X F = 𝟙 X) (x : Γ(F, V)) :
    ((Scheme.Modules.pullback V.ι).map
          ((tautologicalDatum F).pullbackQuotientMap σ hσ)).val.app
        (op (V.ι ⁻¹ᵁ V)) (unitSection V.ι F V x)
      = Scheme.Modules.pullbackSection V.ι
          ((Scheme.Modules.pullback σ).obj (tautologicalDatumTwist F))
          V (V.ι ⁻¹ᵁ V) le_rfl
          (Scheme.Modules.pullbackSection σ (tautologicalDatumTwist F)
            (projectiveBundleToBase X F ⁻¹ᵁ V) V
            (preimage_preimage_of_comp_eq_id (projectiveBundleToBase X F) σ hσ V).ge
            (Scheme.Modules.pullbackSection (bundlePresentationIso F).inv
              (DCAG.ProjectiveBundleSplitting.tautologicalTwist F
                (isQuasicoherentPieces_of_isQuasicoherent F))
              ((symGradedBundle F).toBase ⁻¹ᵁ V)
              (projectiveBundleToBase X F ⁻¹ᵁ V)
              (preimage_bundlePresentationIso_inv_preimage_toBase V).ge
              ((DCAG.ProjectiveBundleSplitting.tautologicalMap F
                  (isQuasicoherentPieces_of_isQuasicoherent F)).val.app
                (op ((symGradedBundle F).toBase ⁻¹ᵁ V))
                (unitSection (symGradedBundle F).toBase F V x)))) :=
  by
  have hb := (preimage_bundlePresentationIso_inv_preimage_toBase (F := F) V).ge
  have hinner := congrArg
    (fun y : Γ((Scheme.Modules.pullback (symGradedBundle F).toBase).obj F,
        (symGradedBundle F).toBase ⁻¹ᵁ V) =>
      Scheme.Modules.pullbackSection (bundlePresentationIso F).inv
        (DCAG.ProjectiveBundleSplitting.tautologicalTwist F
          (isQuasicoherentPieces_of_isQuasicoherent F))
        ((symGradedBundle F).toBase ⁻¹ᵁ V) (projectiveBundleToBase X F ⁻¹ᵁ V) hb
        ((DCAG.ProjectiveBundleSplitting.tautologicalMap F
            (isQuasicoherentPieces_of_isQuasicoherent F)).val.app
          (op ((symGradedBundle F).toBase ⁻¹ᵁ V)) y))
    (DCAG.ProjectiveBundleConormal.pullbackSection_preimage_self
      (symGradedBundle F).toBase F V le_rfl x)
  refine Eq.trans (congrArg
    (fun y : Γ((Scheme.Modules.pullback V.ι).obj F, V.ι ⁻¹ᵁ V) ↦
      ((Scheme.Modules.pullback V.ι).map
          ((tautologicalDatum F).pullbackQuotientMap σ hσ)).val.app (op (V.ι ⁻¹ᵁ V)) y)
    (DCAG.ProjectiveBundleConormal.pullbackSection_preimage_self V.ι F V le_rfl x).symm) ?_
  refine Eq.trans (Scheme.Modules.pullbackSection_naturality V.ι
    ((tautologicalDatum F).pullbackQuotientMap σ hσ) V (V.ι ⁻¹ᵁ V) le_rfl x) ?_
  exact congrArg
    (Scheme.Modules.pullbackSection V.ι
      ((Scheme.Modules.pullback σ).obj (tautologicalDatumTwist F)) V (V.ι ⁻¹ᵁ V) le_rfl)
    ((pullbackQuotientMap_tautologicalDatum_val_app σ hσ V
        (preimage_preimage_of_comp_eq_id (projectiveBundleToBase X F) σ hσ V).ge hb x).trans
      (congrArg
        (Scheme.Modules.pullbackSection σ (tautologicalDatumTwist F)
          (projectiveBundleToBase X F ⁻¹ᵁ V) V
          (preimage_preimage_of_comp_eq_id (projectiveBundleToBase X F) σ hσ V).ge) hinner))

omit [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] in
/-- Let the isomorphism `α : σ^* 𝒪(1) ≅ ℒ` carry the inverse image of the tautological map to `q`.
Then the restriction of the inverse image of the tautological map to `V`, followed by `α` and a
trivialization of `ℒ` over `V`, carries the inverse image of `x ∈ Γ(V, ℱ)` to the function that
`q x` gives. -/
theorem pullback_map_comp_classifyingIso_hom_unitSection
    (hα : (tautologicalDatum F).pullbackQuotientMap σ hσ ≫ α.hom = q) (x : Γ(F, V)) :
    ((Scheme.Modules.pullback V.ι).map ((tautologicalDatum F).pullbackQuotientMap σ hσ) ≫
          ((Scheme.Modules.pullback V.ι).mapIso α).hom ≫
            (pullbackIsoUnitOfOverIsoUnit V L e).hom).val.app
        (op (V.ι ⁻¹ᵁ V)) (unitSection V.ι F V x)
      = ofPushforwardUnit V.ι ((trivializedQuotientHom V q e).val.app (op V) x) :=
  have hmap : (Scheme.Modules.pullback V.ι).map
          ((tautologicalDatum F).pullbackQuotientMap σ hσ) ≫
        (Scheme.Modules.pullback V.ι).map α.hom =
      (Scheme.Modules.pullback V.ι).map q :=
    (CategoryTheory.Functor.map_comp (Scheme.Modules.pullback V.ι) _ _).symm.trans
      (congrArg (Scheme.Modules.pullback V.ι).map hα)
  (congrArg
      (fun z : (Scheme.Modules.pullback V.ι).obj F ⟶
          (Scheme.Modules.pullback V.ι).obj L =>
        (z ≫ (pullbackIsoUnitOfOverIsoUnit V L e).hom).val.app (op (V.ι ⁻¹ᵁ V))
          (unitSection V.ι F V x))
      hmap).trans
    (pullback_map_comp_pullbackIsoUnitOfOverIsoUnit_hom_unitSection V q e x)

/-- Let `σ` be a section of `π` and `α : σ^* 𝒪(1) ≅ ℒ`. A trivialization of `ℒ` over an affine open
`V` gives a trivialization of the inverse image of the twisting sheaf of `Proj Γ(V, Sym ℱ)` under
the morphism `V ⟶ Proj Γ(V, Sym ℱ)` of `σ`. -/
def classifyingTrivialisationOfSection :
    (Scheme.Modules.pullback (sectionChartMap V σ hσ hV)).obj
        (AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf
          ((schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).grading V)
          1) ≅
      SheafOfModules.unit V.toScheme.ringCatSheaf :=
  (restrictChartFactorisationTwistIso V hV σ (V.ι ≫ σ) rfl (sectionChartMap V σ hσ hV)
      (sectionChartMap_comp_chart V σ hσ hV)).symm ≪≫
    (Scheme.Modules.pullback V.ι).mapIso α ≪≫ pullbackIsoUnitOfOverIsoUnit V L e

omit [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] in
/-- Let `α : σ^* 𝒪(1) ≅ ℒ` carry the inverse image of the tautological map to `q`. The
trivialization `DCAG.RelativeProj.classifyingTrivialisationOfSection` carries the inverse image of
the section `x ∈ Γ(V, ℱ)` of degree one to the function that `q x` gives. -/
theorem classifyingTrivialisationOfSection_hom_pullbackSection
    (hα : (tautologicalDatum F).pullbackQuotientMap σ hσ ≫ α.hom = q)
    (hf : V.ι ⁻¹ᵁ V ≤ sectionChartMap V σ hσ hV ⁻¹ᵁ ⊤) (x : Γ(F, V)) :
    (classifyingTrivialisationOfSection V hV e σ hσ α).hom.val.app (op (V.ι ⁻¹ᵁ V))
        (Scheme.Modules.pullbackSection (sectionChartMap V σ hσ hV)
          (AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf
            ((schemeSheafGradedAlgebra F
              (isQuasicoherentPieces_of_isQuasicoherent F)).grading V) 1) ⊤ (V.ι ⁻¹ᵁ V) hf
          (DCAG.ProjectiveBundleConormal.chartDegreeOneSection F
            (isQuasicoherentPieces_of_isQuasicoherent F) hV x))
      = ofPushforwardUnit V.ι ((trivializedQuotientHom V q e).val.app (op V) x) := by
  have hτ : V.ι ⁻¹ᵁ V ≤ (V.ι ≫ σ) ⁻¹ᵁ (projectiveBundleToBase X F ⁻¹ᵁ V) :=
    (congrArg (fun U : X.Opens ↦ V.ι ⁻¹ᵁ U)
      (preimage_preimage_of_comp_eq_id (projectiveBundleToBase X F) σ hσ V)).ge
  have hobj := restrictChartFactorisationTwistIso_hom_pullbackSection V hV σ (V.ι ≫ σ) rfl
    (sectionChartMap V σ hσ hV) (sectionChartMap_comp_chart V σ hσ hV) (V.ι ⁻¹ᵁ V) le_rfl
    (preimage_preimage_of_comp_eq_id (projectiveBundleToBase X F) σ hσ V).ge hτ hf x
  have hmor : (restrictChartFactorisationTwistIso V hV σ (V.ι ≫ σ) rfl
          (sectionChartMap V σ hσ hV) (sectionChartMap_comp_chart V σ hσ hV)).hom ≫
        (classifyingTrivialisationOfSection V hV e σ hσ α).hom =
      ((Scheme.Modules.pullback V.ι).mapIso α).hom ≫
        (pullbackIsoUnitOfOverIsoUnit V L e).hom :=
    Iso.hom_inv_id_assoc _ _
  have htriv := comp_val_app_apply_eq
    ((Scheme.Modules.pullback V.ι).map ((tautologicalDatum F).pullbackQuotientMap σ hσ))
    (((Scheme.Modules.pullback V.ι).mapIso α).hom ≫ (pullbackIsoUnitOfOverIsoUnit V L e).hom)
    (V.ι ⁻¹ᵁ V) (pullback_map_pullbackQuotientMap_unitSection V σ hσ x)
  exact (comp_val_app_apply_eq
      (restrictChartFactorisationTwistIso V hV σ (V.ι ≫ σ) rfl (sectionChartMap V σ hσ hV)
        (sectionChartMap_comp_chart V σ hσ hV)).hom
      (classifyingTrivialisationOfSection V hV e σ hσ α).hom (V.ι ⁻¹ᵁ V) hobj).symm.trans
    ((DCAG.AlgebraicGeometry.PullbackUnit.val_app_congr hmor
        (op (V.ι ⁻¹ᵁ V)) _).trans
      (htriv.symm.trans
        (pullback_map_comp_classifyingIso_hom_unitSection V q e σ hσ α hα x)))

end SectionClassify

/-! ### The object comparison over a member of the cover, on the pulled-back tautological map -/

section CoverChain

open Opposite
open DCAG.AlgebraicGeometry.MorphismsIntoProj
open DCAG.AlgebraicGeometry.ProjChartAlphaInstance
open DCAG.AlgebraicGeometry.ProjF1Dehomogenization
open DCAG.AlgebraicGeometry.ProjInvertibleLocus
open DCAG.AlgebraicGeometry.ProjTwistPinnedChart
open DCAG.AlgebraicGeometry.RelativeProjDegreeOne (unitSection)
open DCAG.ProjGlobalSectionsAppTop (resTop)
open DCAG.ProjectiveFromSections (resT)
open DCAG.SymGraded

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf

variable (q : F ⟶ L) [Epi q] (Vt : TrivAffineOpens L)
  (et : L.over Vt.1.1 ≅ SheafOfModules.unit (X.ringCatSheaf.over Vt.1.1))

omit [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
  [Epi q] in
/-- The section of `π` over a member `V` of the cover maps `V` into the inverse image of `V` in
`ℙ(ℱ)`. -/
theorem preimage_self_le_localSection_preimage
    (hq : Function.Surjective (q.val.app (op Vt.1.1))) :
    Vt.1.1.ι ⁻¹ᵁ Vt.1.1 ≤
      localSection Vt.1.1 q et Vt.1.2 hq ⁻¹ᵁ (projectiveBundleToBase X F ⁻¹ᵁ Vt.1.1) :=
  (congrArg (fun k : Vt.1.1.toScheme ⟶ X ↦ k ⁻¹ᵁ Vt.1.1)
    (localSection_comp_projectiveBundleToBase Vt.1.1 q et Vt.1.2 hq)).ge

/-- The isomorphism of twisting sheaves for the glued section over a member of the cover is the one
for the restriction of a section of `π` and its factorisation through the chart. -/
theorem globalSectionPullbackTwistIsoOnCover_hom
    (hq : Function.Surjective (q.val.app (op Vt.1.1))) {m₀ : Γ(F, Vt.1.1)}
    (hg : localChartMap Vt.1.1 q et hq ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen
        ((schemeSheafGradedAlgebra F
          (isQuasicoherentPieces_of_isQuasicoherent F)).grading Vt.1.1)
        (localDegreeOne Vt.1.1 m₀).1 = ⊤) :
    (globalSectionPullbackTwistIsoOnCover q Vt et hq hg).hom =
      (restrictChartFactorisationPullbackTwistIso Vt.1.1 Vt.1.2 (globalSection q)
        (localSection Vt.1.1 q et Vt.1.2 hq) (ι_comp_globalSection_eq_localSection q Vt et hq)
        (localChartMap Vt.1.1 q et hq)
        (localSection_comp_bundlePresentationIso_inv Vt.1.1 q et Vt.1.2 hq) hg).hom :=
  rfl

/-- The isomorphism of twisting sheaves for the glued section over a member `V` of the cover carries
the section that the tautological map gives for `x ∈ Γ(V, ℱ)` to the restriction of the section of
degree one that the morphism to the chart gives for `x`. -/
theorem globalSectionPullbackTwistIsoOnCover_hom_pullbackSection
    (hq : Function.Surjective (q.val.app (op Vt.1.1))) {m₀ : Γ(F, Vt.1.1)}
    (hg : localChartMap Vt.1.1 q et hq ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen
        ((schemeSheafGradedAlgebra F
          (isQuasicoherentPieces_of_isQuasicoherent F)).grading Vt.1.1)
        (localDegreeOne Vt.1.1 m₀).1 = ⊤) (x : Γ(F, Vt.1.1)) :
    (globalSectionPullbackTwistIsoOnCover q Vt et hq hg).hom.val.app
        (op (Vt.1.1.ι ⁻¹ᵁ Vt.1.1))
        (Scheme.Modules.pullbackSection Vt.1.1.ι
          ((Scheme.Modules.pullback (globalSection q)).obj (tautologicalDatumTwist F))
          Vt.1.1 (Vt.1.1.ι ⁻¹ᵁ Vt.1.1) le_rfl
          (Scheme.Modules.pullbackSection (globalSection q) (tautologicalDatumTwist F)
            (projectiveBundleToBase X F ⁻¹ᵁ Vt.1.1) Vt.1.1
            (preimage_preimage_of_comp_eq_id (projectiveBundleToBase X F) (globalSection q)
              (globalSection_comp_projectiveBundleToBase q) Vt.1.1).ge
            (Scheme.Modules.pullbackSection (bundlePresentationIso F).inv
              (DCAG.ProjectiveBundleSplitting.tautologicalTwist F
                (isQuasicoherentPieces_of_isQuasicoherent F))
              ((symGradedBundle F).toBase ⁻¹ᵁ Vt.1.1)
              (projectiveBundleToBase X F ⁻¹ᵁ Vt.1.1)
              (preimage_bundlePresentationIso_inv_preimage_toBase Vt.1.1).ge
              ((DCAG.ProjectiveBundleSplitting.tautologicalMap F
                  (isQuasicoherentPieces_of_isQuasicoherent F)).val.app
                (op ((symGradedBundle F).toBase ⁻¹ᵁ Vt.1.1))
                (unitSection (symGradedBundle F).toBase F Vt.1.1 x)))))
      = resT (Vt.1.1.ι ⁻¹ᵁ Vt.1.1) (pullbackDegreeSection _
          (chartFactor _ (localDegreeOne Vt.1.1 m₀).2 (localChartMap Vt.1.1 q et hq) hg)
          (localDegreeOne Vt.1.1 x)) :=
  (DCAG.AlgebraicGeometry.PullbackUnit.val_app_congr
      (globalSectionPullbackTwistIsoOnCover_hom q Vt et hq hg)
      (op (Vt.1.1.ι ⁻¹ᵁ Vt.1.1)) _).trans
    (restrictChartFactorisationPullbackTwistIso_hom_pullbackSection Vt.1.1 Vt.1.2 (globalSection q)
      (localSection Vt.1.1 q et Vt.1.2 hq) (ι_comp_globalSection_eq_localSection q Vt et hq)
      (localChartMap Vt.1.1 q et hq)
      (localSection_comp_bundlePresentationIso_inv Vt.1.1 q et Vt.1.2 hq) hg
      (Vt.1.1.ι ⁻¹ᵁ Vt.1.1) le_rfl
      (preimage_preimage_of_comp_eq_id (projectiveBundleToBase X F) (globalSection q)
        (globalSection_comp_projectiveBundleToBase q) Vt.1.1).ge
      (preimage_self_le_localSection_preimage q Vt et hq) x)

omit [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
  [Epi q] in
/-- Let `q m₀` be the frame of `ℒ` over a member `V` of the cover. The trivialization of the
pulled-back twisting sheaf by the section `m₀` of degree one carries the section `x ∈ Γ(V, ℱ)` of
degree one to the function that `q x` gives. -/
theorem pinnedFrameIso_inv_resT_pullbackDegreeSection
    (hq : Function.Surjective (q.val.app (op Vt.1.1))) {m₀ : Γ(F, Vt.1.1)}
    (hm₀ : ofPushforwardUnit Vt.1.1.ι
      ((trivializedQuotientHom Vt.1.1 q et).val.app (op Vt.1.1) m₀) = 1)
    (hg : localChartMap Vt.1.1 q et hq ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen
        ((schemeSheafGradedAlgebra F
          (isQuasicoherentPieces_of_isQuasicoherent F)).grading Vt.1.1)
        (localDegreeOne Vt.1.1 m₀).1 = ⊤) (x : Γ(F, Vt.1.1)) :
    (pinnedFrameIso
          ((schemeSheafGradedAlgebra F
            (isQuasicoherentPieces_of_isQuasicoherent F)).grading Vt.1.1)
          (localDegreeOne Vt.1.1 m₀) (localChartMap Vt.1.1 q et hq) hg).inv.val.app
        (op (Vt.1.1.ι ⁻¹ᵁ Vt.1.1))
        (resT (Vt.1.1.ι ⁻¹ᵁ Vt.1.1) (pullbackDegreeSection _
          (chartFactor _ (localDegreeOne Vt.1.1 m₀).2 (localChartMap Vt.1.1 q et hq) hg)
          (localDegreeOne Vt.1.1 x)))
      = ofPushforwardUnit Vt.1.1.ι
          ((trivializedQuotientHom Vt.1.1 q et).val.app (op Vt.1.1) x) :=
  (congrArg
      (fun z ↦ (pinnedFrameIso
            ((schemeSheafGradedAlgebra F
              (isQuasicoherentPieces_of_isQuasicoherent F)).grading Vt.1.1)
            (localDegreeOne Vt.1.1 m₀) (localChartMap Vt.1.1 q et hq) hg).inv.val.app
          (op (Vt.1.1.ι ⁻¹ᵁ Vt.1.1)) z)
      (resT_pullbackDegreeSection_localChartMap Vt.1.1 q et hq hm₀ hg x
        (Vt.1.1.ι ⁻¹ᵁ Vt.1.1))).trans
    ((pinnedFrameIso_inv_smul_resT _ (localDegreeOne Vt.1.1 m₀)
          (localChartMap Vt.1.1 q et hq) hg (Vt.1.1.ι ⁻¹ᵁ Vt.1.1) _).trans
      (resTop_preimageSelfTopRingHom Vt.1.1 _))

/-- Over a member `V` of the cover, the inverse image of the tautological map under the glued
section, followed by the trivialization by the section `m₀` of degree one, carries the inverse image
of `x ∈ Γ(V, ℱ)` to the function that `q x` gives. -/
theorem pullbackQuotientMap_comp_pinnedFrameIso_inv_unitSection
    (hq : Function.Surjective (q.val.app (op Vt.1.1))) {m₀ : Γ(F, Vt.1.1)}
    (hm₀ : ofPushforwardUnit Vt.1.1.ι
      ((trivializedQuotientHom Vt.1.1 q et).val.app (op Vt.1.1) m₀) = 1)
    (hg : localChartMap Vt.1.1 q et hq ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen
        ((schemeSheafGradedAlgebra F
          (isQuasicoherentPieces_of_isQuasicoherent F)).grading Vt.1.1)
        (localDegreeOne Vt.1.1 m₀).1 = ⊤) (x : Γ(F, Vt.1.1)) :
    ((Scheme.Modules.pullback Vt.1.1.ι).map
            ((tautologicalDatum F).pullbackQuotientMap (globalSection q)
              (globalSection_comp_projectiveBundleToBase q)) ≫
          (globalSectionPullbackTwistIsoOnCover q Vt et hq hg).hom ≫
            (pinnedFrameIso _ (localDegreeOne Vt.1.1 m₀)
              (localChartMap Vt.1.1 q et hq) hg).inv).val.app
        (op (Vt.1.1.ι ⁻¹ᵁ Vt.1.1)) (unitSection Vt.1.1.ι F Vt.1.1 x)
      = ofPushforwardUnit Vt.1.1.ι
          ((trivializedQuotientHom Vt.1.1 q et).val.app (op Vt.1.1) x) := by
  refine Eq.trans
    (comp_val_app_apply_eq _ _ _ (pullback_map_pullbackQuotientMap_unitSection Vt.1.1
      (globalSection q) (globalSection_comp_projectiveBundleToBase q) x)) ?_
  refine Eq.trans (comp_val_app_apply_eq _ _ _
    (globalSectionPullbackTwistIsoOnCover_hom_pullbackSection q Vt et hq hg x)) ?_
  exact pinnedFrameIso_inv_resT_pullbackDegreeSection q Vt et hq hm₀ hg x

/-- Over a member of the cover, the inverse image of the tautological map under the glued section,
followed by the trivialization by the section `m₀` of degree one, is `q` followed by the
trivialization of `ℒ`. -/
theorem pullbackQuotientMap_comp_pinnedFrameIso_inv
    (hq : Function.Surjective (q.val.app (op Vt.1.1))) {m₀ : Γ(F, Vt.1.1)}
    (hm₀ : ofPushforwardUnit Vt.1.1.ι
      ((trivializedQuotientHom Vt.1.1 q et).val.app (op Vt.1.1) m₀) = 1)
    (hg : localChartMap Vt.1.1 q et hq ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen
        ((schemeSheafGradedAlgebra F
          (isQuasicoherentPieces_of_isQuasicoherent F)).grading Vt.1.1)
        (localDegreeOne Vt.1.1 m₀).1 = ⊤) :
    (Scheme.Modules.pullback Vt.1.1.ι).map
          ((tautologicalDatum F).pullbackQuotientMap (globalSection q)
            (globalSection_comp_projectiveBundleToBase q)) ≫
        (globalSectionPullbackTwistIsoOnCover q Vt et hq hg).hom ≫
          (pinnedFrameIso _ (localDegreeOne Vt.1.1 m₀)
            (localChartMap Vt.1.1 q et hq) hg).inv
      = (Scheme.Modules.pullback Vt.1.1.ι).map q ≫
          (pullbackIsoUnitOfOverIsoUnit Vt.1.1 L et).hom :=
  DCAG.Chow.GenuineChern.pullback_hom_ext_of_isAffineOpen Vt.1.1.ι Vt.1.2
    Vt.1.1.ι_preimage_self F fun x ↦
      (pullbackQuotientMap_comp_pinnedFrameIso_inv_unitSection q Vt et hq hm₀ hg x).trans
        (pullback_map_comp_pullbackIsoUnitOfOverIsoUnit_hom_unitSection Vt.1.1 q et x).symm

/-- Over a member of the cover, the inverse image of `𝒪(1)` under the glued section is isomorphic to
`ℒ`, and the isomorphism carries the inverse image of the tautological map to `q`. -/
theorem exists_classifyingIso_onCover :
    ∃ α : (Scheme.Modules.pullback Vt.1.1.ι).obj
          ((Scheme.Modules.pullback (globalSection q)).obj (tautologicalDatum F).twist) ≅
        (Scheme.Modules.pullback Vt.1.1.ι).obj L,
      (Scheme.Modules.pullback Vt.1.1.ι).map
            ((tautologicalDatum F).pullbackQuotientMap (globalSection q)
              (globalSection_comp_projectiveBundleToBase q)) ≫ α.hom =
        (Scheme.Modules.pullback Vt.1.1.ι).map q := by
  have hq := surjective_app_of_isAffineOpen_of_epi q Vt.1.2
  obtain ⟨m₀, hm₀⟩ := exists_app_trivializedQuotientHom_eq_one Vt.1.1 q Vt.2.some hq
  have hg := preimage_basicOpen_localDegreeOne_eq_top Vt.1.1 q Vt.2.some hq hm₀
  refine ⟨(globalSectionPullbackTwistIsoOnCover q Vt Vt.2.some hq hg ≪≫
      (pinnedFrameIso _ (localDegreeOne Vt.1.1 m₀) (localChartMap Vt.1.1 q Vt.2.some hq)
        hg).symm) ≪≫
    (pullbackIsoUnitOfOverIsoUnit Vt.1.1 L Vt.2.some).symm, ?_⟩
  exact (Category.assoc _ _ _).symm.trans
    ((CategoryTheory.Iso.comp_inv_eq (pullbackIsoUnitOfOverIsoUnit Vt.1.1 L Vt.2.some)).mpr
      (pullbackQuotientMap_comp_pinnedFrameIso_inv q Vt Vt.2.some hq hm₀ hg))

/-- Every epimorphism `q : ℱ ⟶ ℒ` onto an invertible module is given by a section of `π : ℙ(ℱ) ⟶ X`,
the glued section. -/
theorem exists_classifies_globalSection :
    ∃ σ : X ⟶ projectiveBundle X F, ∃ hσ : σ ≫ projectiveBundleToBase X F = 𝟙 X,
      (tautologicalDatum F).Classifies σ hσ
        ⟨L, ‹DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L›,
          q, ‹Epi q›⟩ :=
  (tautologicalDatum F).exists_classifies_of_pullback_cover q
    (fun Vt : TrivAffineOpens L ↦ Vt.1.1)
    (fun x ↦ by
      obtain ⟨Vt, hxV, -⟩ := exists_trivAffineOpen_mem_le (L := L) (U := ⊤) (x := x) trivial
      exact ⟨Vt, hxV⟩)
    (fun Vt ↦ exists_classifyingIso_onCover q Vt)

end CoverChain

/-! ### `exists_classifies` for the tautological datum of the projective bundle -/

section Universal

open Opposite

/-- Every invertible quotient of `ℱ` is given by a section of `π : ℙ(ℱ) ⟶ X`: it is the inverse
image of the tautological map ([Stacks, Tag 0B3V], existence). -/
@[ega "II 4.2.5" "special case"]
theorem exists_classifies_tautologicalDatum
    (Q : DCAG.Divisors.InvertibleQuotient X F) :
    ∃ σ : X ⟶ projectiveBundle X F, ∃ hσ : σ ≫ projectiveBundleToBase X F = 𝟙 X,
      (tautologicalDatum F).Classifies σ hσ Q := by
  have : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property Q.L :=
    Q.invertible
  have : Epi Q.q := Q.epi
  exact exists_classifies_globalSection Q.q

end Universal


/-! ### The nonvanishing open of a global section trivialised to a unit -/

section Nonvanishing

open Opposite
open DCAG.NonvanishingOpen (nonvanishingOpen)

/-- The locus where a global function `r` does not vanish, as a section of the structure sheaf, is
the basic open of `r`. -/
@[ega "0 5.5.2" "special case"]
theorem nonvanishingLocus_unit_eq_basicOpen {Y : Scheme.{u}}
    (r : Γ(SheafOfModules.unit Y.ringCatSheaf, (⊤ : Y.Opens))) :
    DCAG.Ample.nonvanishingLocus (SheafOfModules.unit Y.ringCatSheaf) r
      = (Y.basicOpen (U := ⊤) r : Set Y) :=
  (DCAG.AmpleBridge.nonvanishingLocus_sectionsOfTop _ r).symm.trans
    ((DCAG.SheafOfModules.nonvanishingLocus_unit_eq_basicOpen Y.toRingedSpace
      (DCAG.SheafOfModules.sectionsOfTop _ r)).trans
      (congrArg (fun z ↦ (Y.basicOpen (U := ⊤) z : Set Y))
        (DCAG.SheafOfModules.sectionsOfTop_eval_top _ r)))

/-- If a trivialization of `ℳ` carries the global section `s` to a unit, then `s` vanishes nowhere.
-/
@[ega "0 5.5.2" "special case"]
theorem nonvanishingOpen_eq_top_of_isoUnit {Y : Scheme.{u}} (M : Y.Modules)
    [DCAG.Ample.IsInvertibleModule Y M]
    (ε : M ≅ SheafOfModules.unit Y.ringCatSheaf) {s s' : Γ(M, (⊤ : Y.Opens))} (hss : s = s')
    {r : Γ(Y, (⊤ : Y.Opens))}
    (hr : ε.hom.val.app (op (⊤ : Y.Opens)) s' = r) (hs : IsUnit r) :
    nonvanishingOpen Y M s = ⊤ :=
  (congrArg (nonvanishingOpen Y M) hss).trans (TopologicalSpace.Opens.ext
    (((DCAG.Ample.nonvanishingLocus_congr ε s').symm.trans
        (nonvanishingLocus_unit_eq_basicOpen (ε.hom.app ⊤ s'))).trans
      (congrArg (fun U : Y.Opens ↦ (U : Set Y))
        ((congrArg (fun z : Γ(Y, (⊤ : Y.Opens)) ↦ Y.basicOpen z)
            (show ε.hom.app ⊤ s' = r from hr)).trans
          (Y.basicOpen_of_isUnit hs)))))

/-- The morphism of the comparison of the inverse images under two equal morphisms followed by an
isomorphism `ε` is the composite of the two morphisms. -/
theorem pullbackCongrApp_trans_hom {Y Z : Scheme.{u}} {f g : Y ⟶ Z} (h : f = g)
    (M : Z.Modules) {N : Y.Modules} (ε : (Scheme.Modules.pullback g).obj M ≅ N) :
    ((Scheme.Modules.pullbackCongr h).app M ≪≫ ε).hom
      = ((Scheme.Modules.pullbackCongr h).hom.app M) ≫ ε.hom :=
  rfl

/-- Let `f = g` be equal morphisms `Y ⟶ Z` and `a` a global section of `ℳ` on `Z`. If a
trivialization of `g^* ℳ` carries `g^* a` to a unit, then `f^* a` vanishes nowhere. -/
theorem nonvanishingOpen_pullbackSection_eq_top {Y Z : Scheme.{u}} {f g : Y ⟶ Z}
    (hfg : f = g) (M : Z.Modules)
    [DCAG.Ample.IsInvertibleModule Y ((Scheme.Modules.pullback f).obj M)]
    (ε : (Scheme.Modules.pullback g).obj M ≅ SheafOfModules.unit Y.ringCatSheaf)
    (hf : (⊤ : Y.Opens) ≤ f ⁻¹ᵁ (⊤ : Z.Opens)) (hg : (⊤ : Y.Opens) ≤ g ⁻¹ᵁ (⊤ : Z.Opens))
    {a a' : Γ(M, (⊤ : Z.Opens))} (haa : a = a')
    {s : Γ((Scheme.Modules.pullback f).obj M, (⊤ : Y.Opens))}
    (hs : s = Scheme.Modules.pullbackSection f M ⊤ ⊤ hf a)
    {r : Γ(Y, (⊤ : Y.Opens))}
    (hr : ε.hom.val.app (op (⊤ : Y.Opens))
      (Scheme.Modules.pullbackSection g M ⊤ ⊤ hg a') = r) (hu : IsUnit r) :
    nonvanishingOpen Y ((Scheme.Modules.pullback f).obj M) s = ⊤ := by
  subst haa
  exact nonvanishingOpen_eq_top_of_isoUnit _ ((Scheme.Modules.pullbackCongr hfg).app M ≪≫ ε) hs
    ((DCAG.AlgebraicGeometry.PullbackUnit.val_app_congr
          (pullbackCongrApp_trans_hom hfg M ε) (op ⊤) _).trans
      ((comp_val_app_apply_eq ((Scheme.Modules.pullbackCongr hfg).hom.app M) ε.hom ⊤
          (Scheme.Modules.pullbackSection_congr hfg M ⊤ ⊤ hf hg a)).trans hr))
    hu

end Nonvanishing

end DCAG.RelativeProj

end
