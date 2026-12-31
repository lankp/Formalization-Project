/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleFinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorCoherence
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullback.InverseImage
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionFinite
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleCoveringFpqc
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleEssentialImage
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleRingedObjectRestriction
public import SchemeTheory.Descent.Modules.FpqcFinitePresentation

/-!
# Finite presentation of the associated module on the small étale site

A quasi-coherent module on a scheme `S` is of finite presentation if and only if its associated
module on the small étale site of `S` is of finite presentation.

## Main definitions

* `AlgebraicGeometry.SmallEtale.finitePresentationDataAssociatedModule`: finite presentations of a
  module on the members of a Zariski covering give finite presentations of its associated module.
* `AlgebraicGeometry.SmallEtale.coveringFpqcCover`: a covering family of the final object of the
  small étale site, as an fpqc covering of `S`.

## Main results

* `AlgebraicGeometry.SmallEtale.isFinitePresentation_of_presentation_associatedModule`: a
  quasi-coherent module whose associated module has a finite global presentation is of finite
  presentation.
* `AlgebraicGeometry.SmallEtale.isFinitePresentation_associatedModule_iff`: a quasi-coherent module
  is of finite presentation if and only if its associated module is.

## References

* [Stacks Project, Tag 05VG](https://stacks.math.columbia.edu/tag/05VG)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DO](https://stacks.math.columbia.edu/tag/03DO)
* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 03DV](https://stacks.math.columbia.edu/tag/03DV)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w u

namespace AlgebraicGeometry

namespace SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The presentation of the associated module `𝓕^a` over an open `V` of `S` given by a finite
presentation of `𝓕` over `V`. -/
noncomputable def finitePresentationAssociatedModuleOver (V : S.Opens) {𝓕 : S.Modules}
    (P : (SheafOfModules.over.{u} (R := S.ringCatSheaf) 𝓕 V).Presentation) [P.IsFinite] :
    (((associatedModule B S hS).obj 𝓕).over
      ((opensToSmallEtale B S hS).obj V)).Presentation :=
  (DCAG.SheafOfModules.LocalCokernel.mapFinitePresentation P
      (SheafOfModules.pullback.{u} (sliceStructureMap B S hS V))
      (asIso (SheafOfModules.pullbackObjUnitToUnit.{u}
        (sliceStructureMap B S hS V))).symm).ofIsIso
    (associatedModuleOverObjIso B S hS V 𝓕).hom

/-- The presentation `finitePresentationAssociatedModuleOver` is finite. -/
instance isFinite_finitePresentationAssociatedModuleOver (V : S.Opens) {𝓕 : S.Modules}
    (P : (SheafOfModules.over.{u} (R := S.ringCatSheaf) 𝓕 V).Presentation) [P.IsFinite] :
    (finitePresentationAssociatedModuleOver B S hS V P).IsFinite :=
  let := DCAG.SheafOfModules.LocalCokernel.mapFinitePresentation_isFinite P
    (SheafOfModules.pullback.{u} (sliceStructureMap B S hS V))
    (asIso (SheafOfModules.pullbackObjUnitToUnit.{u} (sliceStructureMap B S hS V))).symm
  inferInstanceAs ((DCAG.SheafOfModules.LocalCokernel.mapFinitePresentation P
      (SheafOfModules.pullback.{u} (sliceStructureMap B S hS V))
      (asIso (SheafOfModules.pullbackObjUnitToUnit.{u}
        (sliceStructureMap B S hS V))).symm).ofIsIso
    (associatedModuleOverObjIso B S hS V 𝓕).hom).IsFinite

/-- A Zariski covering of `S` with a finite presentation of `𝓕` on each member gives a covering
of the small étale site with a presentation of `𝓕^a` on each member. -/
noncomputable def finitePresentationDataAssociatedModule {𝓕 : S.Modules}
    (q : SheafOfModules.QuasicoherentData.{u} (R := S.ringCatSheaf) 𝓕)
    (hq : q.IsFinitePresentation) :
    SheafOfModules.QuasicoherentData.{u + 1} ((associatedModule B S hS).obj 𝓕) where
  I := ULift.{u + 1} q.I
  X i := (opensToSmallEtale B S hS).obj (q.X i.down)
  coversTop := coversTop_opensToSmallEtale_ulift B S hS q.X q.coversTop
  presentation i :=
    let := hq.isFinite_presentation i.down
    finitePresentationAssociatedModuleOver B S hS (q.X i.down) (q.presentation i.down)

/-- The presentations of `finitePresentationDataAssociatedModule` are finite. -/
instance isFinitePresentation_finitePresentationDataAssociatedModule {𝓕 : S.Modules}
    (q : SheafOfModules.QuasicoherentData.{u} (R := S.ringCatSheaf) 𝓕)
    (hq : q.IsFinitePresentation) :
    (finitePresentationDataAssociatedModule B S hS q hq).IsFinitePresentation where
  isFinite_presentation i :=
    let := hq.isFinite_presentation i.down
    isFinite_finitePresentationAssociatedModuleOver B S hS (q.X i.down) (q.presentation i.down)

/-- The associated module on the small étale site of an `𝒪_S`-module of finite presentation is of
finite presentation. -/
theorem isFinitePresentation_associatedModule_of_isFinitePresentation (𝓕 : S.Modules)
    (h : SheafOfModules.IsFinitePresentation (R := S.ringCatSheaf) 𝓕) :
    ((associatedModule B S hS).obj 𝓕).IsFinitePresentation := by
  obtain ⟨q, hq⟩ := h.exists_quasicoherentData
  exact ⟨finitePresentationDataAssociatedModule B S hS q hq,
    isFinitePresentation_finitePresentationDataAssociatedModule B S hS q hq⟩

/-- A free `𝒪_S`-module is quasi-coherent. -/
theorem isQuasicoherent_free (I : Type u) :
    (SheafOfModules.free (R := S.ringCatSheaf) I).IsQuasicoherent := by
  change (∐ fun _ : I ↦ SheafOfModules.unit S.ringCatSheaf).IsQuasicoherent
  exact DCAG.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_sigma _

/-- An `𝒪_S`-module that is the cokernel of a morphism of free modules of finite rank is of finite
presentation. -/
private theorem isFinitePresentation_of_iso_cokernel_free {I₁ I₂ : Type u} [Finite I₁] [Finite I₂]
    (β : SheafOfModules.free (R := S.ringCatSheaf) I₂ ⟶ SheafOfModules.free I₁) {𝓕 : S.Modules}
    (e : cokernel β ≅ 𝓕) : SheafOfModules.IsFinitePresentation (R := S.ringCatSheaf) 𝓕 := by
  have : (SheafOfModules.free (R := S.ringCatSheaf) I₁).IsQuasicoherent := isQuasicoherent_free S I₁
  have : IsIso e.hom := ⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩
  let P : (cokernel β).Presentation :=
    SheafOfModules.presentationOfIsCokernelFree β (cokernel.π β) (cokernel.condition β)
      (cokernelIsCokernel β)
  have : (P.ofIsIso e.hom).IsFinite :=
    ⟨⟨inferInstanceAs (Finite I₁)⟩, ⟨inferInstanceAs (Finite I₂)⟩⟩
  exact DCAG.SheafOfModules.SliceFinite.isFinitePresentation_of_presentation (P.ofIsIso e.hom)

/-- A quasi-coherent `𝒪_S`-module whose associated module on the small étale site has a finite
global presentation is of finite presentation. -/
theorem isFinitePresentation_of_presentation_associatedModule (𝓕 : S.Modules)
    (h𝓕 : SheafOfModules.IsQuasicoherent (R := S.ringCatSheaf) 𝓕)
    (P : ((associatedModule B S hS).obj 𝓕).Presentation) (hP : P.IsFinite) :
    SheafOfModules.IsFinitePresentation (R := S.ringCatSheaf) 𝓕 := by
  let := hP
  let := h𝓕
  let : HasSheafify (topology B S hS) AddCommGrpCat.{u} :=
    AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  let : (SheafOfModules.free (R := S.ringCatSheaf) P.relations.I).IsQuasicoherent :=
    isQuasicoherent_free S P.relations.I
  let : (SheafOfModules.free (R := S.ringCatSheaf) P.generators.I).IsQuasicoherent :=
    isQuasicoherent_free S P.generators.I
  set α : SheafOfModules.free (R := structureSheaf B S hS) P.relations.I ⟶
      SheafOfModules.free P.generators.I :=
    (SheafOfModules.freeHomEquiv _).symm P.relations.s ≫ kernel.ι P.generators.π with hα
  have hπ : α ≫ P.generators.π = 0 := by simp [hα]
  have hc : IsColimit (CokernelCofork.ofπ P.generators.π hπ) := P.isColimit
  obtain ⟨β, hβ⟩ := exists_associatedModule_map_free B S hS P.generators.I P.relations.I
    ((SheafOfModules.pullbackObjFreeIso (structureMap B S hS) P.relations.I).hom ≫ α ≫
      (SheafOfModules.pullbackObjFreeIso (structureMap B S hS) P.generators.I).inv)
  have hQ : (cokernel β).IsQuasicoherent :=
    DCAG.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_cokernel (X := S) β
  obtain ⟨e⟩ := SheafOfModules.nonempty_iso_pullbackObj_cokernel_free
    (structureMap B S hS) α β hβ hπ hc
  let e' : (⟨cokernel β, hQ⟩ :
        (SheafOfModules.isQuasicoherent S.ringCatSheaf).FullSubcategory) ≅ ⟨𝓕, h𝓕⟩ :=
    (fullyFaithfulAssociatedModuleQcoh' B S hS).preimageIso e
  have := hP.isFiniteType_generators.finite
  have := hP.isFiniteType_relations.finite
  exact isFinitePresentation_of_iso_cokernel_free S β
    ((SheafOfModules.isQuasicoherent S.ringCatSheaf).ι.mapIso e')

/-- A covering family of the final object of the small étale site of `S`, as an fpqc covering of
`S`. -/
def coveringFpqcCover {I : Type w} (X : I → SmallEtale B S hS)
    (hX : (topology B S hS).CoversTop X) : S.Cover.{w} Scheme.fpqcPrecoverage where
  toPreZeroHypercover := coveringHypercover B S hS X
  mem₀ := presieve₀_mem_fpqcPrecoverage_coveringHypercover B S hS X hX

/-- A quasi-coherent `𝒪_S`-module whose associated module on the small étale site is of finite
presentation is of finite presentation. -/
theorem isFinitePresentation_of_isFinitePresentation_associatedModule (𝓕 : S.Modules)
    (h𝓕 : SheafOfModules.IsQuasicoherent (R := S.ringCatSheaf) 𝓕)
    (h : ((associatedModule B S hS).obj 𝓕).IsFinitePresentation) :
    SheafOfModules.IsFinitePresentation (R := S.ringCatSheaf) 𝓕 := by
  let := h𝓕
  obtain ⟨q, hq⟩ := h.exists_quasicoherentData
  refine AlgebraicGeometry.isFinitePresentation_of_pullback_fpqcCover 𝓕
    (coveringFpqcCover B S hS q.X q.coversTop) fun i ↦ ?_
  let := hq.isFinite_presentation i
  let : HasSheafify (topology B S hS) AddCommGrpCat.{u} :=
    AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  let : HasSheafify (topology B (objScheme B S hS (q.X i))
      (contains_objScheme B S hS (q.X i))) AddCommGrpCat.{u} :=
    AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  let : (objRestrictFunctor B S hS (q.X i)).IsEquivalence :=
    inferInstanceAs ((objRestrictEquivalence B S hS (q.X i)).functor.IsEquivalence)
  have hf : (coveringFpqcCover B S hS q.X q.coversTop).f i = objHom B S hS (q.X i) := rfl
  rw [hf]
  have hqc : ((Scheme.Modules.pullback (objHom B S hS (q.X i))).obj 𝓕).IsQuasicoherent :=
    DCAG.Modules.isQuasicoherent_pullback (objHom B S hS (q.X i)) 𝓕 h𝓕
  let e2 := (associatedModuleObjRestrictObjIso B S hS (q.X i) 𝓕).symm
  have := DCAG.SheafOfModules.LocalCokernel.mapFinitePresentation_isFinite (q.presentation i)
    (objRestrictFunctor B S hS (q.X i)) (Iso.refl _)
  exact isFinitePresentation_of_presentation_associatedModule B (objScheme B S hS (q.X i))
    (contains_objScheme B S hS (q.X i))
    ((Scheme.Modules.pullback (objHom B S hS (q.X i))).obj 𝓕) hqc
    ((DCAG.SheafOfModules.LocalCokernel.mapFinitePresentation (q.presentation i)
      (objRestrictFunctor B S hS (q.X i)) (Iso.refl _)).ofIsIso e2.hom) inferInstance

/-- A quasi-coherent `𝒪_S`-module is of finite presentation if and only if its associated module
on the small étale site is of finite presentation. -/
@[stacks 05VG "finite presentation"]
theorem isFinitePresentation_associatedModule_iff (𝓕 : S.Modules)
    (h𝓕 : SheafOfModules.IsQuasicoherent (R := S.ringCatSheaf) 𝓕) :
    SheafOfModules.IsFinitePresentation (R := S.ringCatSheaf) 𝓕 ↔
      ((associatedModule B S hS).obj 𝓕).IsFinitePresentation :=
  ⟨isFinitePresentation_associatedModule_of_isFinitePresentation B S hS 𝓕,
    isFinitePresentation_of_isFinitePresentation_associatedModule B S hS 𝓕 h𝓕⟩

end SmallEtale

end AlgebraicGeometry

end
