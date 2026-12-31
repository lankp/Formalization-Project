/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteTypeQuasicoherentSubobjectsAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.QuasicoherentStructureSheaf
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjects
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteTypeOnSiteAffineCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsUnconditional
public import Mathlib.RingTheory.Flat.LocallyFree
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.ModulesOnSites.OverFunctorExact
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOneLocal
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree

/-!
# Quasi-coherent modules on an affine algebraic space and their submodules of finite type

## Main results

* `nonempty_isColimit_finiteTypeQuasicoherentSubobjectCocone_of_isAffineSpace`: a quasi-coherent
  module on an affine algebraic space is the colimit of its quasi-coherent submodules of finite
  type.

## References

* [Stacks Project, Tag 0829](https://stacks.math.columbia.edu/tag/0829)
* [Stacks Project, Tag 01PG](https://stacks.math.columbia.edu/tag/01PG)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Terminal

variable {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {T₀ : BigFppfOver B S hS} (e : V ≅ yoneda.obj T₀)

/-- An isomorphism from a scheme is an étale chart. -/
private theorem isEtaleChart_mk_inv : IsEtaleChart B S hS V (CostructuredArrow.mk e.inv) := by
  refine ⟨Functor.relativelyRepresentable.of_isIso yoneda e.inv, ?_⟩
  intro a b g fst snd h
  have h' : IsPullback (g ≫ CategoryTheory.inv e.inv) (𝟙 (yoneda.obj a)) e.inv g :=
    IsPullback.of_vert_isIso ⟨by simp⟩
  have : IsIso (yoneda.map snd) := by
    have h2 : IsIso ((h.isoIsPullback _ _ h').hom ≫ 𝟙 (yoneda.obj a)) := inferInstance
    rwa [h.isoIsPullback_hom_snd _ _ h'] at h2
  have : IsIso snd := isIso_of_reflects_iso snd yoneda
  have : IsIso ((BigFppfOver.toScheme B S hS).map snd) := inferInstance
  change Etale ((BigFppfOver.toScheme B S hS).map snd)
  infer_instance

/-- The chart of `V` given by an isomorphism with a scheme. -/
private def isoChart : SmallEtale B S hS V :=
  ⟨CostructuredArrow.mk e.inv, isEtaleChart_mk_inv B S hS e⟩

/-- The morphism from a chart to the chart given by an isomorphism. -/
private def toIsoChart (W : SmallEtale B S hS V) : W ⟶ isoChart B S hS e :=
  ObjectProperty.homMk (CostructuredArrow.homMk (yoneda.preimage (W.obj.hom ≫ e.hom)) (by
    change yoneda.map (yoneda.preimage (W.obj.hom ≫ e.hom)) ≫ e.inv = W.obj.hom
    rw [Functor.map_preimage, Category.assoc, e.hom_inv_id, Category.comp_id]))

/-- There is one morphism from a chart to the chart given by an isomorphism. -/
private theorem toIsoChart_unique {W : SmallEtale B S hS V} (a b : W ⟶ isoChart B S hS e) :
    a = b := by
  have ha := a.hom.w
  have hb := b.hom.w
  have h : yoneda.map a.hom.left = yoneda.map b.hom.left := by
    have h' : yoneda.map a.hom.left ≫ e.inv = yoneda.map b.hom.left ≫ e.inv := by
      change yoneda.map a.hom.left ≫ e.inv = W.obj.hom ≫ 𝟙 _ at ha
      change yoneda.map b.hom.left ≫ e.inv = W.obj.hom ≫ 𝟙 _ at hb
      rw [ha, hb]
    exact (cancel_mono e.inv).mp h'
  have h₂ : a.hom.left = b.hom.left := yoneda.map_injective h
  exact ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ h₂)

/-- The chart given by an isomorphism with an affine scheme is affine. -/
private theorem isAffine_isoChart (hT : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    IsAffine ((SmallEtale.toOver B S hS V ⋙ BigFppfOver.toScheme B S hS).obj
      (isoChart B S hS e)) := hT

end Terminal

section Generation

variable {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hV : IsAlgebraicSpace B S hS V)
  {T₀ : BigFppfOver B S hS} (e : V ≅ yoneda.obj T₀)
  (H : Modules.{u, u} B S hS V hV)

/-- The global section of `H` given by a section over the chart. -/
private def isoChartSection (n : H.val.obj (op (isoChart B S hS e))) : H.sections where
  val W := H.val.map (toIsoChart B S hS e W.unop).op n
  property {W W'} f := by
    let W₀ : SmallEtale B S hS V := W.unop
    let W₁ : SmallEtale B S hS V := W'.unop
    let f₀ : W₁ ⟶ W₀ := f.unop
    have h₁ := PresheafOfModules.map_comp_apply H.val (toIsoChart B S hS e W₀).op f₀.op n
    have h₂ : f₀ ≫ toIsoChart B S hS e W₀ = toIsoChart B S hS e W₁ := toIsoChart_unique B S hS e _ _
    have h₃ : H.val.map (f₀ ≫ toIsoChart B S hS e W₀).op n =
        H.val.map (toIsoChart B S hS e W₁).op n := by rw [h₂]
    exact h₁.symm.trans h₃

/-- The morphism `𝒪_V ⟶ H` given by a section over the chart. -/
private def isoChartSectionHom (n : H.val.obj (op (isoChart B S hS e))) :
    SheafOfModules.unit _ ⟶ H :=
  H.unitHomEquiv.symm (isoChartSection B S hS hV e H n)

/-- The morphism given by `n` sends `1` to the restriction of `n`. -/
private theorem isoChartSectionHom_app_one (n : H.val.obj (op (isoChart B S hS e)))
    (W : SmallEtale B S hS V) :
    (isoChartSectionHom B S hS hV e H n).val.app (op W)
      (1 : (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS V hV).O).obj.obj
        (op W)) =
      H.val.map (toIsoChart B S hS e W).op n := by
  have h := H.unitHomEquiv_apply_coe (isoChartSectionHom B S hS hV e H n) (op W)
  have h' : H.unitHomEquiv (isoChartSectionHom B S hS hV e H n) =
      isoChartSection B S hS hV e H n := Equiv.apply_symm_apply _ _
  rw [h'] at h
  exact h.symm

/-- The restriction of a section `n` over the chart is in the supremum of the submodules of finite
type. -/
private theorem map_toIsoChart_mem_range
    [IsGrothendieckAbelian.{u} (Modules.{u, u} B S hS V hV)] [hH : H.IsQuasicoherentOnSite]
    (W : SmallEtale B S hS V)
    (n : H.val.obj (op (isoChart B S hS e))) :
    H.val.map (toIsoChart B S hS e W).op n ∈ LinearMap.range
      ((⨆ G : FiniteTypeQuasicoherentSubobject B S hS V hV H, G.obj).arrow.val.app (op W)).hom := by
  let φ := isoChartSectionHom B S hS hV e H n
  have hle : imageSubobject φ ≤ ⨆ G : FiniteTypeQuasicoherentSubobject B S hS V hV H, G.obj :=
    le_iSup (fun G : FiniteTypeQuasicoherentSubobject B S hS V hV H ↦ G.obj) ⟨imageSubobject φ,
      finiteTypeQuasicoherentSubobjectProperty_imageSubobject B S hS V hV φ
        (SheafOfModules.isQuasicoherentOnSite_unit _) hH inferInstance⟩
  have hφ : (factorThruImageSubobject φ ≫ Subobject.ofLE _ _ hle) ≫ Subobject.arrow _ = φ := by
    rw [Category.assoc, Subobject.ofLE_arrow, imageSubobject_arrow_comp]
  refine ⟨(factorThruImageSubobject φ ≫ Subobject.ofLE _ _ hle).val.app (op W)
    (1 : (DCAG.SheafOfModules.Tensor.ringSheaf
    (smallEtaleRingedSite B S hS V hV).O).obj.obj (op W)), ?_⟩
  exact (congrArg (fun ψ : SheafOfModules.unit _ ⟶ H ↦ ψ.val.app (op W)
    (1 : (DCAG.SheafOfModules.Tensor.ringSheaf
    (smallEtaleRingedSite B S hS V hV).O).obj.obj (op W))) hφ).trans
    (isoChartSectionHom_app_one B S hS hV e H n W)

include e in
/-- A quasi-coherent module on an affine algebraic space is the supremum of its quasi-coherent
submodules of finite type. -/
private theorem iSup_finiteTypeQuasicoherentSubobject_eq_top
    [IsGrothendieckAbelian.{u} (Modules.{u, u} B S hS V hV)]
    (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) [hH : H.IsQuasicoherentOnSite] :
    ⨆ G : FiniteTypeQuasicoherentSubobject B S hS V hV H, G.obj = ⊤ := by
  let T : Subobject H := ⨆ G : FiniteTypeQuasicoherentSubobject B S hS V hV H, G.obj
  have : Epi T.arrow := by
    refine DCAG.SheafOfModules.EpiMono.epi_of_isLocallySurjective T.arrow ⟨fun {W} s ↦ ?_⟩
    refine (SmallEtale.topology B S hS V).superset_covering ?_
      (SmallEtale.ofArrows_openChart_affineOpens_mem B S hS V W)
    intro W' g hg
    obtain ⟨O, a, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hg
    refine (Presheaf.imageSieve _ s).downward_closed ?_ a
    let f := toIsoChart B S hS e (openChart B S hS V W O.down.1)
    obtain ⟨x, hx⟩ := (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS V hV H hH _ _
      (isAffine_isoChart B S hS e hT₀) (isAffine_chartScheme_openChart B S hS V W O.down) f).2
        (H.val.map (openChartInclusion B S hS V W O.down.1).op s)
    have key : ∀ y, sectionsBaseChange H f y ∈
        LinearMap.range (T.arrow.val.app (op (openChart B S hS V W O.down.1))).hom := by
      intro y
      induction y using TensorProduct.inductionOn with
      | tmul b n =>
        rw [sectionsBaseChange_tmul]
        exact Submodule.smul_mem _ b (map_toIsoChart_mem_range B S hS hV e H _ n)
      | add a c ha hc => rw [map_add]; exact Submodule.add_mem _ ha hc
    obtain ⟨t, ht⟩ := key x
    exact ⟨t, ht.trans hx⟩
  have : IsIso T.arrow := isIso_of_mono_of_epi T.arrow
  simpa only [Subobject.mk_arrow] using Subobject.mk_eq_top_of_isIso T.arrow

end Generation

/-- A quasi-coherent module on an affine algebraic space is the colimit of its quasi-coherent
submodules of finite type. -/
theorem nonempty_isColimit_finiteTypeQuasicoherentSubobjectCocone_of_isAffineSpace
    {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hV : IsAlgebraicSpace B S hS V)
    (hVa : IsAffineSpace B S hS V) (H : Modules.{u, u} B S hS V hV)
    [hH : H.IsQuasicoherentOnSite] :
    Nonempty (IsColimit (finiteTypeQuasicoherentSubobjectCocone B S hS V hV H)) := by
  have : EssentiallySmall.{u} (smallEtaleRingedSite B S hS V hV).C :=
    inferInstanceAs (EssentiallySmall.{u} (SmallEtale B S hS V))
  have : IsGrothendieckAbelian.{u} (Modules.{u, u} B S hS V hV) :=
    SheafOfModules.isGrothendieckAbelian_of_essentiallySmall _
  have := isFiltered_finiteTypeQuasicoherentSubobject B S hS V hV H
  obtain ⟨T₀, hT₀, ⟨e⟩⟩ := hVa
  exact ⟨isColimitSubobjectCoconeOfISupEqTop
    (finiteTypeQuasicoherentSubobjectProperty B S hS V hV H)
    (iSup_finiteTypeQuasicoherentSubobject_eq_top B S hS hV e H hT₀)⟩

end AlgebraicGeometry.Space
