/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedSubspaceApproximation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ClosedSubspaceRange
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ClosedSubspaceSquareGlueing
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleCharts
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentExtension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.CoincidenceLocusAlongPairs
public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.Categories.MorphismProperty.BaseChangeCommSquare
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.FiniteType
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.ModulesOnSites.Topologies.FiniteTypeOnSiteKernel
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.GroupoidSchemes.InvariantSubobject
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import SchemeTheory.MorphismsOfSchemes.FiniteTypeIdealSheafDirected.FlatCapture
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom
public import SchemeTheory.Schemes.IdealSheafComapMul
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationDescent.BaseChange

/-!
# Closed subspaces of finite presentation containing a closed subspace

Let `X` be a quasi-compact and quasi-separated algebraic space and `C ⊆ X` a closed subspace.  An
ideal of finite type on an étale chart that is contained in the ideal of `C` is contained in the
ideal of a closed subspace `T ⊇ C` of finite presentation.  This is the extension theorem for the
ideal sheaf of `C`.

## Main definitions

* `AlgebraicGeometry.Space.idealPoints`: the subfunctor of a scheme given by an ideal.

## Main results

* `AlgebraicGeometry.Space.idealPoints_le_iff`, `AlgebraicGeometry.Space.idealPoints_comap`,
  `AlgebraicGeometry.Space.idealPoints_ker_rep_snd`: ideals on a chart and closed subfunctors.
* `AlgebraicGeometry.Space.exists_isFiniteTypeQuasicoherentIdeal_mem`
* `AlgebraicGeometry.Space.exists_isFinitePresentation_le_chartKer`

## References

* [Stacks Project, Tag 0829](https://stacks.math.columbia.edu/tag/0829)
* [Stacks Project, Tag 0860](https://stacks.math.columbia.edu/tag/0860)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Closed subschemes of a chart, read as subfunctors -/

section Dictionary

/-- The functor of points of the closed subscheme cut out by a sheaf of ideals on an object of
the site. -/
abbrev idealPoints {U : BigFppfOver B S hS}
    (J : ((BigFppfOver.toScheme B S hS).obj U).IdealSheafData) : Subfunctor (yoneda.obj U) :=
  subschemePoints B S hS (Subobject.mk J.subschemeι)

variable {B S hS}

/-- The arrow of the subobject of a closed subscheme is a closed immersion. -/
theorem isClosedImmersion_arrow_mk_subschemeι {X : Scheme.{u}} (J : X.IdealSheafData) :
    _root_.AlgebraicGeometry.IsClosedImmersion (Subobject.mk J.subschemeι).arrow := by
  rw [← Subobject.underlyingIso_hom_comp_eq_mk]
  infer_instance

/-- The functor of points reverses the order of ideal sheaves, and reflects it. -/
theorem idealPoints_le_iff {U : BigFppfOver B S hS}
    {I J : ((BigFppfOver.toScheme B S hS).obj U).IdealSheafData} :
    idealPoints B S hS J ≤ idealPoints B S hS I ↔ I ≤ J := by
  refine ⟨fun h ↦ ?_, fun h T x hx ↦ ?_⟩
  swap
  · rw [mem_subschemePoints_iff] at hx ⊢
    exact Subobject.factors_of_le _ (Subobject.mk_le_mk_of_comm
      (Scheme.IdealSheafData.inclusion h) (Scheme.IdealSheafData.inclusion_subschemeι h)) hx
  have hZ : _root_.AlgebraicGeometry.IsImmersion (Subobject.mk J.subschemeι).arrow :=
    have := isClosedImmersion_arrow_mk_subschemeι J
    inferInstance
  have hle : Subobject.mk J.subschemeι ≤ Subobject.mk I.subschemeι := by
    refine Subobject.le_of_factors ?_
    have h₁ : subschemeι B S hS _ hZ ∈ (idealPoints B S hS J).obj
        (op (subschemeObject B S hS _ hZ)) :=
      (mem_subschemePoints_iff B S hS _).2 (Subobject.factors_self _)
    exact (mem_subschemePoints_iff B S hS _).1 (h _ h₁)
  calc I = I.subschemeι.ker := I.ker_subschemeι.symm
    _ ≤ (Subobject.ofMkLEMk _ _ hle ≫ I.subschemeι).ker := Scheme.Hom.le_ker_comp _ _
    _ = J := by rw [Subobject.ofMkLEMk_comp, Scheme.IdealSheafData.ker_subschemeι]

/-- The functor of points of an inverse image is the preimage of the functor of points. -/
theorem idealPoints_comap {U V : BigFppfOver B S hS} (r : V ⟶ U)
    (J : ((BigFppfOver.toScheme B S hS).obj U).IdealSheafData) :
    idealPoints B S hS (J.comap ((BigFppfOver.toScheme B S hS).map r)) =
      (idealPoints B S hS J).preimage (yoneda.map r) := by
  rw [idealPoints, ← Scheme.IdealSheafData.pullback_subobject_mk_subschemeι,
    subschemePoints_pullback]

/-- Membership in the functor of points of an inverse image. -/
theorem mem_idealPoints_comap {U V W : BigFppfOver B S hS} (r : V ⟶ U)
    (J : ((BigFppfOver.toScheme B S hS).obj U).IdealSheafData) (k : W ⟶ V) :
    k ∈ (idealPoints B S hS (J.comap ((BigFppfOver.toScheme B S hS).map r))).obj (op W) ↔
      k ≫ r ∈ (idealPoints B S hS J).obj (op W) :=
  Set.ext_iff.1 (congrArg (fun P : Subfunctor _ ↦ P.obj (op W)) (idealPoints_comap r J)) k

/-- The closed subscheme cut out by the base change of a closed immersion along a chart has the
preimage of the source as its functor of points. -/
theorem idealPoints_ker_rep_snd {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {D : Subfunctor X}
    (hD : IsClosedImmersion B S hS D.ι) {U : BigFppfOver B S hS} (ψ : yoneda.obj U ⟶ X) :
    idealPoints B S hS ((BigFppfOver.toScheme B S hS).map (hD.rep.snd ψ)).ker = D.preimage ψ := by
  have : _root_.AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map (hD.rep.snd ψ)) := hD.property_snd ψ
  rw [idealPoints, Scheme.subobject_mk_ker_subschemeι,
    subschemePoints_eq_range B S hS (hD.rep.snd ψ) (Subobject.underlyingIso _).symm
      (Subobject.underlyingIso_arrow _), range_yoneda_snd_eq_preimage B S hS ψ hD.rep]

/-- The closed subscheme cut out by a sheaf of ideals is a closed subspace. -/
theorem isClosedSubspace_idealPoints {U : BigFppfOver B S hS}
    (J : ((BigFppfOver.toScheme B S hS).obj U).IdealSheafData) :
    IsClosedSubspace B S hS (idealPoints B S hS J) := by
  have hZci := isClosedImmersion_arrow_mk_subschemeι J
  have hZimm : _root_.AlgebraicGeometry.IsImmersion (Subobject.mk J.subschemeι).arrow :=
    inferInstance
  rw [idealPoints, subschemePoints_eq_range B S hS (subschemeι B S hS _ hZimm) (Iso.refl _)
    (Category.id_comp _)]
  exact isClosedSubspace_range_yoneda_map B S hS _ hZci

/-- Let `f : V ⟶ Y` be a surjective étale chart.  A subfunctor of `Y` lies in a subsheaf if its
preimage in `V` lies in that of the subsheaf. -/
theorem le_of_preimage_le_of_surjective_etale {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hY : IsAlgebraicSpace B S hS Y) {A A' : Subfunctor Y}
    (hA' : Presheaf.IsSheaf (BigFppfOver.topology B S hS) A'.toFunctor) {V : BigFppfOver B S hS}
    {f : yoneda.obj V ⟶ Y}
    (hs : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f)
    (he : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f)
    (h : A.preimage f ≤ A'.preimage f) : A ≤ A' := by
  intro T x hx
  obtain ⟨W, q, k, hq, hq', hw⟩ : ∃ (W : BigFppfOver B S hS) (q : W ⟶ T.unop) (k : W ⟶ V),
      Surjective ((BigFppfOver.toScheme B S hS).map q) ∧
      Etale ((BigFppfOver.toScheme B S hS).map q) ∧
      yoneda.map k ≫ f = yoneda.map q ≫ yonedaEquiv.symm x :=
    ⟨_, he.rep.snd _, he.rep.fst' _, hs.property_snd _, he.property_snd _, by
      rw [he.rep.map_fst']; exact he.rep.w _⟩
  have hx' : Y.map q.op x = f.app (op W) k := by
    rw [← yonedaEquiv_yoneda_map_comp B S hS f k, hw, ← yonedaEquiv_naturality,
      Equiv.apply_symm_apply]
  refine mem_obj_of_surjective_etale B S hS hY.isSheaf A' hA' q hq hq' x ?_
  rw [hx']
  exact h (op W) (show f.app (op W) k ∈ A.obj (op W) from hx' ▸ A.map q.op hx)

end Dictionary

variable {B S hS}

variable (B S hS) in
/-- A sheaf of ideals on a chart vanishes on the base change of a closed subspace exactly when
the closed subscheme it cuts out contains that base change. -/
theorem le_chartKer_iff (X : AlgebraicSpaces B S hS) (D : ClosedSubspaces B S hS X.1)
    {U : BigFppfOver B S hS} (φ : yoneda.obj U ⟶ X.1)
    (J : ((BigFppfOver.toScheme B S hS).obj U).IdealSheafData) :
    J ≤ chartKer B S hS X D φ ↔ D.1.preimage φ ≤ idealPoints B S hS J := by
  rw [chartKer_eq, ← idealPoints_le_iff, idealPoints_ker_rep_snd D.2.2]

/-- Let `I` be a quasi-coherent ideal of `𝒪_X`, for `X` quasi-compact and quasi-separated, and `s` a
finite set of sections of `I` over an affine étale chart.  Then `I` contains a quasi-coherent ideal
of finite type that has the elements of `s` as sections. -/
theorem exists_isFiniteTypeQuasicoherentIdeal_mem
    (X : AlgebraicSpaces B S hS) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (I : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (hI : I.toSheafOfModules.IsQuasicoherentOnSite) {E : SmallEtale B S hS X.1}
    (hE : IsAffine (chartScheme E))
    (s : Finset ((SheafOfModules.unit (structureRingSheaf B S hS X)).val.obj (op E)))
    (hs : ∀ x ∈ s, x ∈ I.obj (op E)) :
    ∃ K ≤ I, IsFiniteTypeQuasicoherentIdeal B S hS X K ∧ ∀ x ∈ s, x ∈ K.obj (op E) := by
  classical
  let F : Modules.{u, u} B S hS X.1 X.2 := I.toSheafOfModules
  have hF : IsCartesianOnAffineCharts F :=
    (isQuasicoherentOnSite_iff_isCartesianOnAffineCharts B S hS X.1 X.2 _).1 hI
  obtain ⟨D, hD⟩ := (chartExtensionProperty_id hXqc hXqs hF).exists_forall_mem hF
    (Finset.univ : Finset s) (fun _ ↦ E) (fun _ ↦ E.1.hom) (fun _ ↦ Category.comp_id _)
    (fun _ ↦ hE) (fun x ↦ (⟨x.1, hs x.1 x.2⟩ : F.val.obj (op E)))
  let L : SheafOfModules.{u} (structureRingSheaf B S hS X) := (D.toSubmodule F).toSheafOfModules
  let m : L ⟶ I.toSheafOfModules := (D.toSubmodule F).ι
  have : Mono m := SheafOfModules.Submodule.instMonoι (D.toSubmodule F)
  have hm : Mono (m ≫ I.ι) := mono_comp m I.ι
  have e := DCAG.SheafOfModules.monoRangeIso (m ≫ I.ι) hm
  refine ⟨_, DCAG.SheafOfModules.monoRange_le (m ≫ I.ι) hm I m rfl,
    ⟨SheafOfModules.IsQuasicoherentOnSite.of_iso e
      ((isQuasicoherentOnSite_iff_isCartesianOnAffineCharts B S hS X.1 X.2 _).2
        (D.isCartesianOnAffineCharts_toSubmodule hF)),
      DCAG.SheafOfModules.isFiniteTypeOnSite_of_isFiniteType _
        ((DCAG.SheafOfModules.isFiniteType_of_isFiniteTypeOnSite _
          (D.isFiniteTypeOnSite_toSubmodule hF)).of_iso e)⟩, fun x hx ↦ ?_⟩
  exact ⟨⟨⟨x, hs x hx⟩, hD ⟨x, hx⟩ (Finset.mem_univ _)⟩, rfl⟩

variable (B S hS) in
/-- Let `C` be a closed subspace of a quasi-compact and quasi-separated algebraic space `X`, let
`p : U ⟶ X` be an étale morphism from a quasi-compact scheme, and `J₀` an ideal of finite type on
`U` contained in the ideal of the base change of `C`.  Then `C` lies in a closed subspace `T` of
finite presentation such that `J₀` is contained in the ideal of the base change of `T`. -/
theorem exists_isFinitePresentation_le_chartKer
    (X : AlgebraicSpaces B S hS) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1) (C : ClosedSubspaces B S hS X.1)
    {U : BigFppfOver B S hS} [CompactSpace ((BigFppfOver.toScheme B S hS).obj U)]
    (p : yoneda.obj U ⟶ X.1)
    (hp : MorphismProperty.presheaf (MorphismProperty.inverseImage @Etale
      (BigFppfOver.toScheme B S hS)) p)
    (J₀ : ((BigFppfOver.toScheme B S hS).obj U).IdealSheafData) (hJ₀ : J₀.IsFiniteType)
    (hJ₀C : J₀ ≤ chartKer B S hS X C p) :
    ∃ T : ClosedSubspaces B S hS X.1, IsFinitePresentation B S hS T.1.ι ∧ C.1 ≤ T.1 ∧
      J₀ ≤ chartKer B S hS X T p := by
  have hUa := isAlgebraicSpace_yoneda B S hS U
  obtain ⟨V, a, hV, hs, he⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS _ hUa).1
      (isQuasiCompact_yoneda_of_compact B S hS U inferInstance)
  obtain ⟨r, rfl⟩ := yoneda.map_surjective a
  have he' := presheaf_etale_of_isEtale B S hS he
  let E : SmallEtale B S hS X.1 := ⟨CostructuredArrow.mk (yoneda.map r ≫ p),
    etale_comp_of_scheme B S hS r p ((presheaf_yoneda_map_etale_iff B S hS r).1 he') hp⟩
  have hE : IsAffine ((BigFppfOver.toScheme B S hS).obj E.1.left) := hV
  have hJ (T : ClosedSubspaces B S hS X.1) := comap_chartKer B S hS X T p r E.1.hom rfl
  obtain ⟨s, hs'⟩ := hJ₀.comap ((BigFppfOver.toScheme B S hS).map r) ⟨⊤, isAffineOpen_top _⟩
  obtain ⟨K, hK, hKf, hsK⟩ := exists_isFiniteTypeQuasicoherentIdeal_mem X hXqc hXqs _
    (isQuasicoherentOnSite_definingIdealSheaf B S hS X C) (E := E) hE s fun x hx ↦ by
      have h : J₀.comap _ ≤ _ := (Scheme.IdealSheafData.comap_mono _ hJ₀C).trans (hJ C).le
      exact (chartKer_ideal_top_eq_definingIdealAt B S hS X C E).le
        (h ⟨⊤, isAffineOpen_top _⟩ (hs' ▸ Submodule.subset_span hx))
  obtain ⟨T, rfl⟩ := exists_definingIdealSheaf_eq_of_isQuasicoherentOnSite B S hS X K hKf.1
  refine ⟨T, (isFinitePresentation_iff_isFiniteTypeOnSite_kernelIdealSheaf B S hS
    (ObjectProperty.homMk T.1.ι : (⟨T.1.toFunctor, T.2.1⟩ : AlgebraicSpaces B S hS) ⟶ X) T.2.2).2
    hKf.2, le_of_definingIdealSheaf_le B S hS X C T hK, ?_⟩
  rw [le_chartKer_iff]
  refine le_of_preimage_le_of_surjective_etale hUa (isClosedSubspace_idealPoints J₀).1.isSheaf hs
    he' ?_
  rw [← Subfunctor.preimage_comp, ← idealPoints_comap, ← le_chartKer_iff]
  refine Scheme.IdealSheafData.le_of_isAffine (hs'.ge.trans (Submodule.span_le.2 fun x hx ↦ ?_))
  exact (chartKer_ideal_top_eq_definingIdealAt B S hS X T E).ge (hsK x hx)

end AlgebraicGeometry.Space
