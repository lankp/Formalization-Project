/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/PointsOfFiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.JacobsonPoints.Basic

/-!
# Points of finite type

A point of an algebraic space is of finite type if it is represented by a morphism from the spectrum
of a field that is locally of finite type. These points are the images of the closed points of étale
charts, and every nonempty locally closed set of points contains one.

## References

* [Stacks Project, Tag 0487](https://stacks.math.columbia.edu/tag/0487)
* [Stacks Project, Tag 06EF](https://stacks.math.columbia.edu/tag/06EF)
* [Stacks Project, Tag 06EG](https://stacks.math.columbia.edu/tag/06EG)
* [Stacks Project, Tag 06EH](https://stacks.math.columbia.edu/tag/06EH)
* [Stacks Project, Tag 06EJ](https://stacks.math.columbia.edu/tag/06EJ)
* [Stacks Project, Tag 06EK](https://stacks.math.columbia.edu/tag/06EK)
* [Stacks Project, Tag 06EL](https://stacks.math.columbia.edu/tag/06EL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

open DCAG.SeparationLocal (openObj openObjHom)

universe u

namespace AlgebraicGeometry.Space

/-! ### Points of finite type of a scheme -/

/-- A closed point of a scheme is of finite type. -/
private theorem isFiniteTypePoint_of_isClosed_singleton {Z : Scheme.{u}} {z : Z}
    (hz : IsClosed ({z} : Set Z)) : AlgebraicGeometry.IsFiniteTypePoint z := by
  have : _root_.AlgebraicGeometry.IsClosedImmersion (Z.fromSpecResidueField z) :=
    isClosed_singleton_iff_isClosedImmersion.mp hz
  have hlft : LocallyOfFiniteType (Z.fromSpecResidueField z) := inferInstance
  exact ((finiteType_specField_tfae (Z.fromSpecResidueField z)).out 2 1).mp hlft

/-- A point of finite type of a scheme is closed in some affine open neighbourhood. -/
private theorem exists_affineOpen_isClosed_singleton {Z : Scheme.{u}} {z : Z}
    (hz : AlgebraicGeometry.IsFiniteTypePoint z) :
    ∃ (V : Z.affineOpens) (hzV : z ∈ V.1), IsClosed ({(⟨z, hzV⟩ : V.1)} : Set V.1) := by
  obtain ⟨V, -, w, hw, hclosed, -⟩ :=
    ((finiteType_specField_tfae (Z.fromSpecResidueField z)).out 2 4).mp hz.1
  have hwz : (w : Z) = z :=
    hw.trans ((Scheme.SpecToEquivOfField_apply_fst _ _ _).trans
      (Scheme.fromSpecResidueField_apply _ _))
  refine ⟨V, hwz ▸ w.2, ?_⟩
  rw [show (⟨z, hwz ▸ w.2⟩ : V.1) = w from Subtype.ext hwz.symm]
  exact hclosed

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Points of finite type of an algebraic space -/

/-- A point of an algebraic space is *of finite type* if it is represented by a morphism from the
spectrum of a field that is locally of finite type. -/
@[stacks 06EG "finite type point"]
abbrev IsFiniteTypePoint (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (x : points B S hS X) : Prop :=
  ∃ p : FieldValuedPoint B S hS X, p.class B S hS X = x ∧
    IsLocallyOfFiniteType B S hS (yonedaEquiv.symm p.value)

/-- The set of points of finite type of an algebraic space. -/
@[stacks 06EG "set of finite type points"]
abbrev finiteTypePoints (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) : Set (points B S hS X) :=
  {x | IsFiniteTypePoint B S hS X x}

/-! ### Points of finite type of étale charts -/

/-- A morphism of schemes is locally of finite type as a morphism of algebraic spaces if and only if
it is so as a morphism of schemes. -/
theorem isLocallyOfFiniteType_yoneda_map_iff {U V : BigFppfOver B S hS} (k : U ⟶ V) :
    IsLocallyOfFiniteType B S hS (yoneda.map k) ↔
      LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map k) :=
  holdsOnEveryEtaleChart_yoneda_map_iff B S hS
    LocallyOfFiniteType.isEtaleLocalOnSourceAndTarget k

/-- The morphism of schemes that represents a point `z` of a scheme `U` is `Spec κ(z) ⟶ U`. -/
theorem toScheme_map_schemePointRepresentative_value (U : BigFppfOver B S hS)
    (z : (BigFppfOver.toScheme B S hS).obj U) :
    (BigFppfOver.toScheme B S hS).map (schemePointRepresentative B S hS U z).value =
      ((BigFppfOver.toScheme B S hS).obj U).fromSpecResidueField z := by
  change B.inclusion.map (B.inclusion.preimage _) = _
  rw [Functor.map_preimage]

/-- Let `z` be a point of finite type of a scheme `U`. Then `Spec κ(z) ⟶ U` is locally of finite
type. -/
private theorem isLocallyOfFiniteType_schemePointRepresentative (U : BigFppfOver B S hS)
    {z : (BigFppfOver.toScheme B S hS).obj U}
    (hz : AlgebraicGeometry.IsFiniteTypePoint z) :
    IsLocallyOfFiniteType B S hS
      (yonedaEquiv.symm (schemePointRepresentative B S hS U z).value) := by
  rw [show yonedaEquiv.symm (schemePointRepresentative B S hS U z).value =
      yoneda.map (schemePointRepresentative B S hS U z).value from
    yonedaEquiv.injective (by rw [Equiv.apply_symm_apply, yonedaEquiv_yoneda_map]),
    isLocallyOfFiniteType_yoneda_map_iff, toScheme_map_schemePointRepresentative_value]
  exact hz.1

/-- Let `Spec K ⟶ X` and `X ⟶ Y` be locally of finite type. Then so is `Spec K ⟶ Y`. -/
private theorem isLocallyOfFiniteType_map_value
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hf : IsLocallyOfFiniteType B S hS f)
    (p : FieldValuedPoint B S hS X)
    (hp : IsLocallyOfFiniteType B S hS (yonedaEquiv.symm p.value)) :
    IsLocallyOfFiniteType B S hS (yonedaEquiv.symm (FieldValuedPoint.map B S hS X f p).value) := by
  rw [show yonedaEquiv.symm (FieldValuedPoint.map B S hS X f p).value =
      yonedaEquiv.symm p.value ≫ f from
    (yonedaEquiv_symm_naturality_right (p.siteObject B S hS X) f p.value).symm]
  exact isLocallyOfFiniteType_comp B S hS
    (isAlgebraicSpace_yoneda B S hS (p.siteObject B S hS X)) hX hY _ _ hp hf

/-- Let `U ⟶ X` be étale with `U` a scheme. The image in `|X|` of a point of finite type of `U` is
of finite type. -/
private theorem isFiniteTypePoint_pointsMap_schemePointRepresentative
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    {U : BigFppfOver B S hS} {φ : yoneda.obj U ⟶ X} (hφ : IsEtale B S hS φ)
    {z : (BigFppfOver.toScheme B S hS).obj U}
    (hz : AlgebraicGeometry.IsFiniteTypePoint z) :
    IsFiniteTypePoint B S hS X
      (pointsMap B S hS (yoneda.obj U) φ
        ((schemePointRepresentative B S hS U z).class B S hS (yoneda.obj U))) := by
  refine ⟨FieldValuedPoint.map B S hS (yoneda.obj U) φ (schemePointRepresentative B S hS U z),
    (pointsMap_class B S hS (yoneda.obj U) φ (schemePointRepresentative B S hS U z)).symm, ?_⟩
  exact isLocallyOfFiniteType_map_value B S hS φ (isAlgebraicSpace_yoneda B S hS U) hX
    (isLocallyOfFiniteType_of_isEtale B S hS hX hφ) _
    (isLocallyOfFiniteType_schemePointRepresentative B S hS U hz)

/-- Let `U ⟶ X` be étale with `U` a scheme and let `y` be a point of finite type of `U`. Then an
affine open subscheme of `U` has `y` as a closed point. -/
private theorem exists_isAffine_isClosed_etaleChart {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {U : BigFppfOver B S hS} {φ : yoneda.obj U ⟶ X} (hφ : IsEtale B S hS φ)
    {y : (BigFppfOver.toScheme B S hS).obj U} (hy : AlgebraicGeometry.IsFiniteTypePoint y) :
    ∃ (V : BigFppfOver B S hS) (ψ : yoneda.obj V ⟶ X)
      (p : FieldValuedPoint B S hS (yoneda.obj V)),
      IsAffine ((BigFppfOver.toScheme B S hS).obj V) ∧ IsEtale B S hS ψ ∧
        IsClosed ({schemePoint B S hS V p} : Set ((BigFppfOver.toScheme B S hS).obj V)) ∧
        pointsMap B S hS (yoneda.obj V) ψ (p.class B S hS (yoneda.obj V)) =
          pointsMap B S hS (yoneda.obj U) φ
            ((schemePointRepresentative B S hS U y).class B S hS (yoneda.obj U)) := by
  obtain ⟨V, hyV, hyc⟩ := exists_affineOpen_isClosed_singleton hy
  let j := openObjHom B S hS U V.1.ι
  have hj : Etale ((BigFppfOver.toScheme B S hS).map j) := inferInstanceAs (Etale V.1.ι)
  let z : (BigFppfOver.toScheme B S hS).obj (openObj B S hS U V.1.ι) :=
    show V.1.toScheme from ⟨y, hyV⟩
  refine ⟨_, yoneda.map j ≫ φ, schemePointRepresentative B S hS _ z, V.2,
    isEtale_comp B S hS (isEtale_of_presheaf_etale B S hS
      ((presheaf_yoneda_map_etale_iff B S hS j).2 hj)) hφ, ?_, ?_⟩
  · rw [schemePointRepresentative_point]
    exact hyc
  · rw [pointsMap_comp_apply]
    refine congrArg _ (injective_pointsToScheme B S hS U ?_)
    rw [pointsToScheme_pointsMap_yoneda]
    exact (congrArg _ (schemePointRepresentative_point B S hS _ z)).trans
      (schemePointRepresentative_point B S hS U y).symm

/-- The representatives of a point of a scheme and of its image under a morphism are compatible. -/
private theorem class_schemePointRepresentative_map {W U : BigFppfOver B S hS} (h : W ⟶ U)
    (w : (BigFppfOver.toScheme B S hS).obj W) :
    (schemePointRepresentative B S hS U ((BigFppfOver.toScheme B S hS).map h w)).class B S hS _ =
      pointsMap B S hS (yoneda.obj W) (yoneda.map h)
        ((schemePointRepresentative B S hS W w).class B S hS (yoneda.obj W)) := by
  refine injective_pointsToScheme B S hS U ?_
  rw [pointsToScheme_pointsMap_yoneda]
  exact (schemePointRepresentative_point B S hS U _).trans
    (congrArg _ (schemePointRepresentative_point B S hS W w)).symm

/-- A point of finite type of an algebraic space is the image of a closed point of an affine scheme
that is étale over it. -/
private theorem exists_isAffine_isClosed_etaleChart_of_isFiniteTypePoint
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    {x : points B S hS X} (hx : IsFiniteTypePoint B S hS X x) :
    ∃ (U : BigFppfOver B S hS) (φ : yoneda.obj U ⟶ X)
      (p : FieldValuedPoint B S hS (yoneda.obj U)),
      IsAffine ((BigFppfOver.toScheme B S hS).obj U) ∧ IsEtale B S hS φ ∧
        IsClosed ({schemePoint B S hS U p} : Set ((BigFppfOver.toScheme B S hS).obj U)) ∧
        pointsMap B S hS (yoneda.obj U) φ (p.class B S hS (yoneda.obj U)) = x := by
  obtain ⟨p, hpx, hplft⟩ := hx
  obtain ⟨U, φ, hφsurj, hφetale⟩ := hX.exists_atlas
  set A := p.siteObject B S hS X
  set η : yoneda.obj A ⟶ X := yonedaEquiv.symm p.value
  set W := hφsurj.rep.pullback η
  set fst := hφsurj.rep.fst' η
  set snd := hφsurj.rep.snd η
  have hsq : IsPullback (yoneda.map fst) (yoneda.map snd) φ η := hφsurj.rep.isPullback' η
  have hsndSurj : Surjective ((BigFppfOver.toScheme B S hS).map snd) :=
    hφsurj.property η (yoneda.map fst) snd hsq
  have hsndEtale : Etale ((BigFppfOver.toScheme B S hS).map snd) :=
    hφetale.property η (yoneda.map fst) snd hsq
  have _ : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map fst) :=
    hplft W U (yoneda.map snd) φ fst
      ((presheaf_yoneda_map_etale_iff B S hS snd).2 hsndEtale) hφetale hsq.w
  obtain ⟨w₀, -⟩ := hsndSurj.surj (IsLocalRing.closedPoint p.carrier)
  obtain ⟨w, -, hwft⟩ := AlgebraicGeometry.inter_finiteTypePoints_nonempty
    (S := (BigFppfOver.toScheme B S hS).obj W) (T := Set.univ)
    isClosed_univ.isLocallyClosed ⟨w₀, Set.mem_univ _⟩
  have hyft : AlgebraicGeometry.IsFiniteTypePoint
      ((BigFppfOver.toScheme B S hS).map fst w) :=
    AlgebraicGeometry.mapsTo_finiteTypePoints ((BigFppfOver.toScheme B S hS).map fst) hwft
  obtain ⟨V, ψ, q, hV, hψ, hq, hqφ⟩ := exists_isAffine_isClosed_etaleChart B S hS
    ((isEtale_iff_presheaf_of_yoneda B S hS φ).2 hφetale) hyft
  refine ⟨V, ψ, q, hV, hψ, hq, hqφ.trans ?_⟩
  rw [class_schemePointRepresentative_map]
  exact (pointsMap_apply_comm B S hS hsq.w _).trans
    ((FieldValuedPoint.pointsMap_eq_class B S hS p _).trans hpx)

/-- Let `U ⟶ X` be étale with `U` a scheme. The image in `|X|` of a closed point of `U` is of finite
type. -/
private theorem isFiniteTypePoint_of_isClosed_etaleChart
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    {x : points B S hS X} {U : BigFppfOver B S hS} {φ : yoneda.obj U ⟶ X}
    (hφ : IsEtale B S hS φ) {p : FieldValuedPoint B S hS (yoneda.obj U)}
    (hclosed : IsClosed ({schemePoint B S hS U p} :
      Set ((BigFppfOver.toScheme B S hS).obj U)))
    (hpx : pointsMap B S hS (yoneda.obj U) φ (p.class B S hS (yoneda.obj U)) = x) :
    IsFiniteTypePoint B S hS X x := by
  have hmain := isFiniteTypePoint_pointsMap_schemePointRepresentative B S hS hX hφ
    (isFiniteTypePoint_of_isClosed_singleton hclosed)
  rw [show (schemePointRepresentative B S hS U (schemePoint B S hS U p)).class B S hS
        (yoneda.obj U) = p.class B S hS (yoneda.obj U) from
    schemePointRepresentative_class B S hS U p, hpx] at hmain
  exact hmain

/-- A point of an algebraic space is of finite type if and only if it is the image of a closed point
of a scheme that is étale over it. -/
@[stacks 06EF, stacks 06EH "all scheme charts"]
theorem isFiniteTypePoint_iff_exists_isClosed_etaleChart
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)
    (x : points B S hS X) :
    IsFiniteTypePoint B S hS X x ↔
      ∃ (U : BigFppfOver B S hS) (φ : yoneda.obj U ⟶ X)
        (p : FieldValuedPoint B S hS (yoneda.obj U)),
        IsEtale B S hS φ ∧
          IsClosed ({schemePoint B S hS U p} : Set ((BigFppfOver.toScheme B S hS).obj U)) ∧
          pointsMap B S hS (yoneda.obj U) φ (p.class B S hS (yoneda.obj U)) = x := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨U, φ, p, -, hφ, hclosed, hpx⟩ :=
      exists_isAffine_isClosed_etaleChart_of_isFiniteTypePoint B S hS hX hx
    exact ⟨U, φ, p, hφ, hclosed, hpx⟩
  · rintro ⟨U, φ, p, hφ, hclosed, hpx⟩
    exact isFiniteTypePoint_of_isClosed_etaleChart B S hS hX hφ hclosed hpx

/-! ### Points of finite type in locally closed subsets -/

section LocallyClosed

attribute [local instance] pointTopology

/-- A nonempty locally closed set of points of an algebraic space contains a point of finite type.
-/
@[stacks 06EK "locally closed subsets"]
theorem inter_finiteTypePoints_nonempty (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hX : IsAlgebraicSpace B S hS X) {T : Set (points B S hS X)}
    (hT : IsLocallyClosed T) (hne : T.Nonempty) :
    (T ∩ finiteTypePoints B S hS X).Nonempty := by
  obtain ⟨U, φ, hφsurj, hφetale⟩ := hX.exists_atlas
  have hφEtale : IsEtale B S hS φ := (isEtale_iff_presheaf_of_yoneda B S hS φ).2 hφetale
  set e := schemePointsHomeomorph B S hS U
  set Tp := pointsMap B S hS (yoneda.obj U) φ ⁻¹' T with hTp
  have hTsLc : IsLocallyClosed (e.symm ⁻¹' Tp) :=
    (hT.preimage (continuous_pointsMap B S hS φ)).preimage e.symm.continuous
  obtain ⟨t, ht⟩ := hne
  obtain ⟨z, hz⟩ := (presheafSurjective_iff_isSurjective_yoneda B S hS X hX U φ).1 hφsurj t
  have hTsNe : (e.symm ⁻¹' Tp).Nonempty := by
    refine ⟨e z, ?_⟩
    rw [Set.mem_preimage, Homeomorph.symm_apply_apply, hTp, Set.mem_preimage, hz]
    exact ht
  obtain ⟨z₀, hz₀, hz₀ft⟩ :=
    AlgebraicGeometry.inter_finiteTypePoints_nonempty hTsLc hTsNe
  refine ⟨pointsMap B S hS (yoneda.obj U) φ
      ((schemePointRepresentative B S hS U z₀).class B S hS (yoneda.obj U)), ?_,
    isFiniteTypePoint_pointsMap_schemePointRepresentative B S hS hX hφEtale hz₀ft⟩
  have hcl : e ((schemePointRepresentative B S hS U z₀).class B S hS (yoneda.obj U)) = z₀ :=
    schemePointRepresentative_point B S hS U z₀
  have hmem : e.symm z₀ ∈ Tp := hz₀
  rwa [← hcl, Homeomorph.symm_apply_apply] at hmem

/-- The points of finite type in a closed set of points of an algebraic space are dense in it. -/
@[stacks 06EK "closed subsets"]
theorem closure_inter_finiteTypePoints (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hX : IsAlgebraicSpace B S hS X) {T : Set (points B S hS X)} (hT : IsClosed T) :
    closure (T ∩ finiteTypePoints B S hS X) = T := by
  refine le_antisymm (closure_minimal Set.inter_subset_left hT) fun x hx ↦ ?_
  rw [mem_closure_iff]
  intro V hV hxV
  obtain ⟨y, hyTV, hyft⟩ := inter_finiteTypePoints_nonempty B S hS X hX
    (hT.isLocallyClosed.inter hV.isLocallyClosed) ⟨x, hx, hxV⟩
  exact ⟨y, hyTV.2, hyTV.1, hyft⟩

end LocallyClosed

end AlgebraicGeometry.Space

end
