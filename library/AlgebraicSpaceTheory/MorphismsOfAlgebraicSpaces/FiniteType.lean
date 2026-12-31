/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/FiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcOpenSubspaceDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.Dimension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Local
public import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresQuotient
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.ModulesOnSites.IdealSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.EpiOver
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.Divisors.AlgebraicGeometry.MoreMorphisms.RegularImmersion.Composition
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.IdealEquality
public import SchemeTheory.Divisors.MoreMorphisms.RegularIdealSheaf.FlatBaseChange
public import SchemeTheory.Divisors.SequenceSpreadingOut
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.EtaleLocalHom
public import SchemeTheory.MoreOnFlatness.Morphisms.FlatMorphisms.EtaleBase
public import SchemeTheory.MoreOnMorphisms.LocusOpen
public import SchemeTheory.MorphismsOfSchemes.Affine.Over
public import SchemeTheory.MorphismsOfSchemes.Limits.DescendingMorphisms.EtaleUnramified
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.Schemes.IdealSheafAffine
public import SchemeTheory.Schemes.ModuleSpecGammaAdditive

/-!
# Morphisms locally of finite type

A morphism of algebraic spaces is locally of finite type if and only if it is so at every point,
after base change to schemes or to affine schemes, on one surjective étale chart of the source or of
the target, on one or on all étale charts, or on Zariski coverings. An immersion is locally of
finite type.

## References

* [Stacks Project, Tag 040Y](https://stacks.math.columbia.edu/tag/040Y)
* [Stacks Project, Tag 06ED](https://stacks.math.columbia.edu/tag/06ED)
-/
@[expose] public section

open CategoryTheory CategoryTheory.Limits

open DCAG.SeparationLocal (openObjHom)

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A morphism of the big fppf site of `S` whose underlying morphism of schemes is an
immersion is locally of finite type, Mathlib's `AlgebraicGeometry.IsImmersion` being an
instance of `AlgebraicGeometry.LocallyOfFiniteType`. -/
theorem inverseImage_isImmersion_le_inverseImage_locallyOfFiniteType :
    MorphismProperty.inverseImage
        (@_root_.AlgebraicGeometry.IsImmersion.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS) ≤
      MorphismProperty.inverseImage
        (@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS) := by
  intro U V h hh
  have : _root_.AlgebraicGeometry.IsImmersion
    ((BigFppfOver.toScheme B S hS).map h) := hh
  exact inferInstanceAs (LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map h))

/-- An immersion of algebraic spaces is locally of finite type. -/
@[stacks 06ED]
theorem isLocallyOfFiniteType_of_isImmersion (f : X ⟶ Y) (hf : IsImmersion B S hS f) :
    IsLocallyOfFiniteType B S hS f :=
  presheafImpliesHoldsOnEveryEtaleChart_locallyOfFiniteType B S hS f
    (MorphismProperty.relative_monotone
      (inverseImage_isImmersion_le_inverseImage_locallyOfFiniteType B S hS) _ hf)

/-! ### Cartesian squares and open subspaces -/

/-- A cartesian square of presheaves whose corners are algebraic spaces is cartesian in the category
of algebraic spaces. -/
theorem isPullback_homMk
    {F G H K : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G)
    (hH : IsAlgebraicSpace B S hS H) (hK : IsAlgebraicSpace B S hS K)
    {p : K ⟶ F} {q : K ⟶ G} {f : F ⟶ H} {g : G ⟶ H} (sq : IsPullback p q f g) :
    IsPullback
      (ObjectProperty.homMk p : (⟨K, hK⟩ : AlgebraicSpaces B S hS) ⟶ ⟨F, hF⟩)
      (ObjectProperty.homMk q : (⟨K, hK⟩ : AlgebraicSpaces B S hS) ⟶ ⟨G, hG⟩)
      (ObjectProperty.homMk f : (⟨F, hF⟩ : AlgebraicSpaces B S hS) ⟶ ⟨H, hH⟩)
      (ObjectProperty.homMk g : (⟨G, hG⟩ : AlgebraicSpaces B S hS) ⟶ ⟨H, hH⟩) :=
  IsPullback.of_map_of_faithful (F := ObjectProperty.ι _) sq

/-- A base change of a morphism of algebraic spaces that is locally of finite type is locally of
finite type. -/
theorem isLocallyOfFiniteType_of_isPullback'
    {W X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hW : IsAlgebraicSpace B S hS W) (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hZ : IsAlgebraicSpace B S hS Z)
    {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (sq : IsPullback a b f g)
    (hf : IsLocallyOfFiniteType B S hS f) :
    IsLocallyOfFiniteType B S hS b :=
  (isLocallyOfFiniteType_isStableUnderBaseChange B S hS).of_isPullback
    (isPullback_homMk B S hS hX hY hZ hW sq) hf

/-- The inclusion of an open subspace is locally of finite type. -/
private theorem isLocallyOfFiniteType_ι_of_isOpenSubspace
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    {Z : Subfunctor X} (hZ : IsOpenSubspace B S hS Z) :
    IsLocallyOfFiniteType B S hS Z.ι :=
  isLocallyOfFiniteType_of_isEtale B S hS hX (isEtale_ι_of_isOpenSubspace hZ)

/-! ### The criteria -/

/-- A morphism that is locally of finite type is of finite type at every point of its source. -/
theorem isFiniteTypeAt_of_isLocallyOfFiniteType (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (hf : IsLocallyOfFiniteType B S hS f) (x : points B S hS X) :
    IsFiniteTypeAt B S hS f x := by
  have hTop : IsOpenSubspace B S hS (⊤ : Subfunctor X) := isOpenSubspace_top hX
  obtain ⟨x', hx'⟩ := pointsMap_surjective_of_isIso B S hS (⊤ : Subfunctor X).ι x
  exact ⟨⊤, hTop, x', hx', isLocallyOfFiniteType_comp B S hS hTop.1 hX hY (⊤ : Subfunctor X).ι f
    (isLocallyOfFiniteType_ι_of_isOpenSubspace B S hS hX hTop) hf⟩

/-- A base change of a morphism that is locally of finite type is locally of finite type. -/
theorem isLocallyOfFiniteType_pullback_fst (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hZ : IsAlgebraicSpace B S hS Z) (f : X ⟶ Y) (g : Z ⟶ Y)
    (hf : IsLocallyOfFiniteType B S hS f) :
    IsLocallyOfFiniteType B S hS (pullback.fst g f) :=
  (isLocallyOfFiniteType_isStableUnderBaseChange B S hS).of_isPullback
    (AlgebraicSpaces.isPullback_fiberProduct B S hS
      (ObjectProperty.homMk g : (⟨Z, hZ⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Y, hY⟩)
      (ObjectProperty.homMk f : (⟨X, hX⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Y, hY⟩)).flip hf

/-- Let `f : X ⟶ Y` be a morphism with étale charts `U ⟶ X` and `V ⟶ Y` and a chart morphism `U ⟶
V`. The induced morphism `U ⟶ V ×_Y X` is étale. -/
private theorem exists_presheaf_etale_lift_pullback (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) {U V : BigFppfOver B S hS}
    (a : yoneda.obj U ⟶ X) (b : yoneda.obj V ⟶ Y) (α : U ⟶ V)
    (ha : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (hb : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf b)
    (hsquare : yoneda.map α ≫ b = a ≫ f) :
    ∃ k : yoneda.obj U ⟶ Limits.pullback b f,
      (MorphismProperty.inverseImage
        (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf k ∧ k ≫ pullback.fst b f = yoneda.map α := by
  have hValg := isAlgebraicSpace_yoneda B S hS V
  have hpb := AlgebraicSpaces.isPullback_fiberProduct B S hS
    (ObjectProperty.homMk b : (⟨yoneda.obj V, hValg⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Y, hY⟩)
    (ObjectProperty.homMk f : (⟨X, hX⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Y, hY⟩)
  refine ⟨pullback.lift (yoneda.map α) a hsquare, ?_, pullback.lift_fst _ _ _⟩
  exact presheaf_etale_of_isEtale B S hS
    (isEtale_of_isEtale_over B S hS (isAlgebraicSpace_yoneda B S hS U)
      (isAlgebraicSpace_pullback B S hS b f hValg hX hY) hX _ a (pullback.snd b f)
      (isEtale_of_presheaf_etale B S hS ha)
      (isEtale_of_isPullback B S hS _ _ _ _ hpb (isEtale_of_presheaf_etale B S hS hb))
      (pullback.lift_snd _ _ _))

/-- A morphism is locally of finite type if its base changes to all schemes are so. -/
theorem isLocallyOfFiniteType_of_pullback_fst (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (h3 : ∀ (Z : BigFppfOver B S hS) (g : yoneda.obj Z ⟶ Y),
      IsLocallyOfFiniteType B S hS (pullback.fst g f)) :
    IsLocallyOfFiniteType B S hS f := by
  intro U V a b h ha hb hsquare
  obtain ⟨k, hk, hkfst⟩ := exists_presheaf_etale_lift_pullback B S hS hX hY f a b h ha hb hsquare
  refine h3 V b U V k (𝟙 (yoneda.obj V)) h hk (presheaf_etale_id B S hS V) ?_
  rw [Category.comp_id, hkfst]

/-- Let the base changes of `f` to all affine schemes be locally of finite type. On an étale chart
square of `f` with affine target chart, the chart morphism is locally of finite type. -/
private theorem locallyOfFiniteType_map_of_isAffine (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (h4 : ∀ (Z : BigFppfOver B S hS) (g : yoneda.obj Z ⟶ Y),
      IsAffine ((BigFppfOver.toScheme B S hS).obj Z) →
        IsLocallyOfFiniteType B S hS (pullback.fst g f))
    (U V : BigFppfOver B S hS) (a : yoneda.obj U ⟶ X) (b : yoneda.obj V ⟶ Y) (α : U ⟶ V)
    (ha : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (hb : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf b)
    (hsquare : yoneda.map α ≫ b = a ≫ f)
    (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj V)) :
    LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map α) := by
  obtain ⟨k, hk, hkfst⟩ := exists_presheaf_etale_lift_pullback B S hS hX hY f a b α ha hb hsquare
  refine h4 V b hV U V k (𝟙 (yoneda.obj V)) α hk (presheaf_etale_id B S hS V) ?_
  rw [Category.comp_id, hkfst]

/-- A morphism is locally of finite type if its base changes to all affine schemes are so. -/
theorem isLocallyOfFiniteType_of_pullback_fst_of_isAffine (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (h4 : ∀ (Z : BigFppfOver B S hS) (g : yoneda.obj Z ⟶ Y),
      IsAffine ((BigFppfOver.toScheme B S hS).obj Z) →
        IsLocallyOfFiniteType B S hS (pullback.fst g f)) :
    IsLocallyOfFiniteType B S hS f := by
  intro U V a b α ha hb hsquare
  set T := BigFppfOver.toScheme B S hS
  set C := (T.obj V).affineCover
  have _ : IsZariskiLocalAtTarget (@LocallyOfFiniteType.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := RingHom.FiniteType)
  apply MorphismProperty.IsLocalAtTarget.of_zeroHypercover (P := @LocallyOfFiniteType.{u}) C
  intro i
  have _ : AlgebraicGeometry.IsOpenImmersion (C.f i) := C.map_prop i
  let j := openObjHom B S hS V (C.f i)
  have hj : AlgebraicGeometry.Etale (T.map j) :=
    inferInstanceAs (AlgebraicGeometry.Etale (C.f i))
  have hsq := (IsPullback.of_hasPullback α j).map T
  have hcomm : yoneda.map (pullback.snd α j) ≫ yoneda.map j ≫ b =
      (yoneda.map (pullback.fst α j) ≫ a) ≫ f := by
    rw [← yoneda.map_comp_assoc, ← pullback.condition, yoneda.map_comp, Category.assoc, hsquare,
      Category.assoc]
  have hmul := isMultiplicative_presheaf_etale B S hS
  have _ : MorphismProperty.RespectsIso (@LocallyOfFiniteType.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  refine hsq.isoPullback_inv_snd ▸ (MorphismProperty.cancel_left_of_respectsIso _
    hsq.isoPullback.inv _).2 (locallyOfFiniteType_map_of_isAffine B S hS hX hY f h4 _ _ _ _ _
      (MorphismProperty.comp_mem _ _ _ ((presheaf_yoneda_map_etale_iff B S hS _).2
        (MorphismProperty.of_isPullback hsq.flip hj)) ha)
      (MorphismProperty.comp_mem _ _ _ ((presheaf_yoneda_map_etale_iff B S hS j).2 hj) hb) hcomm
      (Scheme.isAffine_affineCover (T.obj V) i))

/-- An isomorphism is locally of finite type. -/
private theorem isLocallyOfFiniteType_of_isIso
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hG : IsAlgebraicSpace B S hS G)
    (e : F ⟶ G) [IsIso e] : IsLocallyOfFiniteType B S hS e := by
  have _ : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).ContainsIdentities :=
    ⟨fun U ↦ by
      change AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map (𝟙 U))
      rw [CategoryTheory.Functor.map_id]
      infer_instance⟩
  have _ : MorphismProperty.RespectsIso (@AlgebraicGeometry.Etale.{u}) :=
    MorphismProperty.RespectsIso.mk _
      (fun e g hg ↦ by
        have _ : AlgebraicGeometry.Etale e.hom := inferInstance
        have _ : AlgebraicGeometry.Etale g := hg
        infer_instance)
      (fun e g hg ↦ by
        have _ : AlgebraicGeometry.Etale e.hom := inferInstance
        have _ : AlgebraicGeometry.Etale g := hg
        infer_instance)
  have _ : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).RespectsIso :=
    MorphismProperty.RespectsIso.inverseImage _ _
  exact isLocallyOfFiniteType_of_isEtale B S hS hG
    (isEtale_of_presheaf_etale B S hS (MorphismProperty.presheaf_of_isIso _ e))

/-- A point whose image lies in an open subspace `Z` lies in the inverse image of `Z`. -/
private theorem mem_range_pointsMap_preimage
    {X' Y' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (a : Y' ⟶ X') (Z : Subfunctor X')
    (hX' : IsAlgebraicSpace B S hS X') (hY' : IsAlgebraicSpace B S hS Y')
    (hZ : IsOpenSubspace B S hS Z)
    (x : points B S hS Y') (z : points B S hS Z.toFunctor)
    (h : pointsMap B S hS Z.toFunctor Z.ι z = pointsMap B S hS Y' a x) :
    x ∈ Set.range (pointsMap B S hS (Z.preimage a).toFunctor (Z.preimage a).ι) := by
  have hP := isOpenSubspace_preimage B S hS a Z hX' hY' hZ
  obtain ⟨w, -, hw⟩ := exists_point_of_isPullback B S hS
    (isPullback_homMk B S hS hZ.1 hY' hX' hP.1 (Subfunctor.isPullback_preimage a Z)) z x h
  exact ⟨w, hw⟩

/-- Let `U ⟶ X` be a morphism from a scheme and let `x` be a point of `U` whose image lies in an
open subspace `W` of `X`. Then the inverse image of `W` has an étale chart that meets `x`. -/
private theorem exists_isEtale_preimage {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) {U : BigFppfOver B S hS} (a : yoneda.obj U ⟶ X)
    {W : Subfunctor X} (hW : IsOpenSubspace B S hS W) (x : points B S hS (yoneda.obj U))
    (z : points B S hS W.toFunctor)
    (h : pointsMap B S hS W.toFunctor W.ι z = pointsMap B S hS (yoneda.obj U) a x) :
    ∃ (A : BigFppfOver B S hS) (φ : yoneda.obj A ⟶ (W.preimage a).toFunctor)
      (y : points B S hS (yoneda.obj A)), IsEtale B S hS φ ∧
        pointsMap B S hS (yoneda.obj A) (φ ≫ (W.preimage a).ι) y = x := by
  have hU := isAlgebraicSpace_yoneda B S hS U
  have hP := isOpenSubspace_preimage B S hS a W hX hU hW
  obtain ⟨y, hy⟩ := mem_range_pointsMap_preimage B S hS a W hX hU hW x z h
  obtain ⟨A, φ, hφ, hφE⟩ := hP.1.exists_atlas
  obtain ⟨w, hw⟩ := (presheafSurjective_iff_isSurjective_yoneda B S hS _ hP.1 A φ).1 hφ y
  refine ⟨A, φ, w, isEtale_of_presheaf_etale B S hS hφE, ?_⟩
  rw [pointsMap_comp, Function.comp_apply, hw, hy]

/-- A morphism is locally of finite type if it is of finite type at every point of its source. -/
theorem isLocallyOfFiniteType_of_isFiniteTypeAt (hX : IsAlgebraicSpace B S hS X)
    (f : X ⟶ Y)
    (h2 : ∀ x : points B S hS X, IsFiniteTypeAt B S hS f x) :
    IsLocallyOfFiniteType B S hS f := by
  intro U V a b α ha hb hchart
  set T := BigFppfOver.toScheme B S hS
  refine (LocallyOfFiniteType.isEtaleLocalOnSourceAndTarget.{u}
    |>.iff_forall_exists_etale_neighborhood (T.map α)).2 ?_
  intro xU
  have hUalg := isAlgebraicSpace_yoneda B S hS U
  set pc := (schemePointRepresentative B S hS U xU).class B S hS (yoneda.obj U)
  have hpcx : pointsToScheme B S hS U pc = xU := schemePointRepresentative_point B S hS U xU
  obtain ⟨W, hWopen, zW, hzW, hWlft⟩ := h2 (pointsMap B S hS (yoneda.obj U) a pc)
  obtain ⟨A, φ, zA, hφE, hzA⟩ := exists_isEtale_preimage B S hS hX a hWopen pc zW hzW
  have hPopen := isOpenSubspace_preimage B S hS a W hX hUalg hWopen
  obtain ⟨c, hc⟩ := yoneda.map_surjective (φ ≫ (W.preimage a).ι)
  have hxA : T.map c (pointsToScheme B S hS A zA) = xU := by
    rw [← pointsToScheme_pointsMap_yoneda B S hS c zA, hc, hzA, hpcx]
  have hcScheme : AlgebraicGeometry.Etale (T.map c) :=
    (presheaf_yoneda_map_etale_iff B S hS c).1 (presheaf_etale_of_isEtale B S hS
      (hc ▸ isEtale_comp B S hS hφE (isEtale_ι_of_isOpenSubspace hPopen)))
  have hdiag : yoneda.map (c ≫ α) ≫ b = (φ ≫ W.fromPreimage a) ≫ W.ι ≫ f := by
    rw [yoneda.map_comp, Category.assoc, hchart, hc, Category.assoc, Category.assoc,
      ← Subfunctor.fromPreimage_ι_assoc]
  have hlocal : LocallyOfFiniteType (T.map (c ≫ α)) :=
    hWlft A V (φ ≫ W.fromPreimage a) b (c ≫ α)
      (presheaf_etale_of_isEtale B S hS (isEtale_comp B S hS hφE
        (isEtale_of_isPullback B S hS _ _ _ _
          (isPullback_homMk B S hS hUalg hWopen.1 hX hPopen.1
            (Subfunctor.isPullback_preimage a W).flip) (isEtale_of_presheaf_etale B S hS ha))))
      hb hdiag
  refine ⟨T.obj A, T.obj V, T.map c, 𝟙 (T.obj V), T.map (c ≫ α),
    pointsToScheme B S hS A zA, hcScheme, inferInstance, hxA, by simp [Functor.map_comp],
    by simpa [Functor.map_comp] using hlocal⟩

/-- If `f : X ⟶ Y` is locally of finite type, then there are Zariski coverings of `Y` and of the
inverse images of its members on which `f` is locally of finite type. -/
theorem exists_zariskiCover_isLocallyOfFiniteType (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (hf : IsLocallyOfFiniteType B S hS f) :
    ∃ (I : Type u) (Yᵢ : I → Subfunctor Y), IsZariskiCover B S hS I Yᵢ ∧
      ∀ i, ∃ (J : Type u) (Xᵢⱼ : J → Subfunctor ((Yᵢ i).preimage f).toFunctor),
        IsZariskiCover B S hS J Xᵢⱼ ∧
          ∀ j, IsLocallyOfFiniteType B S hS ((Xᵢⱼ j).ι ≫ (Yᵢ i).fromPreimage f) := by
  have hYtop : IsOpenSubspace B S hS (⊤ : Subfunctor Y) := isOpenSubspace_top hY
  have hPf : IsOpenSubspace B S hS ((⊤ : Subfunctor Y).preimage f) :=
    isOpenSubspace_preimage B S hS f ⊤ hY hX hYtop
  have h1 : IsLocallyOfFiniteType B S hS (((⊤ : Subfunctor Y).preimage f).ι ≫ f) :=
    isLocallyOfFiniteType_comp B S hS hPf.1 hX hY _ f
      (isLocallyOfFiniteType_ι_of_isOpenSubspace B S hS hX hPf) hf
  have h1' : IsLocallyOfFiniteType B S hS
      ((⊤ : Subfunctor Y).fromPreimage f ≫ (⊤ : Subfunctor Y).ι) := by
    rwa [Subfunctor.fromPreimage_ι]
  have hq : IsLocallyOfFiniteType B S hS ((⊤ : Subfunctor Y).fromPreimage f) :=
    isLocallyOfFiniteType_of_comp B S hS hPf.1 hYtop.1 hY _ _ h1'
  refine ⟨PUnit.{u + 1}, fun _ ↦ ⊤, isZariskiCover_top hY, fun _ ↦
    ⟨PUnit.{u + 1}, fun _ ↦ ⊤, isZariskiCover_top hPf.1, fun _ ↦ ?_⟩⟩
  exact isLocallyOfFiniteType_comp B S hS (isOpenSubspace_top hPf.1).1 hPf.1 hYtop.1 _ _
    (isLocallyOfFiniteType_ι_of_isOpenSubspace B S hS hPf.1 (isOpenSubspace_top hPf.1)) hq

/-- Let `k : Z ⟶ X` be an open immersion such that `k ≫ f` is locally of finite type. Then `f` is of
finite type at the image of every point of `Z`. -/
private theorem isFiniteTypeAt_pointsMap_of_isOpenImmersion
    {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hZ : IsAlgebraicSpace B S hS Z)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (k : Z ⟶ X) [Mono k]
    (hk : IsOpenImmersion B S hS k) (hf : IsLocallyOfFiniteType B S hS (k ≫ f))
    (z : points B S hS Z) : IsFiniteTypeAt B S hS f (pointsMap B S hS Z k z) := by
  let e : Z ≅ (Subfunctor.range k).toFunctor := asIso (Subfunctor.toRange k)
  have hk' : e.hom ≫ (Subfunctor.range k).ι = k := Subfunctor.toRange_ι k
  have he : e.inv ≫ k = (Subfunctor.range k).ι := e.inv_comp_eq.2 hk'.symm
  have hW : IsAlgebraicSpace B S hS (Subfunctor.range k).toFunctor := hZ.of_iso e
  have _ : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.IsOpenImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf.RespectsIso :=
    MorphismProperty.relative_respectsIso _
  refine ⟨Subfunctor.range k, ⟨hW, he ▸ MorphismProperty.RespectsIso.precomp _ e.inv k hk⟩,
    pointsMap B S hS Z e.hom z, ?_, ?_⟩
  · rw [← Function.comp_apply (f := pointsMap B S hS _ _), ← pointsMap_comp, hk']
  · rw [← he, Category.assoc]
    exact isLocallyOfFiniteType_comp B S hS hW hZ hY e.inv (k ≫ f)
      (isLocallyOfFiniteType_of_isIso B S hS hZ e.inv) hf

/-- Every point of an algebraic space lies in a member of a given Zariski covering. -/
private theorem exists_pointsMap_eq_of_isZariskiCover {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) {I : Type u} {G : I → Subfunctor F}
    (hG : IsZariskiCover B S hS I G) (x : points B S hS F) :
    ∃ i z, pointsMap B S hS (G i).toFunctor (G i).ι z = x :=
  Set.mem_iUnion.mp (((isZariskiCover_iff_iUnion_points B S hS F hF I G hG.1).mp hG).symm ▸
    Set.mem_univ x)

/-- Let there be Zariski coverings of `Y` and of the inverse images of its members on which `f : X ⟶
Y` is locally of finite type. Then `f` is of finite type at every point. -/
theorem isFiniteTypeAt_of_zariskiCover (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (h9 : ∃ (I : Type u) (Yᵢ : I → Subfunctor Y), IsZariskiCover B S hS I Yᵢ ∧
      ∀ i, ∃ (J : Type u) (Xᵢⱼ : J → Subfunctor ((Yᵢ i).preimage f).toFunctor),
        IsZariskiCover B S hS J Xᵢⱼ ∧
          ∀ j, IsLocallyOfFiniteType B S hS ((Xᵢⱼ j).ι ≫ (Yᵢ i).fromPreimage f))
    (x : points B S hS X) : IsFiniteTypeAt B S hS f x := by
  obtain ⟨I, Yᵢ, hYcover, hYdata⟩ := h9
  obtain ⟨i, zY, hzY⟩ := exists_pointsMap_eq_of_isZariskiCover B S hS hY hYcover
    (pointsMap B S hS X f x)
  have hPopen : IsOpenSubspace B S hS ((Yᵢ i).preimage f) :=
    isOpenSubspace_preimage B S hS f (Yᵢ i) hY hX (hYcover.1 i)
  obtain ⟨zP, rfl⟩ := mem_range_pointsMap_preimage B S hS f (Yᵢ i) hY hX (hYcover.1 i) x zY hzY
  obtain ⟨J, Xᵢⱼ, hXcover, hXdata⟩ := hYdata i
  obtain ⟨j, zX, rfl⟩ := exists_pointsMap_eq_of_isZariskiCover B S hS hPopen.1 hXcover zP
  have _ : Mono ((Xᵢⱼ j).ι ≫ ((Yᵢ i).preimage f).ι) := mono_comp _ _
  rw [← Function.comp_apply (f := pointsMap B S hS _ _), ← pointsMap_comp]
  refine isFiniteTypeAt_pointsMap_of_isOpenImmersion B S hS (hXcover.1 j).1 hY f _
    (MorphismProperty.comp_mem _ _ _ (hXcover.1 j).2 hPopen.2) ?_ zX
  rw [Category.assoc, ← Subfunctor.fromPreimage_ι (Yᵢ i) f, ← Category.assoc]
  exact isLocallyOfFiniteType_comp B S hS (hXcover.1 j).1 (hYcover.1 i).1 hY _ _ (hXdata j)
    (isLocallyOfFiniteType_ι_of_isOpenSubspace B S hS hY (hYcover.1 i))

/-- If `f : X ⟶ Y` is locally of finite type, then so is its base change to some surjective étale
chart of `Y`. -/
theorem exists_targetAtlas_isLocallyOfFiniteType (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (hf : IsLocallyOfFiniteType B S hS f) :
    ∃ (V : BigFppfOver B S hS) (g : yoneda.obj V ⟶ Y), IsSurjective B S hS g ∧
      IsEtale B S hS g ∧ IsLocallyOfFiniteType B S hS (pullback.fst g f) := by
  obtain ⟨V, g, hgSurj, hgEtale⟩ := hY.exists_atlas
  exact ⟨V, g, (presheafSurjective_iff_isSurjective_yoneda B S hS Y hY V g).1 hgSurj,
    isEtale_of_presheaf_etale B S hS hgEtale,
    isLocallyOfFiniteType_pullback_fst B S hS hX hY
      (isAlgebraicSpace_yoneda B S hS V) f g hf⟩

/-- If `f : X ⟶ Y` is locally of finite type, then so is its composite with some surjective étale
chart of `X`. -/
theorem exists_sourceAtlas_isLocallyOfFiniteType (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (hf : IsLocallyOfFiniteType B S hS f) :
    ∃ (U : BigFppfOver B S hS) (g : yoneda.obj U ⟶ X), IsSurjective B S hS g ∧
      IsEtale B S hS g ∧ IsLocallyOfFiniteType B S hS (g ≫ f) := by
  obtain ⟨U, g, hgSurj, hgEtale⟩ := hX.exists_atlas
  have hgE : IsEtale B S hS g := isEtale_of_presheaf_etale B S hS hgEtale
  exact ⟨U, g, (presheafSurjective_iff_isSurjective_yoneda B S hS X hX U g).1 hgSurj, hgE,
    isLocallyOfFiniteType_comp B S hS (isAlgebraicSpace_yoneda B S hS U) hX hY g f
      (isLocallyOfFiniteType_of_isEtale B S hS hX hgE) hf⟩

/-- If the base change of `f` to a surjective étale chart of the target is locally of finite type,
then `f` has an étale chart, surjective on source and target, whose chart morphism is locally of
finite type. -/
theorem holdsOnSurjectiveEtaleChart_of_targetAtlas (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (V : BigFppfOver B S hS) (g : yoneda.obj V ⟶ Y)
    (hgSurj : IsSurjective B S hS g) (hgEtale : IsEtale B S hS g)
    (hproj : IsLocallyOfFiniteType B S hS (pullback.fst g f)) :
    HoldsOnSurjectiveEtaleChart B S hS
      (@AlgebraicGeometry.LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) f := by
  have hValg := isAlgebraicSpace_yoneda B S hS V
  have hPalg : IsAlgebraicSpace B S hS (Limits.pullback g f) :=
    isAlgebraicSpace_pullback B S hS g f hValg hX hY
  have hpb := AlgebraicSpaces.isPullback_fiberProduct B S hS
    (ObjectProperty.homMk g : (⟨yoneda.obj V, hValg⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Y, hY⟩)
    (ObjectProperty.homMk f : (⟨X, hX⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Y, hY⟩)
  have hqEtale : IsEtale B S hS (pullback.snd g f) :=
    isEtale_of_isPullback B S hS _ _ _ _ hpb hgEtale
  have hqSurj : IsSurjective B S hS (pullback.snd g f) :=
    isSurjective_of_isPullback B S hS hpb hgSurj
  obtain ⟨U, a, haSurj, haEtale⟩ := hPalg.exists_atlas
  set α : U ⟶ V := yoneda.preimage (a ≫ pullback.fst g f) with hαdef
  have hα : yoneda.map α = a ≫ pullback.fst g f := yoneda.map_preimage _
  have htop : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map α) :=
    hproj U V a (𝟙 (yoneda.obj V)) α haEtale (presheaf_etale_id B S hS V)
      (by rw [Category.comp_id, hα])
  have hmul := isMultiplicative_presheaf_etale B S hS
  have haIsEtale : IsEtale B S hS a := isEtale_of_presheaf_etale B S hS haEtale
  have haIsSurj : IsSurjective B S hS a :=
    (presheafSurjective_iff_isSurjective_yoneda B S hS (Limits.pullback g f) hPalg U a).1 haSurj
  refine ⟨U, V, a ≫ pullback.snd g f, g, α,
    presheaf_etale_of_isEtale B S hS (isEtale_comp B S hS haIsEtale hqEtale),
    presheaf_etale_of_isEtale B S hS hgEtale,
    (presheafSurjective_iff_isSurjective_yoneda B S hS X hX U
      (a ≫ pullback.snd g f)).2 (isSurjective_comp B S hS haIsSurj hqSurj), ?_, htop⟩
  rw [hα, Category.assoc, Category.assoc, pullback.condition]

/-- If the composite of `f` with a surjective étale chart of the source is locally of finite type,
then `f` has a surjective étale chart whose chart morphism is locally of finite type. -/
theorem holdsOnSurjectiveEtaleChart_of_sourceAtlas (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (U₀ : BigFppfOver B S hS) (φ : yoneda.obj U₀ ⟶ X)
    (hφSurj : IsSurjective B S hS φ) (hφEtale : IsEtale B S hS φ)
    (hcomp : IsLocallyOfFiniteType B S hS (φ ≫ f)) :
    HoldsOnSurjectiveEtaleChart B S hS
      (@AlgebraicGeometry.LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) f := by
  have hU₀ := isAlgebraicSpace_yoneda B S hS U₀
  obtain ⟨V, b, hbSurj, hbEtale⟩ := hY.exists_atlas
  have hproj := isLocallyOfFiniteType_pullback_fst B S hS hU₀ hY
    (isAlgebraicSpace_yoneda B S hS V) (φ ≫ f) b hcomp
  obtain ⟨U, V', a, b', α, haE, hb'E, haS, hcomm, htop⟩ :=
    holdsOnSurjectiveEtaleChart_of_targetAtlas B S hS hU₀ hY (φ ≫ f) V b
      ((presheafSurjective_iff_isSurjective_yoneda B S hS Y hY V b).1 hbSurj)
      (isEtale_of_presheaf_etale B S hS hbEtale) hproj
  have hmul := isMultiplicative_presheaf_etale B S hS
  have haIsEtale : IsEtale B S hS a := isEtale_of_presheaf_etale B S hS haE
  have haIsSurj : IsSurjective B S hS a :=
    (presheafSurjective_iff_isSurjective_yoneda B S hS (yoneda.obj U₀) hU₀ U a).1 haS
  refine ⟨U, V', a ≫ φ, b', α,
    presheaf_etale_of_isEtale B S hS (isEtale_comp B S hS haIsEtale hφEtale), hb'E,
    (presheafSurjective_iff_isSurjective_yoneda B S hS X hX U (a ≫ φ)).2
      (isSurjective_comp B S hS haIsSurj hφSurj), ?_, htop⟩
  exact hcomm.trans (Category.assoc _ _ _).symm

/-- Let `f : X ⟶ Y` be a morphism of algebraic spaces. The following are equivalent: `f` is locally
of finite type; it is of finite type at every point; its base changes to all schemes are locally of
finite type; those to all affine schemes are; that to some surjective étale chart of `Y` is; its
composite with some surjective étale chart of `X` is; the chart morphism of every étale chart square
is; that of some square with surjective source chart is; and `f` is so on Zariski coverings of `Y`
and of the inverse images of its members. -/
@[stacks 040Y "all nine conditions (1)–(9) equivalent"]
theorem isLocallyOfFiniteType_tfae (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) :
    List.TFAE
      [IsLocallyOfFiniteType B S hS f,
       (∀ x : points B S hS X, IsFiniteTypeAt B S hS f x),
       (∀ (Z : BigFppfOver B S hS) (g : yoneda.obj Z ⟶ Y),
          IsLocallyOfFiniteType B S hS (pullback.fst g f)),
       (∀ (Z : BigFppfOver B S hS) (g : yoneda.obj Z ⟶ Y),
          IsAffine ((BigFppfOver.toScheme B S hS).obj Z) →
            IsLocallyOfFiniteType B S hS (pullback.fst g f)),
       (∃ (V : BigFppfOver B S hS) (g : yoneda.obj V ⟶ Y), IsSurjective B S hS g ∧
          IsEtale B S hS g ∧ IsLocallyOfFiniteType B S hS (pullback.fst g f)),
       (∃ (U : BigFppfOver B S hS) (g : yoneda.obj U ⟶ X), IsSurjective B S hS g ∧
          IsEtale B S hS g ∧ IsLocallyOfFiniteType B S hS (g ≫ f)),
       HoldsOnEveryEtaleChart B S hS
         (@AlgebraicGeometry.LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) f,
       HoldsOnSurjectiveEtaleChart B S hS
         (@AlgebraicGeometry.LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) f,
       (∃ (I : Type u) (Yᵢ : I → Subfunctor Y), IsZariskiCover B S hS I Yᵢ ∧
          ∀ i, ∃ (J : Type u) (Xᵢⱼ : J → Subfunctor ((Yᵢ i).preimage f).toFunctor),
            IsZariskiCover B S hS J Xᵢⱼ ∧
              ∀ j, IsLocallyOfFiniteType B S hS
                ((Xᵢⱼ j).ι ≫ (Yᵢ i).fromPreimage f))] := by
  tfae_have 1 ↔ 7 := Iff.rfl
  tfae_have 7 ↔ 8 := holdsOnEveryEtaleChart_iff_surjectiveChart B S hS
    (@AlgebraicGeometry.LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u})
    LocallyOfFiniteType.isEtaleLocalOnSourceAndTarget hX hY f
  tfae_have 1 → 2 := isFiniteTypeAt_of_isLocallyOfFiniteType B S hS hX hY f
  tfae_have 2 → 1 := isLocallyOfFiniteType_of_isFiniteTypeAt B S hS hX f
  tfae_have 1 → 3 := fun hf Z g ↦ isLocallyOfFiniteType_pullback_fst B S hS hX hY
    (isAlgebraicSpace_yoneda B S hS Z) f g hf
  tfae_have 3 → 1 := isLocallyOfFiniteType_of_pullback_fst B S hS hX hY f
  tfae_have 3 → 4 := fun h Z g _ ↦ h Z g
  tfae_have 4 → 1 := isLocallyOfFiniteType_of_pullback_fst_of_isAffine B S hS hX hY f
  tfae_have 1 → 5 := exists_targetAtlas_isLocallyOfFiniteType B S hS hX hY f
  tfae_have 5 → 8 := fun h ↦ by
    obtain ⟨V, g, hs, he, hp⟩ := h
    exact holdsOnSurjectiveEtaleChart_of_targetAtlas B S hS hX hY f V g hs he hp
  tfae_have 1 → 6 := exists_sourceAtlas_isLocallyOfFiniteType B S hS hX hY f
  tfae_have 6 → 8 := fun h ↦ by
    obtain ⟨U, φ, hs, he, hp⟩ := h
    exact holdsOnSurjectiveEtaleChart_of_sourceAtlas B S hS hX hY f U φ hs he hp
  tfae_have 1 → 9 := exists_zariskiCover_isLocallyOfFiniteType B S hS hX hY f
  tfae_have 9 → 2 := isFiniteTypeAt_of_zariskiCover B S hS hX hY f
  tfae_finish

end AlgebraicGeometry.Space

end
