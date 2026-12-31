/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasiAffineRepresentable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfae
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas
public import SchemeTheory.MorphismsOfSchemes.Affine.QuasiAffineStability
public import SchemeTheory.TopologiesOnSchemes.Spaces.Coproduct

/-!
# Representable quasi-affine morphisms of algebraic spaces

## Main results

* `AlgebraicGeometry.isQuasiAffineHom_respectsIso`: quasi-affine morphisms of schemes are stable
  under isomorphisms.
* `AlgebraicGeometry.Space.isQuasiAffine_preimage_of_isQuasiAffineHom`: on a represented base change
  of a quasi-affine morphism, the preimages of affine opens are quasi-affine.
* `AlgebraicGeometry.Space.presheaf_isQuasiAffineHom_iff`: the represented base changes of a
  representable morphism are quasi-affine if and only if the morphism is.
* `AlgebraicGeometry.Space.presheaf_isQuasiAffineHom_of_surjectiveEtaleChart`: a morphism is
  representable with quasi-affine represented base changes if it is over a surjective étale chart of
  the target and quasi-affine morphisms satisfy effective descent.

## References

* [Stacks Project, Tag 01SK](https://stacks.math.columbia.edu/tag/01SK)
* [Stacks Project, Tag 03WM](https://stacks.math.columbia.edu/tag/03WM)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Quasi-affine morphisms of schemes are stable under isomorphisms of source and target. -/
theorem isQuasiAffineHom_respectsIso :
    MorphismProperty.RespectsIso (@IsQuasiAffineHom.{u} : MorphismProperty Scheme.{u}) := by
  refine MorphismProperty.RespectsIso.mk _ (fun e f hf ↦ ⟨fun U hU ↦ ?_⟩)
    (fun e f hf ↦ ⟨fun U hU ↦ ?_⟩)
  · have : Scheme.IsQuasiAffine (f ⁻¹ᵁ U) := hf.isQuasiAffine_preimage U hU
    rw [Scheme.Hom.comp_preimage]
    exact Scheme.IsQuasiAffine.of_isAffineHom (e.hom ∣_ (f ⁻¹ᵁ U))
  · have : IsAffine U.toScheme := hU
    have hU' : IsAffineOpen (e.hom ⁻¹ᵁ U) := IsAffine.of_isIso (e.hom ∣_ U)
    rw [Scheme.Hom.comp_preimage]
    exact hf.isQuasiAffine_preimage _ hU'

namespace Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- If the open immersion `j : A ⟶ Y` has image `U` and `X ×_Y A` is quasi-affine, then the preimage
of `U` in `X` is quasi-affine. -/
private theorem isQuasiAffine_preimage_of_pullback {X Y A : Scheme.{u}} (s : X ⟶ Y) (j : A ⟶ Y)
    [_root_.AlgebraicGeometry.IsOpenImmersion j] (U : Y.Opens) (hj : Set.range j = U)
    [Scheme.IsQuasiAffine (Limits.pullback s j)] : Scheme.IsQuasiAffine (s ⁻¹ᵁ U) := by
  have hU : j.opensRange = U := TopologicalSpace.Opens.ext hj
  have hrange : Set.range (Limits.pullback.fst s j) = Set.range (s ⁻¹ᵁ U).ι := by
    rw [IsOpenImmersion.range_pullbackFst, hU, Scheme.Opens.range_ι]
  exact Scheme.IsQuasiAffine.of_isAffineHom (IsOpenImmersion.isoOfRangeEq _ _ hrange).inv

/-- Let `b ⟶ a` represent the base change of a quasi-affine morphism of algebraic spaces. The
preimage in `b` of an affine open of `a` is quasi-affine. -/
theorem isQuasiAffine_preimage_of_isQuasiAffineHom
    {f : X ⟶ Y} (hf : IsQuasiAffineHom B S hS f)
    {a b : BigFppfOver B S hS} {g : yoneda.obj a ⟶ Y} {fst : yoneda.obj b ⟶ X}
    {snd : b ⟶ a} (BC : IsPullback fst (yoneda.map snd) f g)
    (U : ((BigFppfOver.toScheme B S hS).obj a).Opens) (hU : IsAffineOpen U) :
    Scheme.IsQuasiAffine (((BigFppfOver.toScheme B S hS).map snd) ⁻¹ᵁ U) := by
  obtain ⟨a₀, j, hj, hjrange, -⟩ := exists_restrict_bigFppfOver a U
  have : _root_.AlgebraicGeometry.IsOpenImmersion
    ((BigFppfOver.toScheme B S hS).map j) := hj
  have : IsAffine U.toScheme := hU
  let e₁ : (BigFppfOver.toScheme B S hS).obj a₀ ≅ U.toScheme :=
    IsOpenImmersion.isoOfRangeEq ((BigFppfOver.toScheme B S hS).map j) U.ι
      (by rw [hjrange, U.range_ι])
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj a₀) := IsAffine.of_isIso e₁.hom
  obtain ⟨W, hWqa, ⟨e₂⟩⟩ := hf ⟨a₀, inferInstance⟩ (yoneda.map j ≫ g)
  have sqW : IsPullback (e₂.hom ≫ pullback.snd (yoneda.map j ≫ g) f)
      (e₂.hom ≫ pullback.fst (yoneda.map j ≫ g) f) f (yoneda.map j ≫ g) :=
    (IsPullback.of_iso_pullback ⟨by simp [pullback.condition]⟩ e₂ rfl rfl).flip
  let e₃ : yoneda.obj W ≅ yoneda.obj (Limits.pullback snd j) :=
    (IsPullback.of_right' sqW BC).isoIsPullback _ _
      ((IsPullback.of_hasPullback snd j).map yoneda)
  let e₄ : (BigFppfOver.toScheme B S hS).obj W ≅
      Limits.pullback ((BigFppfOver.toScheme B S hS).map snd)
        ((BigFppfOver.toScheme B S hS).map j) :=
    ((BigFppfOver.toScheme B S hS).mapIso (yoneda.preimageIso e₃)).trans
      (PreservesPullback.iso (BigFppfOver.toScheme B S hS) snd j)
  have : Scheme.IsQuasiAffine (Limits.pullback ((BigFppfOver.toScheme B S hS).map snd)
      ((BigFppfOver.toScheme B S hS).map j)) := by
    have := hWqa
    exact Scheme.IsQuasiAffine.of_isAffineHom e₄.inv
  exact isQuasiAffine_preimage_of_pullback _ ((BigFppfOver.toScheme B S hS).map j) U hjrange

/-- **Stacks 03WM, (2) ⟹ (1), for a representable morphism.** The represented base changes of a
representable quasi-affine morphism are quasi-affine. -/
theorem presheaf_of_isQuasiAffineHom {f : X ⟶ Y}
    (hrep : yoneda.relativelyRepresentable f) (hf : IsQuasiAffineHom B S hS f) :
    (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsQuasiAffineHom.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f :=
  ⟨hrep, fun _ _ _ _ _ BC ↦
    ⟨fun U hU ↦ isQuasiAffine_preimage_of_isQuasiAffineHom hf BC U hU⟩⟩

/-- A morphism is representable with quasi-affine represented base changes if and only if it is
representable and quasi-affine. -/
theorem presheaf_isQuasiAffineHom_iff {f : X ⟶ Y} :
    (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsQuasiAffineHom.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f ↔
      yoneda.relativelyRepresentable f ∧ IsQuasiAffineHom B S hS f :=
  ⟨fun h ↦ ⟨h.rep, isQuasiAffineHom_of_presheaf h⟩,
    fun h ↦ presheaf_of_isQuasiAffineHom h.1 h.2⟩

/-- **Stacks 03WM, (3) ⟹ (1).** Suppose that quasi-affine morphisms of schemes satisfy effective
descent along surjective étale morphisms. If the base change of `f` to a surjective étale chart `V`
of its target is an object of the site that is quasi-affine over `V`, then `f` is representable with
quasi-affine represented base changes. -/
theorem presheaf_isQuasiAffineHom_of_surjectiveEtaleChart
    (hdesc : IsEffectiveDescentAlongSurjectiveEtale B S hS
      (@_root_.AlgebraicGeometry.IsQuasiAffineHom.{u} : MorphismProperty Scheme.{u}))
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) {f : X ⟶ Y}
    {V W : BigFppfOver B S hS} {g : yoneda.obj V ⟶ Y} (e : yoneda.obj W ≅ pullback g f)
    (hs : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) g)
    (he : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) g)
    (hq : _root_.AlgebraicGeometry.IsQuasiAffineHom
      ((BigFppfOver.toScheme B S hS).map
        (yoneda.preimage (e.hom ≫ pullback.fst g f)))) :
    (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsQuasiAffineHom.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f := by
  have := isQuasiAffineHom_respectsIso.{u}
  set q := yoneda.preimage (e.hom ≫ pullback.fst g f) with hqdef
  have hmapq : yoneda.map q = e.hom ≫ pullback.fst g f := by
    rw [hqdef, Functor.map_preimage]
  have hyq : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsQuasiAffineHom.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (yoneda.map q) :=
    (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ q).2 hq
  have hfac : pullback.snd f g = ((pullbackSymmetry f g).hom ≫ e.inv) ≫ yoneda.map q := by
    rw [hmapq, Category.assoc, Iso.inv_hom_id_assoc, pullbackSymmetry_hom_comp_fst]
  have hV : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsQuasiAffineHom.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f g) := by
    rw [hfac]
    exact MorphismProperty.RespectsIso.precomp _ _ _ hyq
  exact presheaf_of_surjectiveEtaleChart hdesc hX.isSheaf hY.isSheaf hs he hV

end Space

end AlgebraicGeometry

end
