/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ZariskiMainTheoremQuasiFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Normalization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteMorphismSeparated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.NormalizationQuasiFiniteLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteSeparatedRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EmptyOpenSubspace

/-!
# The normalization of the target in a quasi-finite separated morphism

Let `f : X ⟶ Y` be a quasi-finite and separated morphism of algebraic spaces and `X ⟶ Y' ⟶ Y` the
normalization of `Y` in `X`.

## Main results

* `NormalizationIn.isIntegralHom_fromNorm_of_isQuasiFinite_isSeparated`: `Y' ⟶ Y` is integral.
* `NormalizationIn.isOpenImmersion_toNorm_of_isQuasiFinite_isSeparated`,
  `NormalizationIn.isQuasiCompact_toNorm_of_isQuasiFinite_isSeparated`: `X ⟶ Y'` is a
  quasi-compact open immersion.
* `isQuasiAffineHom_of_isQuasiFinite_isSeparated`: `f` is quasi-affine.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 0ABS, 082J
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}

attribute [local instance] pointTopology

/-- The quasi-finite locus of a locally quasi-finite morphism is the whole source. -/
private theorem quasiFiniteLocusSubspace_eq_top (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hf : IsLocallyQuasiFinite B S hS f) :
    quasiFiniteLocusSubspace B S hS f = ⊤ :=
  (congrArg (openSubspaceOfPoints B S hS X) (Set.eq_univ_of_forall
    ((isLocallyQuasiFinite_iff_forall_isQuasiFiniteAt B S hS hX hY f).1 hf))).trans
    (openSubspaceOfPoints_univ B S hS X)

/-- An integral morphism of schemes is integral as a morphism of the presheaves that they represent.
-/
theorem relative_isIntegralHom_yoneda_map {W' W : BigFppfOver B S hS} (q : W' ⟶ W)
    (hq : _root_.AlgebraicGeometry.IsIntegralHom ((BigFppfOver.toScheme B S hS).map q)) :
    (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsIntegralHom.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).relative yoneda (yoneda.map q) :=
  have : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsIntegralHom.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).IsStableUnderBaseChange :=
    ⟨fun hsq hb ↦ MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @_root_.AlgebraicGeometry.IsIntegralHom) (hsq.map (BigFppfOver.toScheme B S hS)) hb⟩
  MorphismProperty.relative_map hq

namespace NormalizationIn

variable (N : NormalizationIn B S hS f)

/-- Let `f : X ⟶ Y` be representable, quasi-compact and quasi-separated.  The normalization of `Y`
in `X` is integral over `Y`. -/
theorem isIntegralHom_fromNorm_of_isQuasiCompact_isQuasiSeparated
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hrep : yoneda.relativelyRepresentable f)
    (hqc : IsQuasiCompact B S hS f) (hqs : IsQuasiSeparated B S hS f) :
    IsIntegralHom B S hS N.fromNorm := by
  obtain ⟨W, w, hws, hwe⟩ := hY.exists_atlas
  have sq : IsPullback (hrep.fst w) (yoneda.map (hrep.snd w)) f w := hrep.isPullback w
  have : QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd w)) :=
    ((presheaf_quasiCompact_iff_isQuasiCompact B S hS hrep).2 hqc).property w _ _ sq
  have : QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd w)) :=
    ((isQuasiSeparated_iff_presheaf B S hS f hX hY hrep).1 hqs).property w _ _ sq
  obtain ⟨W', q, b, r, e, hbq, -, -, heq⟩ :=
    N.chart W (hrep.pullback w) w (hrep.snd w) (hrep.fst w) hwe sq
  have hq : _root_.AlgebraicGeometry.IsIntegralHom ((BigFppfOver.toScheme B S hS).map q) := by
    rw [← heq]
    infer_instance
  have hrel : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsIntegralHom.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd N.fromNorm w) := by
    rw [← hbq.isoPullback_inv_snd]
    exact MorphismProperty.RespectsIso.precomp _ _ _ (relative_isIntegralHom_yoneda_map q hq)
  have hW := isAlgebraicSpace_yoneda B S hS W
  exact (isIntegralHom_iff_etaleChart B S hS N.fromNorm N.isAlgebraicSpace hY).2
    ⟨W, w, hws, hwe, (isIntegralHom_iff_representable B S hS _
      (isAlgebraicSpace_pullback B S hS N.fromNorm w N.isAlgebraicSpace hW hY) hW).2
        ⟨hrel.1, hrel⟩⟩

/-- Let `f : X ⟶ Y` be quasi-finite and separated.  The normalization of `Y` in `X` is integral over
`Y`. -/
@[stacks 082J "the normalization morphism is integral"]
theorem isIntegralHom_fromNorm_of_isQuasiFinite_isSeparated
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hqf : IsQuasiFinite B S hS f) (hsep : IsSeparated B S hS f) :
    IsIntegralHom B S hS N.fromNorm :=
  N.isIntegralHom_fromNorm_of_isQuasiCompact_isQuasiSeparated hX hY
    (relativelyRepresentable_of_isLocallyQuasiFinite_isSeparated B S hS f hX hY hqf.1 hsep)
    hqf.2 (isQuasiSeparated_of_isSeparated B S hS hsep)

/-- Let `f : X ⟶ Y` be quasi-finite and separated.  The morphism from `X` to the normalization of
`Y` in `X` is an open immersion. -/
@[stacks 082J "the canonical morphism to the normalization is an open immersion"]
theorem isOpenImmersion_toNorm_of_isQuasiFinite_isSeparated
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hqf : IsQuasiFinite B S hS f) (hsep : IsSeparated B S hS f) :
    IsOpenImmersion B S hS N.toNorm := by
  have hrep :=
    relativelyRepresentable_of_isLocallyQuasiFinite_isSeparated B S hS f hX hY hqf.1 hsep
  have hft : IsLocallyOfFiniteType B S hS f :=
    fun U V a b h ha hb hcomm ↦ (hqf.1 U V a b h ha hb hcomm).1
  have : IsIso (N.quasiFiniteImage.preimage N.toNorm).ι :=
    (Subfunctor.eq_top_iff_isIso _).1 <| by
      rw [N.preimage_quasiFiniteImage_eq hX hY hrep hft hqf.2 hsep,
        quasiFiniteLocusSubspace_eq_top hX hY hqf.1]
  have := N.isIso_fromPreimage_quasiFiniteImage hX hY hrep hft hqf.2 hsep
  have h : N.toNorm = inv (N.quasiFiniteImage.preimage N.toNorm).ι ≫
      N.quasiFiniteImage.fromPreimage N.toNorm ≫ N.quasiFiniteImage.ι := by
    rw [Subfunctor.fromPreimage_ι, IsIso.inv_hom_id_assoc]
  rw [h]
  exact isOpenImmersion_comp B S hS _ _ (isOpenImmersion_of_isIso B S hS _)
    (isOpenImmersion_comp B S hS _ _ (isOpenImmersion_of_isIso B S hS _)
      (N.isOpenSubspace_quasiFiniteImage hX hY hrep hft hqf.2 hsep).2)

/-- Let `f : X ⟶ Y` be quasi-finite and separated.  The morphism from `X` to the normalization of
`Y` in `X` is quasi-compact. -/
@[stacks 082J "the canonical morphism to the normalization is quasi-compact"]
theorem isQuasiCompact_toNorm_of_isQuasiFinite_isSeparated
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hqf : IsQuasiFinite B S hS f) (hsep : IsSeparated B S hS f) :
    IsQuasiCompact B S hS N.toNorm :=
  isQuasiCompact_of_comp_of_isQuasiSeparated B S hS N.toNorm N.fromNorm hX hY (N.fac.symm ▸ hqf.2)
    (isQuasiSeparated_of_isSeparated B S hS
      (isSeparated_of_isIntegralHom B S hS N.fromNorm N.isAlgebraicSpace hY
        (N.isIntegralHom_fromNorm_of_isQuasiFinite_isSeparated hX hY hqf hsep)))

end NormalizationIn

/-- A quasi-finite and separated morphism of algebraic spaces is quasi-affine. -/
@[stacks 082J "a quasi-finite separated morphism is quasi-affine"]
theorem isQuasiAffineHom_of_isQuasiFinite_isSeparated
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hqf : IsQuasiFinite B S hS f) (hsep : IsSeparated B S hS f) :
    IsQuasiAffineHom B S hS f := by
  have hrep :=
    relativelyRepresentable_of_isLocallyQuasiFinite_isSeparated B S hS f hX hY hqf.1 hsep
  refine isQuasiAffineHom_of_presheaf ⟨hrep, fun _ _ g fst snd sq ↦ ?_⟩
  obtain ⟨_, _⟩ := (isLocallyQuasiFinite_yoneda_map_iff B S hS snd).1
    (IsLocallyQuasiFinite.of_isPullback B S hS sq.flip hX hY hqf.1)
  have : _root_.AlgebraicGeometry.IsSeparated ((BigFppfOver.toScheme B S hS).map snd) :=
    ((isSeparated_iff_presheaf B S hS f hX hY hrep).1 hsep).property g fst snd sq
  have : _root_.AlgebraicGeometry.QuasiCompact ((BigFppfOver.toScheme B S hS).map snd) :=
    ((presheaf_quasiCompact_iff_isQuasiCompact B S hS hrep).2 hqf.2).property g fst snd sq
  exact _root_.AlgebraicGeometry.isQuasiAffineHom_of_locallyQuasiFinite _

end AlgebraicGeometry.Space
