/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NormalizationQuasiFiniteLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import SchemeTheory.Schemes.FactorizationCriterion
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import SchemeTheory.MorphismsOfSchemes.SheafifyStalk.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.BaseChange
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.AffineSpaceImmersion
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic
public import SchemeTheory.Divisors.QuasicoherentExtension.Basic
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.Descent.EtaleLocal.UnramifiedLocalAtSource
public import Preliminaries.SheavesOnSpaces.ModulePullbackPseudofunctor.Basic
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.PushforwardAlgStruct
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicBaseChange
public import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.OpenImmersionEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocusOnCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedCriteria
public import SchemeTheory.Schemes.PreimageComp

/-!
# Zariski's main theorem for a representable morphism of algebraic spaces

Let $f \colon X \to Y$ be a representable, separated morphism of finite type of algebraic spaces,
and let $Y'$ be the normalization of `Y` in `X`.  The quasi-finite locus of `f` is the inverse image
of an open subspace of $Y'$, and it maps isomorphically to it.

## Main definitions

* `AlgebraicGeometry.Space.NormalizationIn`: the normalization of `Y` in `X`, with the factorization
  of `f`.
* `AlgebraicGeometry.Space.NormalizationIn.quasiFiniteImage`: the image of the quasi-finite locus in
  the normalization.

## Main results

* `AlgebraicGeometry.Space.NormalizationIn.isOpenSubspace_quasiFiniteImage`,
  `AlgebraicGeometry.Space.NormalizationIn.isIso_fromPreimage_quasiFiniteImage`,
  `AlgebraicGeometry.Space.NormalizationIn.preimage_quasiFiniteImage_eq`: Zariski's main theorem.

## References

* [Stacks Project, Tag 03GW](https://stacks.math.columbia.edu/tag/03GW)
* [Stacks Project, Tag 0ABP](https://stacks.math.columbia.edu/tag/0ABP)
* [Stacks Project, Tag 0ABR](https://stacks.math.columbia.edu/tag/0ABR)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### Schemes -/

/-- The range of a composite of morphisms of schemes. -/
private theorem range_comp_base {A C D : Scheme.{u}} (g : A ⟶ C) (h : C ⟶ D) :
    Set.range (g ≫ h).base = h.base '' Set.range g.base := by
  ext t
  simp only [Set.mem_range, Set.mem_image]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨g s, ⟨s, rfl⟩, Scheme.Hom.comp_apply g h s⟩
  · rintro ⟨y, ⟨s, rfl⟩, rfl⟩
    exact ⟨s, (Scheme.Hom.comp_apply g h s).symm⟩

/-- Composition with a surjection to the source does not change the range. -/
private theorem range_comp_base_of_surjective {A C D : Scheme.{u}} (g : A ⟶ C) (h : C ⟶ D)
    (hg : Function.Surjective g.base) : Set.range (g ≫ h).base = Set.range h.base := by
  rw [range_comp_base, hg.range_eq, Set.image_univ]

/-- For a separated morphism of finite type, the inverse image of the image of the quasi-finite
locus in the relative normalization is the quasi-finite locus [Stacks Project, Tag 03GW]. -/
theorem preimage_range_quasiFiniteLocus_comp_toNormalization {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] [IsSeparated f] [QuasiCompact f] :
    f.toNormalization.base ⁻¹' Set.range (f.quasiFiniteLocus.ι ≫ f.toNormalization).base =
      (f.quasiFiniteLocus : Set X) := by
  obtain ⟨U, hiso, he⟩ := Scheme.Hom.exists_isIso_morphismRestrict_toNormalization f
  have hsurj : Function.Surjective (f.toNormalization ∣_ U).base := Surjective.surj
  have hpre : f.toNormalization.base ⁻¹' (U : Set _) = (f.quasiFiniteLocus : Set X) := he
  have hrange : Set.range (f.quasiFiniteLocus.ι ≫ f.toNormalization).base = (U : Set _) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      rw [Scheme.Hom.comp_apply]
      exact (Set.ext_iff.1 hpre (f.quasiFiniteLocus.ι x)).2 x.2
    · intro hy
      obtain ⟨z, hz⟩ := hsurj ⟨y, hy⟩
      have hzmem : ((f.toNormalization ⁻¹ᵁ U).ι z : X) ∈ (f.quasiFiniteLocus : Set X) := by
        rw [← hpre]
        exact z.2
      have h2 : U.ι ((f.toNormalization ∣_ U) z) =
          f.toNormalization ((f.toNormalization ⁻¹ᵁ U).ι z) := by
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, morphismRestrict_ι]
      rw [hz] at h2
      exact ⟨(⟨((f.toNormalization ⁻¹ᵁ U).ι z : X), hzmem⟩ :
        ((f.quasiFiniteLocus : Set X) : Type u)), h2.symm⟩
  rw [hrange, hpre]

section ChartComparison

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] [IsSeparated f] [QuasiCompact f]
    {Q : Scheme.{u}} (j : Q ⟶ X) [IsOpenImmersion j]
    (hj : Set.range j.base = (f.quasiFiniteLocus : Set X))
    (ρ : X ⟶ Z) (e : Z ≅ f.normalization) (hρ : ρ ≫ e.hom = f.toNormalization)

include hj hρ

/-- An open immersion with image the quasi-finite locus, followed by the morphism to the
normalization, is the inclusion of the quasi-finite locus followed by this morphism, up to
isomorphisms. -/
private theorem comp_eq_isoOfRangeEq_comp :
    j ≫ ρ = (IsOpenImmersion.isoOfRangeEq j f.quasiFiniteLocus.ι
        (hj.trans (Scheme.Opens.range_ι _).symm)).hom ≫
      (f.quasiFiniteLocus.ι ≫ f.toNormalization) ≫ e.inv := by
  have hcalc : j ≫ ρ = ((IsOpenImmersion.isoOfRangeEq j f.quasiFiniteLocus.ι
      (hj.trans (Scheme.Opens.range_ι _).symm)).hom ≫ f.quasiFiniteLocus.ι) ≫
      (f.toNormalization ≫ e.inv) := by
    rw [IsOpenImmersion.isoOfRangeEq_hom_fac, (Iso.eq_comp_inv e).2 hρ]
  rw [hcalc]
  simp

/-- An open immersion with image the quasi-finite locus, followed by the morphism to the
normalization, is an open immersion. -/
theorem isOpenImmersion_comp_of_range_eq_quasiFiniteLocus : IsOpenImmersion (j ≫ ρ) := by
  rw [comp_eq_isoOfRangeEq_comp f j hj ρ e hρ]
  infer_instance

/-- The inverse image of the image of the quasi-finite locus in the normalization is the
quasi-finite locus, also for a normalization given up to isomorphism. -/
theorem preimage_range_comp_eq_quasiFiniteLocus :
    ρ.base ⁻¹' Set.range (j ≫ ρ).base = (f.quasiFiniteLocus : Set X) := by
  rw [comp_eq_isoOfRangeEq_comp f j hj ρ e hρ,
    range_comp_base_of_surjective _ _ Surjective.surj, range_comp_base, (Iso.eq_comp_inv e).2 hρ,
    preimage_comp_base, Set.preimage_image_eq _ (Scheme.Hom.injective e.inv),
    preimage_range_quasiFiniteLocus_comp_toNormalization f]

end ChartComparison

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The quasi-finite locus of `f` pulls back to the quasi-finite locus of the base change of `f` to
a scheme. -/
theorem preimage_quasiFiniteLocusSubspace_eq_of_isPullback
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hft : IsLocallyOfFiniteType B S hS f) {W XW : BigFppfOver B S hS}
    {w : yoneda.obj W ⟶ Y} {p : XW ⟶ W} {a : yoneda.obj XW ⟶ X}
    (hsq : IsPullback a (yoneda.map p) f w) :
    (quasiFiniteLocusSubspace B S hS f).preimage a =
      quasiFiniteLocusSubspace B S hS (yoneda.map p) := by
  have hcat : IsPullback
      (ObjectProperty.homMk a :
        (⟨yoneda.obj XW, isAlgebraicSpace_yoneda B S hS XW⟩ : AlgebraicSpaces B S hS) ⟶
          ⟨X, hX⟩)
      (ObjectProperty.homMk (yoneda.map p) :
        (⟨yoneda.obj XW, isAlgebraicSpace_yoneda B S hS XW⟩ : AlgebraicSpaces B S hS) ⟶
          ⟨yoneda.obj W, isAlgebraicSpace_yoneda B S hS W⟩)
      (ObjectProperty.homMk f : (⟨X, hX⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Y, hY⟩)
      (ObjectProperty.homMk w :
        (⟨yoneda.obj W, isAlgebraicSpace_yoneda B S hS W⟩ : AlgebraicSpaces B S hS) ⟶
          ⟨Y, hY⟩) :=
    IsPullback.of_map_of_faithful (F := ObjectProperty.ι _) hsq
  refine eq_of_range_pointsMap_ι_eq B S hS
    (isOpenSubspace_preimage B S hS a (quasiFiniteLocusSubspace B S hS f) hX
      (isAlgebraicSpace_yoneda B S hS XW) (isOpenSubspace_quasiFiniteLocusSubspace B S hS hX f))
    (isOpenSubspace_quasiFiniteLocusSubspace B S hS (isAlgebraicSpace_yoneda B S hS XW) _) ?_
  rw [pointsRange_preimage, range_pointsMap_quasiFiniteLocusSubspace,
    range_pointsMap_quasiFiniteLocusSubspace]
  exact (setOf_isQuasiFiniteAt_eq_preimage_of_isPullback B S hS hcat hft).symm

/-- A morphism of algebraic spaces is an open immersion if its base change along a surjective étale
chart of the target is. -/
theorem isOpenImmersion_of_isPullback_of_surjective_of_etale
    {F G P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) {φ : F ⟶ G} {V : BigFppfOver B S hS}
    {b : yoneda.obj V ⟶ G}
    (hbs : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) b)
    (hbe : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) b)
    {g : P ⟶ F} {k : P ⟶ yoneda.obj V} (hpb : IsPullback g k φ b)
    (hk : IsOpenImmersion B S hS k) : IsOpenImmersion B S hS φ := by
  have hiso : Arrow.mk k ≅ Arrow.mk (pullback.snd φ b) :=
    Arrow.isoMk hpb.isoPullback (Iso.refl _) (by simp)
  refine ((isOpenImmersion_tfae_of_isAlgebraicSpace hF hG φ).out 4 1).1 ?_
  exact ⟨V, b, hbs, hbe, (MorphismProperty.arrow_mk_iso_iff _ hiso).1 hk⟩

/-- Over a chart of the target, the quasi-finite locus maps by an open immersion to the relative
normalization of the chart, and it is the inverse image of its image. -/
theorem isOpenImmersion_and_preimage_range_eq_of_isPullback
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hft : IsLocallyOfFiniteType B S hS f) {W XW W' : BigFppfOver B S hS}
    {w : yoneda.obj W ⟶ Y} {p : XW ⟶ W} {a : yoneda.obj XW ⟶ X}
    (hsq : IsPullback a (yoneda.map p) f w)
    [LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map p)]
    [_root_.AlgebraicGeometry.IsSeparated ((BigFppfOver.toScheme B S hS).map p)]
    [QuasiCompact ((BigFppfOver.toScheme B S hS).map p)]
    (r : XW ⟶ W') (e : (BigFppfOver.toScheme B S hS).obj W' ≅
      ((BigFppfOver.toScheme B S hS).map p).normalization)
    (hre : (BigFppfOver.toScheme B S hS).map r ≫ e.hom =
      ((BigFppfOver.toScheme B S hS).map p).toNormalization) :
    IsOpenImmersion B S hS (((quasiFiniteLocusSubspace B S hS f).preimage a).ι ≫ yoneda.map r) ∧
      (Subfunctor.range (((quasiFiniteLocusSubspace B S hS f).preimage a).ι ≫
        yoneda.map r)).preimage (yoneda.map r) =
        (quasiFiniteLocusSubspace B S hS f).preimage a := by
  obtain ⟨Vq, i, hiOI, hirange, -⟩ :=
    exists_restrict_bigFppfOver XW ((BigFppfOver.toScheme B S hS).map p).quasiFiniteLocus
  have hi : Subfunctor.range (yoneda.map i) =
      subspaceOfOpens B S hS XW ((BigFppfOver.toScheme B S hS).map p).quasiFiniteLocus :=
    range_yoneda_map_eq_subspaceOfOpens B S hS i hiOI _ hirange
  have hoi : _root_.AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map (i ≫ r)) := by
    rw [Functor.map_comp]
    exact isOpenImmersion_comp_of_range_eq_quasiFiniteLocus _ _ hirange _ e hre
  have : Mono (yoneda.map i) := mono_of_presheaf_isOpenImmersion
    ((AlgebraicGeometry.BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ i).2 hiOI)
  have hcomp : (Subfunctor.range (yoneda.map i)).ι ≫ yoneda.map r =
      (rangeIsoOfMono B S hS (yoneda.map i)).inv ≫ yoneda.map (i ≫ r) := by
    rw [Functor.map_comp, ← Category.assoc, rangeIsoOfMono_inv_comp]
  have hpre : (BigFppfOver.toScheme B S hS).map r ⁻¹ᵁ
      ((BigFppfOver.toScheme B S hS).map (i ≫ r)).opensRange =
      ((BigFppfOver.toScheme B S hS).map p).quasiFiniteLocus := by
    refine Opens.ext ?_
    rw [Scheme.Hom.coe_preimage, Scheme.Hom.coe_opensRange, Functor.map_comp]
    exact preimage_range_comp_eq_quasiFiniteLocus _ _ hirange _ e hre
  rw [preimage_quasiFiniteLocusSubspace_eq_of_isPullback B S hS hX hY hft hsq,
    quasiFiniteLocusSubspace_yoneda_map, ← hi, hcomp]
  refine ⟨MorphismProperty.RespectsIso.precomp _ _ _
    ((AlgebraicGeometry.BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ (i ≫ r)).2 hoi),
      ?_⟩
  rw [Subfunctor.range_comp,
    Subfunctor.range_eq_top (p := (rangeIsoOfMono B S hS (yoneda.map i)).inv), Subfunctor.image_top,
    range_yoneda_map_eq_subspaceOfOpens B S hS (i ≫ r) hoi _ (Scheme.Hom.coe_opensRange _).symm,
    subspaceOfOpens_preimage_yoneda_map, hpre, hi]

/-- Let `U` be an open subspace of `F` and `g : F ⟶ G` a morphism. That `g` is an open immersion on
`U` and that `U` is the inverse image of its image can be tested after base change along a
surjective étale chart of `G` whose base change to `F` is surjective. -/
theorem isOpenImmersion_and_preimage_range_eq_of_isPullback_of_surjective_of_etale
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) {g : F ⟶ G} {U : Subfunctor F}
    (hU : IsOpenSubspace B S hS U) {V XV : BigFppfOver B S hS}
    {a : yoneda.obj XV ⟶ F} {r : XV ⟶ V} {b : yoneda.obj V ⟶ G}
    (hsq : IsPullback a (yoneda.map r) g b)
    (has : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) a)
    (hbs : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) b)
    (hbe : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) b)
    (hoi : IsOpenImmersion B S hS ((U.preimage a).ι ≫ yoneda.map r))
    (hrange : (Subfunctor.range ((U.preimage a).ι ≫ yoneda.map r)).preimage (yoneda.map r) =
      U.preimage a) :
    IsOpenImmersion B S hS (U.ι ≫ g) ∧ (Subfunctor.range (U.ι ≫ g)).preimage g = U := by
  have hpaste : IsPullback (U.fromPreimage a) ((U.preimage a).ι ≫ yoneda.map r) (U.ι ≫ g) b :=
    (Subfunctor.isPullback_preimage a U).paste_vert hsq
  have hoi' : IsOpenImmersion B S hS (U.ι ≫ g) :=
    isOpenImmersion_of_isPullback_of_surjective_of_etale B S hS hU.1 hG hbs hbe hpaste hoi
  have hmono : Mono (U.ι ≫ g) := mono_of_presheaf_isOpenImmersion hoi'
  refine ⟨hoi', eq_of_preimage_eq_of_isSurjective B S hS a
    (isSurjective_of_presheafSurjective B S hS a has)
    (isOpenSubspace_preimage B S hS g (Subfunctor.range (U.ι ≫ g)) hG hF
      (isOpenSubspace_subfunctorRange B S hS hU.1 hoi')) hU ?_⟩
  rw [← Subfunctor.preimage_comp, hsq.w, Subfunctor.preimage_comp,
    ← Subfunctor.range_eq_preimage_of_isPullback hpaste.flip, hrange]

/-! ### The normalization of one algebraic space in another -/

/-- The normalization of `Y` in `X` for a morphism `f : X ⟶ Y` of algebraic spaces, with the
factorization of `f` through it. Over every étale chart `W` of `Y` it is the relative normalization
of `W` in $X \times_Y W$ [Stacks Project, Tag 0ABP]. -/
structure NormalizationIn {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) where
  /-- The normalization, as a presheaf on the big fppf site. -/
  space : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u
  /-- The normalization is an algebraic space. -/
  isAlgebraicSpace : IsAlgebraicSpace B S hS space
  /-- The morphism from `X` to the normalization. -/
  toNorm : X ⟶ space
  /-- The morphism from the normalization to `Y`. -/
  fromNorm : space ⟶ Y
  /-- The two morphisms factor `f`. -/
  fac : toNorm ≫ fromNorm = f
  /-- Over every étale chart `W` of `Y`, the base change of the normalization is the relative
  normalization of `W` in the base change of `X`, compatibly with both morphisms. -/
  chart : ∀ (W XW : BigFppfOver B S hS) (w : yoneda.obj W ⟶ Y) (p : XW ⟶ W)
      (a : yoneda.obj XW ⟶ X),
      (MorphismProperty.inverseImage
        (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf w →
      IsPullback a (yoneda.map p) f w →
      ∀ [QuasiCompact ((BigFppfOver.toScheme B S hS).map p)]
        [QuasiSeparated ((BigFppfOver.toScheme B S hS).map p)],
      ∃ (W' : BigFppfOver B S hS) (q : W' ⟶ W) (b : yoneda.obj W' ⟶ space) (r : XW ⟶ W')
        (e : (BigFppfOver.toScheme B S hS).obj W' ≅
          ((BigFppfOver.toScheme B S hS).map p).normalization),
        IsPullback b (yoneda.map q) fromNorm w ∧
        yoneda.map r ≫ b = a ≫ toNorm ∧
        (BigFppfOver.toScheme B S hS).map r ≫ e.hom =
          ((BigFppfOver.toScheme B S hS).map p).toNormalization ∧
        e.hom ≫ ((BigFppfOver.toScheme B S hS).map p).fromNormalization =
          (BigFppfOver.toScheme B S hS).map q

namespace NormalizationIn

variable {B S hS} {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}

/-- The image of the quasi-finite locus of `f` in the normalization of `Y` in `X`. -/
def quasiFiniteImage (N : NormalizationIn B S hS f) : Subfunctor N.space :=
  Subfunctor.range ((quasiFiniteLocusSubspace B S hS f).ι ≫ N.toNorm)

/-- Over a surjective étale chart of `Y`, the normalization has a surjective étale chart whose base
change to `X` is surjective, on which the quasi-finite locus is the inverse image of an open
subscheme and maps to it by an open immersion. -/
private theorem exists_chart_isOpenImmersion (N : NormalizationIn B S hS f)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hrep : yoneda.relativelyRepresentable f) (hft : IsLocallyOfFiniteType B S hS f)
    (hqc : IsQuasiCompact B S hS f) (hsep : IsSeparated B S hS f) {W : BigFppfOver B S hS}
    (w : yoneda.obj W ⟶ Y)
    (hw : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf w) :
    ∃ (W' : BigFppfOver B S hS) (q : W' ⟶ W) (b : yoneda.obj W' ⟶ N.space)
      (r : hrep.pullback w ⟶ W'), IsPullback b (yoneda.map q) N.fromNorm w ∧
        IsPullback (hrep.fst w) (yoneda.map r) N.toNorm b ∧
        IsOpenImmersion B S hS (((quasiFiniteLocusSubspace B S hS f).preimage (hrep.fst w)).ι ≫
          yoneda.map r) ∧
        (Subfunctor.range (((quasiFiniteLocusSubspace B S hS f).preimage (hrep.fst w)).ι ≫
          yoneda.map r)).preimage (yoneda.map r) =
          (quasiFiniteLocusSubspace B S hS f).preimage (hrep.fst w) := by
  have hsq := hrep.isPullback w
  have : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map (hrep.snd w)) :=
    hft _ _ (hrep.fst w) w (hrep.snd w) (presheaf_of_isPullback B S hS hsq.flip hw) hw hsq.w.symm
  have : _root_.AlgebraicGeometry.IsSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd w)) :=
    ((isSeparated_iff_presheaf B S hS f hX hY hrep).1 hsep).property w (hrep.fst w)
      (hrep.snd w) hsq
  have : QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd w)) :=
    ((presheaf_quasiCompact_iff_isQuasiCompact B S hS hrep).2 hqc).property w (hrep.fst w)
      (hrep.snd w) hsq
  obtain ⟨W', q, b, r, e, hbq, hrb, hre, heq⟩ :=
    N.chart W (hrep.pullback w) w (hrep.snd w) (hrep.fst w) hw hsq
  have hrq : r ≫ q = hrep.snd w := by
    apply (BigFppfOver.toScheme B S hS).map_injective
    rw [Functor.map_comp, ← heq, ← Category.assoc, hre,
      Scheme.Hom.toNormalization_fromNormalization]
  refine ⟨W', q, b, r, hbq, IsPullback.of_bot ?_ hrb.symm hbq,
    isOpenImmersion_and_preimage_range_eq_of_isPullback B S hS hX hY hft hsq r e hre⟩
  rw [← Functor.map_comp, hrq, N.fac]
  exact hsq

/-- The quasi-finite locus maps to the normalization by an open immersion and is the inverse image
of its image. -/
private theorem isOpenImmersion_and_preimage_quasiFiniteImage (N : NormalizationIn B S hS f)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hrep : yoneda.relativelyRepresentable f) (hft : IsLocallyOfFiniteType B S hS f)
    (hqc : IsQuasiCompact B S hS f) (hsep : IsSeparated B S hS f) :
    IsOpenImmersion B S hS ((quasiFiniteLocusSubspace B S hS f).ι ≫ N.toNorm) ∧
      N.quasiFiniteImage.preimage N.toNorm = quasiFiniteLocusSubspace B S hS f := by
  obtain ⟨W, w, hws, hwe⟩ := hY.exists_atlas
  obtain ⟨W', q, b, r, hbq, hsq, hoi, hpre⟩ :=
    N.exists_chart_isOpenImmersion hX hY hrep hft hqc hsep w hwe
  have hS' := MorphismProperty.relative_isStableUnderBaseChange
    (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)) (F := yoneda)
  exact isOpenImmersion_and_preimage_range_eq_of_isPullback_of_surjective_of_etale
    B S hS hX N.isAlgebraicSpace (isOpenSubspace_quasiFiniteLocusSubspace B S hS hX f) hsq
    (hS'.of_isPullback (hrep.isPullback w).flip hws) (hS'.of_isPullback hbq.flip hws)
    (presheaf_of_isPullback B S hS hbq.flip hwe) hoi hpre

/-- The image of the quasi-finite locus in the normalization is an open subspace. -/
@[stacks 0ABR "the open subspace"]
theorem isOpenSubspace_quasiFiniteImage (N : NormalizationIn B S hS f)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hrep : yoneda.relativelyRepresentable f)
    (hft : IsLocallyOfFiniteType B S hS f) (hqc : IsQuasiCompact B S hS f)
    (hsep : IsSeparated B S hS f) :
    IsOpenSubspace B S hS N.quasiFiniteImage :=
  isOpenSubspace_subfunctorRange B S hS
    (isOpenSubspace_quasiFiniteLocusSubspace B S hS hX f).1
    (N.isOpenImmersion_and_preimage_quasiFiniteImage hX hY hrep hft hqc hsep).1

/-- The quasi-finite locus maps isomorphically to its image in the normalization. -/
@[stacks 0ABR "part (1): the inverse image of the open subspace maps isomorphically onto it"]
theorem isIso_fromPreimage_quasiFiniteImage (N : NormalizationIn B S hS f)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hrep : yoneda.relativelyRepresentable f)
    (hft : IsLocallyOfFiniteType B S hS f) (hqc : IsQuasiCompact B S hS f)
    (hsep : IsSeparated B S hS f) :
    IsIso (N.quasiFiniteImage.fromPreimage N.toNorm) := by
  obtain ⟨hoi, hpre⟩ :=
    N.isOpenImmersion_and_preimage_quasiFiniteImage hX hY hrep hft hqc hsep
  have : Mono ((quasiFiniteLocusSubspace B S hS f).ι ≫ N.toNorm) :=
    mono_of_presheaf_isOpenImmersion hoi
  exact isIso_fromPreimage_range_of_preimage_eq B S hS N.toNorm _ hpre

/-- The inverse image of the image of the quasi-finite locus is the quasi-finite locus. -/
@[stacks 0ABR "part (2): the inverse image is the quasi-finite locus, as a subspace"]
theorem preimage_quasiFiniteImage_eq (N : NormalizationIn B S hS f)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hrep : yoneda.relativelyRepresentable f)
    (hft : IsLocallyOfFiniteType B S hS f) (hqc : IsQuasiCompact B S hS f)
    (hsep : IsSeparated B S hS f) :
    N.quasiFiniteImage.preimage N.toNorm = quasiFiniteLocusSubspace B S hS f :=
  (N.isOpenImmersion_and_preimage_quasiFiniteImage hX hY hrep hft hqc hsep).2

end NormalizationIn

end Space

end AlgebraicGeometry

end
