/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/UniversallyClosedGlobalFunctionsIntegral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, statements and docstrings
revised.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiGluingInSite
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SpecGlobalFunctionsChartSquare
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SchemePointsUnit
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedAffineBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedPermanence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasMorphismDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedGlobalFunctions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpecOfGlobalFunctions
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Global functions of a universally closed algebraic space over an affine base

Let `W` be an algebraic space over a scheme `S` of a big fppf site and let `V` be an object of the
big fppf category over `S` whose underlying scheme is affine.  If `p : W ⟶ V` is universally closed,
then the ring `Γ(W, 𝒪_W)` of global regular functions on `W` is integral over `Γ(V, 𝒪_V)`.

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleChartMapToBase`: the morphism of the site from an étale scheme
  chart of `W` to `V` induced by `p`.

## Main results

* `AlgebraicGeometry.Space.universallyClosed_toScheme_map_of_isSurjective`: if `W ⟶ Z` is a
  surjection onto a scheme over `V` and `W ⟶ V` is universally closed, then so is `Z ⟶ V`.
* `AlgebraicGeometry.Space.isIntegral_globalFunctions_of_universallyClosed`: pullback of global
  functions along a universally closed morphism to an affine object of the site is integral.

## Implementation notes

The argument is that of `AlgebraicGeometry.isIntegral_appTop_of_universallyClosed` for schemes.  A
global function lies in a subring `C` of finite type over `Γ(V, 𝒪_V)`.  The morphism `W ⟶ Spec C`
is universally closed, because `Spec C ⟶ V` is separated, and surjective, because its image is
closed and contains the image of an affine chart of `W`, which is dense.  So `Spec C ⟶ V` is
universally closed, and an affine universally closed morphism of schemes is integral.

## References

* [Stacks Project, Tag 0A0Q](https://stacks.math.columbia.edu/tag/0A0Q)
* [Stacks Project, Tag 08AJ](https://stacks.math.columbia.edu/tag/08AJ)
* [Stacks Project, Tag 03XD](https://stacks.math.columbia.edu/tag/03XD)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)


/-- The morphism of the site from an étale scheme chart of `W` to `V` induced by a morphism
`p : W ⟶ V` of presheaves. -/
noncomputable def smallEtaleChartMapToBase {W : AlgebraicSpaces B S hS} {V : BigFppfOver B S hS}
    (p : W.obj ⟶ yoneda.obj V) (c : SmallEtale B S hS W.obj) :
    (SmallEtale.toOver B S hS W.obj).obj c ⟶ V :=
  yoneda.preimage (c.obj.hom ≫ p)

/-- The chart morphism to the base is characterized by its Yoneda morphism, which is the chart
followed by the given morphism to `V`. -/
theorem yoneda_map_smallEtaleChartMapToBase {W : AlgebraicSpaces B S hS} {V : BigFppfOver B S hS}
    (p : W.obj ⟶ yoneda.obj V) (c : SmallEtale B S hS W.obj) :
    yoneda.map (smallEtaleChartMapToBase B S hS p c) = c.obj.hom ≫ p :=
  yoneda.map_preimage _

/-- **Universal closedness descends along a surjection, in the represented case.** If `π : W ⟶ Z` is
a surjective morphism from an algebraic space to a scheme of the site and the composite `W ⟶ Z ⟶ V`
is universally closed, then the morphism of schemes `Z ⟶ V` is universally closed [Stacks Project,
Tags 08AJ and 03XD]. -/
theorem universallyClosed_toScheme_map_of_isSurjective
    {W : AlgebraicSpaces B S hS} {Z V : BigFppfOver B S hS}
    (p : W.obj ⟶ yoneda.obj V) (huc : UniversallyClosed B S hS p)
    (z : Z ⟶ V) (π : W.obj ⟶ yoneda.obj Z) (hπ : π ≫ yoneda.map z = p)
    (hsurj : IsSurjective B S hS π) :
    AlgebraicGeometry.UniversallyClosed ((BigFppfOver.toScheme B S hS).map z) := by
  have hZ : IsAlgebraicSpace B S hS (yoneda.obj Z) := isAlgebraicSpace_yoneda B S hS Z
  have hV : IsAlgebraicSpace B S hS (yoneda.obj V) := isAlgebraicSpace_yoneda B S hS V
  have hyo : UniversallyClosed B S hS (yoneda.map z) :=
    universallyClosed_of_isSurjective B S hS π p (yoneda.map z) hπ hsurj huc
  exact (AlgebraicGeometry.BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS
    @AlgebraicGeometry.UniversallyClosed.{u} z).mp
    ((presheaf_universallyClosed_iff B S hS
      (Functor.relativelyRepresentable.map yoneda z)).mpr hyo)

/-- **A universally closed morphism `W ⟶ Z` to a scheme of the site is surjective** if the composite
of a chart of `W` with it has dense image. -/
theorem isSurjective_of_universallyClosed_of_denseRange
    {W : AlgebraicSpaces B S hS} {Z : BigFppfOver B S hS}
    (π : W.obj ⟶ yoneda.obj Z) (hπ : UniversallyClosed B S hS π)
    {P : BigFppfOver B S hS} (a : yoneda.obj P ⟶ W.obj) (g : P ⟶ Z)
    (hag : yoneda.map g = a ≫ π)
    (hdense : DenseRange ((BigFppfOver.toScheme B S hS).map g).base) :
    IsSurjective B S hS π := by
  classical
  let := pointTopology B S hS W.obj
  let := pointTopology B S hS (yoneda.obj Z)
  have hclosed : IsClosed (Set.range (pointsMap B S hS W.obj π)) :=
    (isClosed_of_universallyClosed B S hS (isAlgebraicSpace_yoneda B S hS Z) π
      hπ).isClosed_range
  have himg : IsClosed (pointsToScheme B S hS Z '' Set.range (pointsMap B S hS W.obj π)) :=
    (isClosed_pointTopology_yoneda_iff_isClosed_image B S hS Z _).1 hclosed
  have hsub : Set.range ((BigFppfOver.toScheme B S hS).map g) ⊆
      pointsToScheme B S hS Z '' Set.range (pointsMap B S hS W.obj π) := by
    have key := image_pointsToScheme_image_pointsMap B S hS g Set.univ
    rw [Set.image_univ, Set.image_univ,
      Set.range_eq_univ.2 (surjective_pointsToScheme B S hS P), Set.image_univ] at key
    rw [← key]
    refine Set.image_mono ?_
    rw [hag, pointsMap_comp]
    exact Set.range_comp_subset_range _ _
  have htop : pointsToScheme B S hS Z '' Set.range (pointsMap B S hS W.obj π) = Set.univ := by
    refine Set.eq_univ_of_univ_subset ?_
    rw [← hdense.closure_eq]
    exact himg.closure_subset_iff.2 hsub
  intro w
  obtain ⟨y, hy⟩ : pointsToScheme B S hS Z w ∈
      pointsToScheme B S hS Z '' Set.range (pointsMap B S hS W.obj π) := by
    rw [htop]; exact Set.mem_univ _
  obtain ⟨x, hx⟩ := hy.1
  exact ⟨x, injective_pointsToScheme B S hS Z (by rw [hx]; exact hy.2)⟩

/-- The source of a quasi-compact morphism locally of finite type to a scheme of the site belongs to
the site. -/
private theorem contains_of_locallyOfFiniteType {V : BigFppfOver B S hS} {T : Scheme.{u}}
    (f : T ⟶ (BigFppfOver.toScheme B S hS).obj V) [LocallyOfFiniteType f] [QuasiCompact f] :
    B.Contains T :=
  Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact f V.left.property

/-- **The canonical morphism from an affine scheme to the spectrum of a ring injecting into its
functions has dense image.** -/
theorem denseRange_base_specMapOfGlobalHom {Pz : Scheme.{u}} [IsAffine Pz] {C : Type u}
    [CommRing C] (χ : C →+* Γ(Pz, ⊤)) (hχ : Function.Injective χ) :
    DenseRange (specMapOfGlobalHom C χ).base := by
  have hd : DenseRange (Spec.map (CommRingCat.ofHom χ)).base := by
    refine (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical χ).2 ?_
    rw [show RingHom.ker χ = ⊥ from (RingHom.injective_iff_ker_eq_bot χ).1 hχ]
    exact bot_le
  have hsurj : Function.Surjective Pz.toSpecΓ.base := Scheme.Hom.surjective Pz.toSpecΓ
  have hfun : ((Pz.toSpecΓ ≫ Spec.map (CommRingCat.ofHom χ)).base : Pz → _) =
      (Spec.map (CommRingCat.ofHom χ)).base ∘ Pz.toSpecΓ.base :=
    funext fun x ↦ Scheme.Hom.comp_apply _ _ x
  change Dense (Set.range ((Pz.toSpecΓ ≫ Spec.map (CommRingCat.ofHom χ)).base : Pz → _))
  rw [hfun, Set.range_comp, hsurj.range_eq, Set.image_univ]
  exact hd

/-- Let `Vz` be affine, let `ρ : Γ(Vz, ⊤) →+* C` and `χ : C →+* Γ(Pz, ⊤)` be ring homomorphisms and
let `m : Pz ⟶ Vz` be a morphism of schemes whose map on global functions is `χ ∘ ρ`. Then the
morphism `Pz ⟶ Spec C` attached to `χ`, followed by the morphism `Spec C ⟶ Vz` attached to `ρ`, is
`m`. -/
theorem specMapOfGlobalHom_comp_specMap_comp_isoSpec_inv {Pz Vz : Scheme.{u}} [IsAffine Vz]
    {C : Type u} [CommRing C] (ρ : Γ(Vz, ⊤) →+* C) (χ : C →+* Γ(Pz, ⊤))
    (m : Pz ⟶ Vz) (hm : m.appTop.hom = χ.comp ρ) :
    specMapOfGlobalHom C χ ≫ Spec.map (CommRingCat.ofHom ρ) ≫ Vz.isoSpec.inv = m := by
  have h : m.appTop = CommRingCat.ofHom ρ ≫ CommRingCat.ofHom χ := CommRingCat.hom_ext hm
  rw [specMapOfGlobalHom, Category.assoc, ← Spec.map_comp_assoc, ← h,
    ← Scheme.toSpecΓ_naturality_assoc, ← Vz.isoSpec_hom, Iso.hom_inv_id, Category.comp_id]

/-- A quasi-compact algebraic space has a surjective étale chart by an affine scheme. -/
private theorem exists_affine_surjective_etale_chart (W : AlgebraicSpaces B S hS)
    (hW : IsQuasiCompactSpace B S hS W.obj) :
    ∃ c : SmallEtale B S hS W.obj,
      IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS W.obj).obj c)) ∧
        (MorphismProperty.inverseImage (@AlgebraicGeometry.Surjective.{u})
          (BigFppfOver.toScheme B S hS)).presheaf c.obj.hom ∧
        (MorphismProperty.inverseImage (@AlgebraicGeometry.Etale.{u})
          (BigFppfOver.toScheme B S hS)).presheaf c.obj.hom := by
  obtain ⟨P, a, hPaff, haSurj, haEtale⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS W.obj W.property).1 hW
  exact ⟨chartFromEtaleHom B S hS W P a (presheaf_etale_of_isEtale B S hS haEtale), hPaff,
    haSurj, presheaf_etale_of_isEtale B S hS haEtale⟩

/-- The canonical morphism from an algebraic space to the spectrum of a ring `C` mapping to its
global functions.  Let `p : W ⟶ V` be a morphism to an affine object of the site, let
`ρ : Γ(V) →+* C` and `κ : C →+* Γ(W)` compose to pullback along `p`, and let `z : Z ⟶ V` be a
morphism of the site whose morphism of schemes is `Spec C ⟶ V`.  Then `p` factors through `z` by a
morphism `π : W ⟶ Z` which on an étale atlas `c` is the morphism to `Spec C` given by the functions
on `c`. -/
private theorem exists_hom_of_globalHom {W : AlgebraicSpaces B S hS} {V Z : BigFppfOver B S hS}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj V)] (p : W.obj ⟶ yoneda.obj V) {C : Type u}
    [CommRing C] (ρ : Γ((BigFppfOver.toScheme B S hS).obj V, ⊤) →+* C)
    (κ : C →+* globalFunctions B S hS W.obj) (c : SmallEtale B S hS W.obj)
    (hc : (globalFunctionsChartRestriction B S hS W c).comp (κ.comp ρ) =
      ((BigFppfOver.toScheme B S hS).map (smallEtaleChartMapToBase B S hS p c)).appTop.hom)
    (hsurj : (MorphismProperty.inverseImage (@AlgebraicGeometry.Surjective.{u})
      (BigFppfOver.toScheme B S hS)).presheaf c.obj.hom)
    (hetale : (MorphismProperty.inverseImage (@AlgebraicGeometry.Etale.{u})
      (BigFppfOver.toScheme B S hS)).presheaf c.obj.hom)
    (z : Z ⟶ V) (e : Spec (CommRingCat.of C) ≅ (BigFppfOver.toScheme B S hS).obj Z)
    (he : e.hom ≫ (BigFppfOver.toScheme B S hS).map z =
      Spec.map (CommRingCat.ofHom ρ) ≫ ((BigFppfOver.toScheme B S hS).obj V).isoSpec.inv) :
    ∃ (π : W.obj ⟶ yoneda.obj Z) (g : (SmallEtale.toOver B S hS W.obj).obj c ⟶ Z),
      π ≫ yoneda.map z = p ∧ yoneda.map g = c.obj.hom ≫ π ∧
        (BigFppfOver.toScheme B S hS).map g =
          specMapOfGlobalHom C ((globalFunctionsChartRestriction B S hS W c).comp κ) ≫ e.hom := by
  obtain ⟨π₀, hπ₀⟩ := exists_specMap_of_globalHom B S hS W C κ
  have hπ {T : Scheme.{u}} (f : Spec (CommRingCat.of C) ⟶ T) :
      yonedaEquiv (c.obj.hom ≫ π₀ ≫ schemePointsMap B S hS f) =
        specMapOfGlobalHom C ((globalFunctionsChartRestriction B S hS W c).comp κ) ≫ f := by
    rw [← Category.assoc, yonedaEquiv_comp_schemePointsMap]
    exact congrArg (· ≫ f) (hπ₀ c)
  have hu {P T : BigFppfOver B S hS} (g : P ⟶ T) :
      yonedaEquiv (yoneda.map g ≫ schemePointsUnit B S hS T) =
        (BigFppfOver.toScheme B S hS).map g := by
    rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
    exact schemePointsUnit_app B S hS _ _ g
  have h : (π₀ ≫ schemePointsMap B S hS e.hom) ≫
      schemePointsMap B S hS ((BigFppfOver.toScheme B S hS).map z) =
        p ≫ schemePointsUnit B S hS V := by
    refine Eq.trans (b := π₀ ≫ schemePointsMap B S hS
      (e.hom ≫ (BigFppfOver.toScheme B S hS).map z)) (by ext; exact Category.assoc _ _ _) ?_
    refine hom_ext_of_etale_atlas B S hS W.property.isSheaf (isSheaf_schemePoints B S hS _)
      c.obj.hom hsurj hetale (yonedaEquiv.injective ((hπ _).trans ?_))
    rw [he, specMapOfGlobalHom_comp_specMap_comp_isoSpec_inv ρ _ _
      (hc.symm.trans (RingHom.comp_assoc _ _ _).symm), ← Category.assoc,
      ← yoneda_map_smallEtaleChartMapToBase B S hS p c, hu]
  have hz := isPullback_schemePointsUnit B S hS z
  refine ⟨hz.lift _ p h, yoneda.preimage (c.obj.hom ≫ hz.lift _ p h), hz.lift_snd _ _ _,
    yoneda.map_preimage _, ?_⟩
  rw [← hu, yoneda.map_preimage, Category.assoc, hz.lift_fst, hπ]

/-- A ring homomorphism `ρ : Γ(V) →+* C` is integral if the morphism `Spec C ⟶ V` attached to it
is. -/
private theorem isIntegral_of_isIntegralHom_specMap_comp_isoSpec_inv {V : Scheme.{u}} [IsAffine V]
    {C : Type u} [CommRing C] (ρ : Γ(V, ⊤) →+* C)
    (h : _root_.AlgebraicGeometry.IsIntegralHom
      (Spec.map (CommRingCat.ofHom ρ) ≫ V.isoSpec.inv)) : ρ.IsIntegral := by
  have : MorphismProperty.RespectsIso (@_root_.AlgebraicGeometry.IsIntegralHom.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  exact (_root_.AlgebraicGeometry.IsIntegralHom.SpecMap_iff (φ := CommRingCat.ofHom ρ)).1
    ((MorphismProperty.cancel_right_of_respectsIso _ _ V.isoSpec.inv).1 h)

/-- **Integrality of a subring of finite type of the global functions of a universally closed
algebraic space over an affine base.** Let `V` be an object of the big fppf category over `S` with
affine underlying scheme and let `p : W ⟶ V` be universally closed. Let `ρ : Γ(V, ⊤) →+* C` be of
finite type and `κ : C →+* Γ(W, 𝒪_W)` injective, with composite the pullback of functions along `p`
on every étale scheme chart of `W`. Then `ρ` is integral. -/
theorem isIntegral_of_universallyClosed_of_injective_of_finiteType
    {W : AlgebraicSpaces B S hS} {V : BigFppfOver B S hS}
    (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj V))
    (p : W.obj ⟶ yoneda.obj V) (huc : UniversallyClosed B S hS p)
    (C : Type u) [CommRing C]
    (ρ : Γ((BigFppfOver.toScheme B S hS).obj V, ⊤) →+* C)
    (hρ : RingHom.FiniteType ρ)
    (κ : C →+* globalFunctions B S hS W.obj) (hκ : Function.Injective κ)
    (hcompat : ∀ c : SmallEtale B S hS W.obj,
      (globalFunctionsChartRestriction B S hS W c).comp (κ.comp ρ) =
        ((BigFppfOver.toScheme B S hS).map (smallEtaleChartMapToBase B S hS p c)).appTop.hom) :
    ρ.IsIntegral := by
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom ρ)) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2 hρ
  let zv : Spec (CommRingCat.of C) ⟶ (BigFppfOver.toScheme B S hS).obj V :=
    Spec.map (CommRingCat.ofHom ρ) ≫ ((BigFppfOver.toScheme B S hS).obj V).isoSpec.inv
  let z := BigFppfOver.siteMapOver B S hS V (contains_of_locallyOfFiniteType B S hS zv) zv
  have hz : _root_.AlgebraicGeometry.IsAffineHom ((BigFppfOver.toScheme B S hS).map z) :=
    inferInstanceAs (_root_.AlgebraicGeometry.IsAffineHom zv)
  obtain ⟨c, _, hsurj, hetale⟩ := exists_affine_surjective_etale_chart B S hS W
    (isQuasiCompactSpace_of_universallyClosed_of_isAffine B S hS V hV W.property
      (isAlgebraicSpace_yoneda B S hS V) p huc)
  obtain ⟨π, g, hπ, hg, hg'⟩ := exists_hom_of_globalHom B S hS p ρ κ c (hcompat c) hsurj hetale z
    (Iso.refl _) (Category.id_comp _)
  have hπuc : UniversallyClosed B S hS π :=
    universallyClosed_of_comp_of_isSeparated B S hS W.property (isAlgebraicSpace_yoneda B S hS _)
      (isAlgebraicSpace_yoneda B S hS V) π (yoneda.map z) (hπ.symm ▸ huc)
      ((isSeparated_yoneda_map_iff B S hS z).2 (AlgebraicGeometry.IsSeparated.of_isAffineHom _))
  have hdense : DenseRange ((BigFppfOver.toScheme B S hS).map g).base := by
    rw [hg']
    exact denseRange_base_specMapOfGlobalHom _
      ((injective_globalFunctionsChartRestriction_of_isSurjective B S hS W c
        ((presheafSurjective_iff_isSurjective_yoneda B S hS W.obj W.property _
          c.obj.hom).1 hsurj)).comp hκ)
  have hzv : _root_.AlgebraicGeometry.IsIntegralHom zv :=
    _root_.AlgebraicGeometry.IsIntegralHom.iff_universallyClosed_and_isAffineHom.2
      ⟨universallyClosed_toScheme_map_of_isSurjective B S hS p huc z π hπ
        (isSurjective_of_universallyClosed_of_denseRange B S hS π hπuc c.obj.hom g hg hdense), hz⟩
  exact isIntegral_of_isIntegralHom_specMap_comp_isoSpec_inv ρ hzv

/-- **The global functions of a universally closed algebraic space over an affine base are integral
over the base.** Let `V` be an object of the big fppf category over `S` with affine underlying
scheme, and let `p : W ⟶ V` be universally closed. Then pullback of regular functions along `p` is
an integral ring homomorphism; here `ψ` is this pullback, given on every étale scheme chart `c` of
`W` by the induced morphism of schemes `c ⟶ V`. -/
@[ega "II 7.3.11" "Integrality of Γ(X"]
theorem isIntegral_globalFunctions_of_universallyClosed
    {W : AlgebraicSpaces B S hS} {V : BigFppfOver B S hS}
    (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj V))
    (p : W.obj ⟶ yoneda.obj V) (huc : UniversallyClosed B S hS p)
    (ψ : Γ((BigFppfOver.toScheme B S hS).obj V, ⊤) →+* globalFunctions B S hS W.obj)
    (hψ : ∀ c : SmallEtale B S hS W.obj,
      (globalFunctionsChartRestriction B S hS W c).comp ψ =
        ((BigFppfOver.toScheme B S hS).map (smallEtaleChartMapToBase B S hS p c)).appTop.hom) :
    ψ.IsIntegral := by
  intro h
  classical
  set φ : MvPolynomial (Fin 1) Γ((BigFppfOver.toScheme B S hS).obj V, ⊤) →+*
      globalFunctions B S hS W.obj := MvPolynomial.eval₂Hom ψ (fun _ ↦ h) with hφdef
  set ρ : Γ((BigFppfOver.toScheme B S hS).obj V, ⊤) →+*
      MvPolynomial (Fin 1) Γ((BigFppfOver.toScheme B S hS).obj V, ⊤) ⧸ RingHom.ker φ :=
    (Ideal.Quotient.mk (RingHom.ker φ)).comp MvPolynomial.C with hρdef
  have hκρ : (RingHom.kerLift φ).comp ρ = ψ := by
    refine RingHom.ext fun r ↦ ?_
    rw [RingHom.comp_apply, hρdef, RingHom.comp_apply, RingHom.kerLift_mk, hφdef]
    exact MvPolynomial.eval₂Hom_C ψ (fun _ ↦ h) r
  have hCft : RingHom.FiniteType
      (MvPolynomial.C : Γ((BigFppfOver.toScheme B S hS).obj V, ⊤) →+*
        MvPolynomial (Fin 1) Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)) := by
    rw [show (MvPolynomial.C : Γ((BigFppfOver.toScheme B S hS).obj V, ⊤) →+*
        MvPolynomial (Fin 1) Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)) =
          algebraMap Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)
            (MvPolynomial (Fin 1) Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)) from
      (MvPolynomial.algebraMap_eq _ _).symm]
    exact RingHom.finiteType_algebraMap.2 inferInstance
  have hρft : RingHom.FiniteType ρ :=
    RingHom.FiniteType.comp_surjective hCft Ideal.Quotient.mk_surjective
  have hint := isIntegral_of_universallyClosed_of_injective_of_finiteType B S hS hV p huc _ ρ
    hρft (RingHom.kerLift φ) (RingHom.kerLift_injective φ) (by rw [hκρ]; exact hψ)
  have hx := (hint (Ideal.Quotient.mk (RingHom.ker φ) (MvPolynomial.X 0))).map
    (RingHom.kerLift φ)
  rw [hκρ, RingHom.kerLift_mk, hφdef] at hx
  rwa [MvPolynomial.eval₂Hom_X'] at hx

end AlgebraicGeometry.Space

end
