/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChangeOfBigSite/Limit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSite.SmallAtlas
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSiteAffine
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineChartSystem
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedRelationSystem
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.AffineLimitExistence
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.NoetherianApproximation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.StagesReindex
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.AffineDiagonal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import Preliminaries.Categories.Adjunction.LimitPostCoreflective
public import SchemeTheory.Descent.LocalProperties.Noetherian
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.NoetherianSystem
public import SchemeTheory.LimitsOfSchemes.IndexHomUniverse

/-!
# Limits of algebraic spaces with affine transition morphisms on a larger big fppf site

Let `D` be a cofiltered system of algebraic spaces over `S` with affine transition
morphisms, one of them quasi-compact, on a big fppf site that contains the limits of the base
changes of `D` to affine schemes.  Then the inverse image on a larger big fppf site preserves the
limit of `D`.

## Main definitions

* `AlgebraicGeometry.Space.changeBigSiteSystem`: the inverse image of `D`.
* `AlgebraicGeometry.Space.isLimitChangeBigSiteMapCone`: the inverse image of a limit cone is one.

## Main results

* `AlgebraicGeometry.Space.exists_changeBigSite_iso_limit`: the limit of the inverse image of `D`
  comes from the smaller site.

## References

* [Stacks Project, Tag 07SF](https://stacks.math.columbia.edu/tag/07SF)
* [Stacks Project, Tag 04W1](https://stacks.math.columbia.edu/tag/04W1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal

universe u

namespace AlgebraicGeometry.Space

variable (B B' : BigFppfSite.{u}) (h : IsContained (τ := .fppf) B B') (S : Scheme.{u})
  (hS : B.Contains S)

variable {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ AlgebraicSpaces B S hS)

/-- The inverse image on the larger site of a system of algebraic spaces over `S`, as a system of
presheaves. -/
noncomputable abbrev changeBigSiteSystem :
    I ⥤ (BigFppfOver B' S (largerContains h hS))ᵒᵖ ⥤ Type u :=
  D ⋙ changeBigSite B B' h S hS ⋙ ObjectProperty.ι _

variable {D} in
omit [IsCofiltered I] in
/-- Let `C` be the system of the base changes of `D` to an affine scheme `U₀` over `D i₀`, and `C'`
that of the inverse image of `D`.  Then `C'` is the system `C`, regarded on the larger site. -/
theorem nonempty_siteDiagram_iso {i₀ : I} {U₀ : BigAffineFppf B S hS}
    {q₀ : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj U₀) ⟶ (D.obj i₀).obj}
    (C : AffineChartSystem B S hS i₀ (D ⋙ ObjectProperty.ι _) U₀ q₀)
    (C' : AffineChartSystem B' S (largerContains h hS) i₀ (changeBigSiteSystem B B' h S hS D)
      ⟨(inclusionOver h S hS).obj U₀.obj, U₀.property⟩
      (sheafPullbackChart (h := h) (D.obj i₀).property q₀)) :
    Nonempty (C'.siteDiagram ≅ C.siteDiagram ⋙ inclusionOver h S hS) := by
  let i := inclusionOver h S hS
  let G := changeBigSite B B' h S hS
  let c (k : Over i₀) := sheafPullbackChart (h := h) (D.obj k.left).property (C.stageMap k)
  let r (k : Over i₀) : C.siteDiagram.obj k ⟶ U₀.obj := yoneda.preimage (C.baseMap k)
  have hr (k) : yoneda.map (r k) = C.baseMap k := yoneda.map_preimage _
  have hpb (k : Over i₀) : IsPullback (c k) (yoneda.map (i.map (r k))) (G.map (D.map k.hom)).hom
      (sheafPullbackChart (h := h) (D.obj i₀).property q₀) :=
    isPullback_sheafPullbackChart_map _ _ (by rw [hr]; exact C.isPullback k)
  let e (k : Over i₀) := (C'.isPullback k).isoIsPullback _ _ (hpb k)
  have he₁ (k) : (e k).hom ≫ c k = C'.stageMap k := IsPullback.isoIsPullback_hom_fst _ _ _ _
  have he₂ (k) : (e k).hom ≫ yoneda.map (i.map (r k)) = C'.baseMap k :=
    IsPullback.isoIsPullback_hom_snd _ _ _ _
  have hc {k l} (g : k ⟶ l) :
      yoneda.map (i.map (C.siteDiagram.map g)) ≫ c l = c k ≫ (G.map (D.map g.left)).hom :=
    (sheafPullbackChart_map_comp _ _ _).symm.trans ((congrArg _ (C.stageMap_naturality g)).trans
      (sheafPullbackChart_comp (D.obj k.left).property _ _ _))
  have hrg {k l} (g : k ⟶ l) : C.siteDiagram.map g ≫ r l = r k := yoneda.map_injective (by
    rw [yoneda.map_comp, hr, hr, C.baseMap_naturality])
  refine ⟨(Yoneda.fullyFaithful.whiskeringRight _).preimageIso
    (NatIso.ofComponents e fun {k l} g ↦ (hpb l).hom_ext ?_ ?_)⟩
  · exact (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (he₁ l)).trans <|
      (C'.stageMap_naturality g).trans <| (congrArg (· ≫ _) (he₁ k).symm).trans <|
      (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (hc g).symm).trans
        (Category.assoc _ _ _).symm
  · refine (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (he₂ l)).trans <|
      (C'.baseMap_naturality g).trans <| (he₂ k).symm.trans <|
      (congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm
    exact (congrArg (fun m ↦ yoneda.map (i.map m)) (hrg g)).symm.trans
      ((congrArg yoneda.map (i.map_comp _ _)).trans (yoneda.map_comp _ _))

/-- The limit of the inverse image of `D` on the larger site is the inverse image of an algebraic
space over `S` on the smaller site. -/
theorem exists_changeBigSite_iso_limit (hSize' : #I < B'.cutoff.ord.cof)
    (hHomSize' : ∀ i j : I, #(i ⟶ j) < B'.cutoff.ord.cof)
    (hAffine : ∀ {i j : I} (f : i ⟶ j), IsAffineHom B S hS (D.map f).hom)
    (hconv : SiteContainsBaseChangeLimits B S hS (D ⋙ ObjectProperty.ι _)) (i₀ : I)
    (hqc : IsQuasiCompactSpace B S hS (D.obj i₀).obj) :
    ∃ X : AlgebraicSpaces B S hS, Nonempty ((changeBigSite B B' h S hS).obj X ≅
      ⟨limit (changeBigSiteSystem B B' h S hS D),
        isAlgebraicSpace_limit B' S (largerContains h hS) _ hSize' hHomSize'
          (fun i ↦ ((changeBigSite B B' h S hS).obj (D.obj i)).property)
          (fun f ↦ isAffineHom_changeBigSite_map B B' h S hS _ (D.map f) (hAffine f))⟩) := by
  let hS' : B'.Contains S := largerContains h hS
  let D' := changeBigSiteSystem B B' h S hS D
  have hAffine' {i j : I} (f : i ⟶ j) : IsAffineHom B' S hS' (D'.map f) :=
    isAffineHom_changeBigSite_map B B' h S hS _ (D.map f) (hAffine f)
  obtain ⟨U₀, q₀, hU₀, hq₀S, hq₀E⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS _
      (D.obj i₀).property).mp hqc
  have hf₀ := presheaf_surjective_and_etale_sheafPullbackChart (h := h) (D.obj i₀).property hq₀S
    ((isEtale_iff_presheaf_of_yoneda B S hS q₀).mp hq₀E)
  let C' := affineChartSystem B' S hS' i₀ D' ⟨(inclusionOver h S hS).obj U₀, hU₀⟩
    (sheafPullbackChart (h := h) (D.obj i₀).property q₀) hAffine'
  let L := C'.limitBridge hSize' hHomSize'
  let C := affineChartSystem B S hS i₀ (D ⋙ ObjectProperty.ι _) ⟨U₀, hU₀⟩ q₀ (fun f ↦ hAffine f)
  obtain ⟨e⟩ := nonempty_siteDiagram_iso B B' h S hS C C'
  let α : C'.schemeDiagram ≅ underlyingDiagram C.siteDiagram :=
    Functor.isoWhiskerRight e (BigFppfOver.toScheme B' S hS')
  let c := (BigFppfOver.toScheme B' S hS').mapCone L.cone
  have hsize : ((BigFppfOver.toScheme B' S hS').obj L.cone.pt).size < B.cutoff :=
    C.limitInSite_of_siteContainsBaseChangeLimits hconv ((Cone.postcompose α.hom).obj c)
      ((IsLimit.postcomposeHomEquiv α _).symm L.schemeIsLimit)
  let U : BigFppfOver B S hS := Over.mk (Y := B.obj hsize) (X := B.obj hS) ⟨L.cone.pt.hom.hom⟩
  exact mem_essentialImage_changeBigSite_of_etale_surjective B B' h S hS _ U L.toLimit
    (presheaf_of_isPullback B' S hS' L.isPullback.flip hf₀.1)
    (presheaf_of_isPullback B' S hS' L.isPullback.flip hf₀.2)

/-- The inverse image on the larger site of a limit cone of `D` is a limit cone. -/
noncomputable def isLimitChangeBigSiteMapCone (hSize' : #I < B'.cutoff.ord.cof)
    (hHomSize' : ∀ i j : I, #(i ⟶ j) < B'.cutoff.ord.cof)
    (hAffine : ∀ {i j : I} (f : i ⟶ j), IsAffineHom B S hS (D.map f).hom)
    (hconv : SiteContainsBaseChangeLimits B S hS (D ⋙ ObjectProperty.ι _)) (i₀ : I)
    (hqc : IsQuasiCompactSpace B S hS (D.obj i₀).obj)
    (c : Cone D) (hc : IsLimit ((ObjectProperty.ι _).mapCone c)) :
    IsLimit ((ObjectProperty.ι _).mapCone ((changeBigSite B B' h S hS).mapCone c)) := by
  let J := overTopology .fppf B S hS
  let K := overTopology .fppf B' S (largerContains h hS)
  let G := (inclusionOver h S hS).sheafPullback (Type u) J K
  have hG := inclusionOver_full_and_faithful_sheafPullback B B' h S hS
  have : G.Full := hG.1
  have : G.Faithful := hG.2
  let toSheaf : AlgebraicSpaces B S hS ⥤ Sheaf J (Type u) :=
    ObjectProperty.lift _ (ObjectProperty.ι _) fun X ↦ X.property.isSheaf
  let Ds := D ⋙ toSheaf
  have hex := exists_changeBigSite_iso_limit B B' h S hS D hSize' hHomSize' hAffine hconv i₀ hqc
  let e₁ := (ObjectProperty.ι _).mapIso hex.choose_spec.some
  let e₂ := (limit.isLimit (changeBigSiteSystem B B' h S hS D)).conePointUniqueUpToIso
    (isLimitOfPreserves (sheafToPresheaf K (Type u)) (limit.isLimit (Ds ⋙ G)))
  have hmem : G.essImage (limit (Ds ⋙ G)) :=
    ⟨toSheaf.obj hex.choose, ⟨(fullyFaithfulSheafToPresheaf K (Type u)).preimageIso (e₁ ≪≫ e₂)⟩⟩
  have : IsIso (limit.post Ds G) := ((inclusionOver h S hS).sheafAdjunctionContinuous (Type u)
    J K).isIso_limit_post_of_mem_essImage Ds hmem
  have : PreservesLimit Ds G := preservesLimit_of_isIso_post G Ds
  exact isLimitOfPreserves (sheafToPresheaf K (Type u))
    (isLimitOfPreserves G (isLimitOfReflects (sheafToPresheaf J (Type u)) hc :
      IsLimit (toSheaf.mapCone c)))

end AlgebraicGeometry.Space
