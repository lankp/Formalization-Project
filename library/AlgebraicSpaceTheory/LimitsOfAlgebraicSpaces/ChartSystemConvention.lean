/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/ChartSystemConvention.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineChartSystem
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedRelationSystem
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.StagesReindex
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.AffineDiagonal
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Etale.Finite
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend

/-!
# The convention on limits in the site for systems with étale charts

[Stacks Project, Tag 07SD] assumes that every ring considered has its spectrum in the big fppf site.
For an inverse system `D` of algebraic spaces with affine transition morphisms this is
`AlgebraicGeometry.Space.SiteContainsBaseChangeLimits`.

* `D` satisfies it if there are an inverse system `V` in the site, whose limit of schemes lies in
  the site, and a cartesian transformation `V ⟶ D` by surjective étale morphisms.
* If a cofiltered diagram of the site with affine transition morphisms satisfies it, then a limit of
  the represented presheaves is a limit of the underlying schemes.

## Main definitions

* `CategoryTheory.Limits.coneOfIsPullbackStages`: let `G` be the base change, stage by stage, of a
  diagram `F` over `T` along `p : Y ⟶ T`. The base change along `p` of a cone over `F` is a cone
  over `G`.
* `AlgebraicGeometry.isLimitMapConeToSchemeOfIsLimitMapConeYoneda`: let `E` be a cofiltered diagram
  of the site with affine transition morphisms that satisfies the site convention. A limit of the
  represented presheaves is a limit of the underlying schemes.

## Main results

* `AlgebraicGeometry.Space.siteContainsBaseChangeLimits_of_chartSystem`: let `V` be an inverse
  system in the site with a cartesian transformation `v : V ⟶ D` by surjective étale morphisms. If
  the limit of the underlying schemes of `V` lies in the site, then `D` satisfies the site
  convention.
* `AlgebraicGeometry.Space.AffineChartSystem.limitInSite_of_isPullback`: let `C` be a chart system
  of `D` at an affine point `g : Z ⟶ D i`, `v : V ⟶ D` a transformation from a system of the site
  with cartesian squares over `i`, and `Z' = Z ×_{D i} V i` flat and surjective over `Z`. If the
  limit of the underlying schemes of `V` lies in the site, then so does the limit of the charts of
  `C`.
* `AlgebraicGeometry.BigFppfOver.contains_of_isPullback_of_limitInSite`: let `C` be a chart system
  of the stages over `i₀` at an affine point `Zs` of the stage `i₀`, and let the limit of its charts
  lie in the site. Then the base change to `Zs` of a limit of the underlying schemes of `E` lies in
  the site.
* `AlgebraicGeometry.BigFppfOver.toScheme_hom_ext_of_isLimit`: morphisms from a scheme of the site
  to the underlying scheme of a limit in the site are equal if their composites with all projections
  are.
* `AlgebraicGeometry.Scheme.isIso_of_mono_of_iSup_eq_top`: a monomorphism of schemes that has a
  section over every member of an open cover of its target is an isomorphism.

## References

* [Stacks Project, Tag 07SD](https://stacks.math.columbia.edu/tag/07SD)
* [Stacks Project, Tag 07SF](https://stacks.math.columbia.edu/tag/07SF)
* [Stacks Project, Tag 04T6](https://stacks.math.columbia.edu/tag/04T6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory.Limits

/-! ### Base change of a limit through a cartesian transformation -/

section Cartesian

variable {K C : Type*} [Category K] [Category C] {F G : K ⥤ C}
  (α : ∀ k, G.obj k ⟶ F.obj k) (hα : ∀ {k l : K} (f : k ⟶ l), G.map f ≫ α l = α k ≫ F.map f)
  {T Y : C} (w : ∀ k, F.obj k ⟶ T) (p : Y ⟶ T) (γ : ∀ k, G.obj k ⟶ Y)
  (hγ : ∀ {k l : K} (f : k ⟶ l), G.map f ≫ γ l = γ k)
  (h : ∀ k, IsPullback (α k) (γ k) (w k) p)
  (cF : Cone F) (t : cF.pt ⟶ T) (ht : ∀ k, cF.π.app k ≫ w k = t)
  {P : C} (fst : P ⟶ cF.pt) (snd : P ⟶ Y) (hP : IsPullback fst snd t p)

/-- Let `G` be the base change, stage by stage, of a diagram `F` over `T` along `p : Y ⟶ T`. The
base change along `p` of a cone over `F` is a cone over `G`. -/
noncomputable def coneOfIsPullbackStages : Cone G where
  pt := P
  π :=
    { app k := (h k).lift (fst ≫ cF.π.app k) snd (by rw [Category.assoc, ht, hP.w])
      naturality {k l} f := by
        refine (h l).hom_ext ?_ ?_
        · simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
            IsPullback.lift_fst, Category.assoc, hα f, IsPullback.lift_fst_assoc, Cone.w]
        · simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
            IsPullback.lift_snd, Category.assoc, hγ f] }

/-- The vertex of `coneOfIsPullbackStages` is the chosen fibre product. -/
@[simp]
theorem coneOfIsPullbackStages_pt :
    (coneOfIsPullbackStages α hα w p γ hγ h cF t ht fst snd hP).pt = P :=
  rfl

/-- Let `G` be the base change, stage by stage, of a connected diagram `F` over `T` along
`p : Y ⟶ T`. The base change along `p` of a limit of `F` is a limit of `G`. -/
noncomputable def isLimitConeOfIsPullbackStages [IsConnected K] (hcF : IsLimit cF) :
    IsLimit (coneOfIsPullbackStages α hα w p γ hγ h cF t ht fst snd hP) :=
  isLimitOfIsPullbackOfIsConnected { app := α, naturality := fun _ _ f ↦ hα f } _ cF
    { hom := fst, w := fun k ↦ ((h k).lift_fst _ _ _).symm }
    (fun k ↦ IsPullback.of_right (h₁₂ := γ k) (h₂₂ := w k) (v₁₃ := p)
      (by simpa only [coneOfIsPullbackStages, IsPullback.lift_snd, ht] using hP.flip)
      ((h k).lift_fst _ _ _) (h k).flip) hcF

/-- The base change along `p : Y ⟶ T` of a diagram `F` lying over `T` through a compatible family
`w`. -/
@[sga "4 I 2.5"]
noncomputable abbrev pullbackDiagramAlong [HasPullbacks C] (F : K ⥤ C) {T Y : C}
    (w : ∀ k, F.obj k ⟶ T) (hw : ∀ {k l : K} (f : k ⟶ l), F.map f ≫ w l = w k) (p : Y ⟶ T) :
    K ⥤ C where
  obj k := pullback (w k) p
  map {k l} f := pullback.lift (pullback.fst _ _ ≫ F.map f) (pullback.snd _ _)
    (by rw [Category.assoc, hw f, pullback.condition])
  map_id k := by apply pullback.hom_ext <;> simp
  map_comp f g := by
    apply pullback.hom_ext <;>
      simp

/-- The transition maps of `pullbackDiagramAlong` commute with the first projections. -/
theorem pullbackDiagramAlong_map_fst [HasPullbacks C] (F : K ⥤ C) {T Y : C}
    (w : ∀ k, F.obj k ⟶ T) (hw : ∀ {k l : K} (f : k ⟶ l), F.map f ≫ w l = w k) (p : Y ⟶ T)
    {k l : K} (f : k ⟶ l) :
    (pullbackDiagramAlong F w hw p).map f ≫ pullback.fst (w l) p = pullback.fst (w k) p ≫ F.map f :=
  pullback.lift_fst _ _ _

/-- The transition maps of `pullbackDiagramAlong` commute with the second projections. -/
theorem pullbackDiagramAlong_map_snd [HasPullbacks C] (F : K ⥤ C) {T Y : C}
    (w : ∀ k, F.obj k ⟶ T) (hw : ∀ {k l : K} (f : k ⟶ l), F.map f ≫ w l = w k) (p : Y ⟶ T)
    {k l : K} (f : k ⟶ l) :
    (pullbackDiagramAlong F w hw p).map f ≫ pullback.snd (w l) p = pullback.snd (w k) p :=
  pullback.lift_snd _ _ _

end Cartesian

end CategoryTheory.Limits

namespace AlgebraicGeometry

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Scheme-valued points of a limit in the site -/

section SiteLimit

variable {J : Type u} [Category.{u} J] [IsCofiltered J] {E : J ⥤ BigFppfOver B S hS}

/-- Morphisms from a scheme of the site to the underlying scheme of a limit in the site are equal if
their composites with all projections are. -/
theorem BigFppfOver.toScheme_hom_ext_of_isLimit {c : Cone E} (hc : IsLimit c) {X : Scheme.{u}}
    (hX : B.Contains X) {a b : X ⟶ (BigFppfOver.toScheme B S hS).obj c.pt}
    (h : ∀ j, a ≫ (BigFppfOver.toScheme B S hS).map (c.π.app j) =
      b ≫ (BigFppfOver.toScheme B S hS).map (c.π.app j)) : a = b := by
  obtain ⟨j₀⟩ := IsCofiltered.nonempty (C := J)
  have hb : b ≫ B.inclusion.map c.pt.hom = a ≫ B.inclusion.map c.pt.hom := by
    rw [← BigFppfOver.toScheme_map_comp_hom (X := c.pt) (c.π.app j₀), ← Category.assoc, ← h j₀,
      Category.assoc]
  let T := siteObject B S hS hX (a ≫ B.inclusion.map c.pt.hom)
  let a' : T ⟶ c.pt := Over.homMk (ObjectProperty.homMk a) (ObjectProperty.hom_ext _ rfl)
  let b' : T ⟶ c.pt := Over.homMk (ObjectProperty.homMk b) (ObjectProperty.hom_ext _ hb)
  exact congrArg (BigFppfOver.toScheme B S hS).map
    (hc.hom_ext fun j ↦ Over.OverMorphism.ext (ObjectProperty.hom_ext _ (h j)) : a' = b')

/-- A compatible family of morphisms from a scheme of the site to the stages factors through the
underlying scheme of a limit in the site. -/
theorem BigFppfOver.exists_toScheme_lift_of_isLimit {c : Cone E} (hc : IsLimit c)
    {X : Scheme.{u}} (hX : B.Contains X) (x : ∀ j, X ⟶ (BigFppfOver.toScheme B S hS).obj (E.obj j))
    (hx : ∀ {i j : J} (f : i ⟶ j), x i ≫ (BigFppfOver.toScheme B S hS).map (E.map f) = x j) :
    ∃ s : X ⟶ (BigFppfOver.toScheme B S hS).obj c.pt,
      ∀ j, s ≫ (BigFppfOver.toScheme B S hS).map (c.π.app j) = x j := by
  obtain ⟨j₀⟩ := IsCofiltered.nonempty (C := J)
  have hcomp : ∀ j, x j ≫ B.inclusion.map (E.obj j).hom =
      x j₀ ≫ B.inclusion.map (E.obj j₀).hom := by
    intro j
    rw [← hx (IsCofiltered.minToLeft j j₀), ← hx (IsCofiltered.minToRight j j₀),
      Category.assoc, Category.assoc, BigFppfOver.toScheme_map_comp_hom,
      BigFppfOver.toScheme_map_comp_hom]
  let T := siteObject B S hS hX (x j₀ ≫ B.inclusion.map (E.obj j₀).hom)
  let s : Cone E :=
    { pt := T
      π :=
        { app j := Over.homMk (ObjectProperty.homMk (x j)) (ObjectProperty.hom_ext _ (hcomp j))
          naturality {i j} f := Over.OverMorphism.ext
            (ObjectProperty.hom_ext _ ((Category.id_comp _).trans (hx f).symm)) } }
  exact ⟨(BigFppfOver.toScheme B S hS).map (hc.lift s), fun j ↦ by
    rw [← Functor.map_comp, hc.fac]
    rfl⟩

/-- The morphism from the underlying scheme of a limit in the site to the limit of the underlying
schemes is a monomorphism. -/
theorem BigFppfOver.mono_lift_mapCone_toScheme {c : Cone E} (hc : IsLimit c)
    {d : Cone (E ⋙ BigFppfOver.toScheme B S hS)} (hd : IsLimit d) :
    Mono (hd.lift ((BigFppfOver.toScheme B S hS).mapCone c)) := by
  set φ := hd.lift ((BigFppfOver.toScheme B S hS).mapCone c)
  have hfac : ∀ j, φ ≫ d.π.app j = (BigFppfOver.toScheme B S hS).map (c.π.app j) :=
    fun j ↦ hd.fac _ j
  have hP : B.Contains (pullback φ φ) :=
    Scheme.size_pullback_lt φ φ c.pt.left.property c.pt.left.property
  have hfs : pullback.fst φ φ = pullback.snd φ φ :=
    BigFppfOver.toScheme_hom_ext_of_isLimit hc hP fun j ↦ by
      rw [← hfac, ← Category.assoc, pullback.condition, Category.assoc]
  refine ⟨fun a b h ↦ ?_⟩
  rw [← pullback.lift_fst a b h, hfs, pullback.lift_snd]

end SiteLimit

/-- A monomorphism of schemes that has a section over every member of an open cover of its target is
an isomorphism. -/
theorem Scheme.isIso_of_mono_of_iSup_eq_top {X Y : Scheme.{u}} (f : X ⟶ Y) [Mono f] {ι : Type*}
    (U : ι → Y.Opens) (hU : iSup U = ⊤) (s : ∀ i, (U i : Scheme) ⟶ X)
    (hs : ∀ i, s i ≫ f = (U i).ι) : IsIso f := by
  rw [← MorphismProperty.isomorphisms.iff,
    IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme) U hU]
  intro i
  have hle : Set.range (s i) ⊆ Set.range (f ⁻¹ᵁ U i).ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    change f ((s i) y) ∈ U i
    rw [← Scheme.Hom.comp_apply, hs]
    exact y.2
  let t := IsOpenImmersion.lift (f ⁻¹ᵁ U i).ι (s i) hle
  have ht : t ≫ f ∣_ U i = 𝟙 _ := by
    rw [← cancel_mono (U i).ι, Category.assoc, morphismRestrict_ι, IsOpenImmersion.lift_fac_assoc,
      hs, Category.id_comp]
  have : IsSplitEpi (f ∣_ U i) := IsSplitEpi.mk' ⟨t, ht⟩
  have : Mono (f ∣_ U i) := mono_of_mono_fac (morphismRestrict_ι f (U i))
  exact isIso_of_mono_of_isSplitEpi _

variable (B S hS) in
/-- The functor from the big fppf site to schemes preserves fibre products. -/
private theorem preservesLimitsOfShape_walkingCospan_toScheme :
    PreservesLimitsOfShape WalkingCospan (BigFppfOver.toScheme B S hS) :=
  comp_preservesLimitsOfShape _ _

/-- The squares of a chart system of a diagram in the site are cartesian squares of schemes. -/
private theorem Space.AffineChartSystem.isPullback_toScheme_map_preimage {J : Type u}
  [Category.{u} J]
    {E : J ⥤ BigFppfOver B S hS} {i₀ : J} {Zs : BigAffineFppf B S hS}
    {ιs : (BigAffineFppf.inclusion B S hS).obj Zs ⟶ E.obj i₀}
    (C : Space.AffineChartSystem B S hS i₀ (E ⋙ yoneda) Zs (yoneda.map ιs)) (k : Over i₀) :
    IsPullback ((BigFppfOver.toScheme B S hS).map (yoneda.preimage (C.stageMap k)))
      ((BigFppfOver.toScheme B S hS).map (yoneda.preimage (C.baseMap k)))
      ((BigFppfOver.toScheme B S hS).map (E.map k.hom)) ((BigFppfOver.toScheme B S hS).map ιs) := by
  have h : IsPullback (yoneda.preimage (C.stageMap k)) (yoneda.preimage (C.baseMap k))
      (E.map k.hom) ιs := by
    refine IsPullback.of_map_of_faithful yoneda ?_
    simp only [Functor.map_preimage]
    exact C.isPullback k
  have _ := preservesLimitsOfShape_walkingCospan_toScheme B S hS
  exact h.map (BigFppfOver.toScheme B S hS)

/-- Let `C` be a chart system of the stages over `i₀` at an affine point `Zs` of the stage `i₀`, and
let the limit of its charts lie in the site. Then the base change to `Zs` of a limit of the
underlying schemes of `E` lies in the site. -/
theorem BigFppfOver.contains_of_isPullback_of_limitInSite {J : Type u} [Category.{u} J]
    [IsCofiltered J] {E : J ⥤ BigFppfOver B S hS} {i₀ : J} {Zs : BigAffineFppf B S hS}
    {ιs : (BigAffineFppf.inclusion B S hS).obj Zs ⟶ E.obj i₀}
    (C : Space.AffineChartSystem B S hS i₀ (E ⋙ yoneda) Zs (yoneda.map ιs))
    (hL : BigFppfOver.LimitInSite C.siteDiagram)
    {d : Cone (E ⋙ BigFppfOver.toScheme B S hS)} (hd : IsLimit d) {P : Scheme.{u}}
    (fst : P ⟶ d.pt) (snd : P ⟶ (BigFppfOver.toScheme B S hS).obj
      ((BigAffineFppf.inclusion B S hS).obj Zs))
    (hP : IsPullback fst snd (d.π.app i₀) ((BigFppfOver.toScheme B S hS).map ιs)) :
    B.Contains P := by
  let D' := E ⋙ BigFppfOver.toScheme B S hS
  let a : ∀ k : Over i₀, (underlyingDiagram C.siteDiagram).obj k ⟶ (Over.forget i₀ ⋙ D').obj k :=
    fun k ↦ (BigFppfOver.toScheme B S hS).map (yoneda.preimage (C.stageMap k))
  let b : ∀ k : Over i₀, (underlyingDiagram C.siteDiagram).obj k ⟶
      (BigFppfOver.toScheme B S hS).obj ((BigAffineFppf.inclusion B S hS).obj Zs) :=
    fun k ↦ (BigFppfOver.toScheme B S hS).map (yoneda.preimage (C.baseMap k))
  have ha {k l : Over i₀} (f : k ⟶ l) :
      (underlyingDiagram C.siteDiagram).map f ≫ a l = a k ≫ (Over.forget i₀ ⋙ D').map f := by
    change (BigFppfOver.toScheme B S hS).map (C.siteDiagram.map f) ≫ _ =
      _ ≫ (BigFppfOver.toScheme B S hS).map (E.map f.left)
    simp only [a, ← Functor.map_comp]
    congr 1
    apply yoneda.map_injective
    simp only [Functor.map_comp, Functor.map_preimage]
    exact C.stageMap_naturality f
  have hb {k l : Over i₀} (f : k ⟶ l) : (underlyingDiagram C.siteDiagram).map f ≫ b l = b k := by
    change (BigFppfOver.toScheme B S hS).map (C.siteDiagram.map f) ≫ _ = _
    simp only [b, ← Functor.map_comp]
    congr 1
    apply yoneda.map_injective
    simpa only [Functor.map_comp, Functor.map_preimage] using C.baseMap_naturality f
  have _ : IsConnected (Over i₀) := IsCofiltered.isConnected _
  have hlim := isLimitConeOfIsPullbackStages (G := underlyingDiagram C.siteDiagram)
    (F := Over.forget i₀ ⋙ D') a ha (fun k ↦ D'.map k.hom) _ b hb C.isPullback_toScheme_map_preimage
    (d.whisker (Over.forget i₀)) (d.π.app i₀) (fun k ↦ d.w k.hom) fst snd hP
    ((Functor.Initial.isLimitWhiskerEquiv (Over.forget i₀) _).symm hd)
  simpa only [coneOfIsPullbackStages_pt] using hL _ hlim

/-! ### Limits of the site whose limit of underlying schemes is formed in the site -/

section SchemeLimit

/-- The inverse image in the limit of an affine open subscheme of a stage lies in the site, if the
system satisfies the convention on the limits of base changes. -/
theorem contains_π_preimage_of_siteContainsBaseChangeLimits
    {J : Type u} [Category.{u} J] [IsCofiltered J] (E : J ⥤ BigFppfOver B S hS)
    (hAffine : ∀ {i j : J} (f : i ⟶ j),
      _root_.AlgebraicGeometry.IsAffineHom ((BigFppfOver.toScheme B S hS).map (E.map f)))
    (hconv : Space.SiteContainsBaseChangeLimits B S hS (E ⋙ yoneda))
    {c : Cone (E ⋙ BigFppfOver.toScheme B S hS)} (hc : IsLimit c) (i₀ : J)
    (U : ((BigFppfOver.toScheme B S hS).obj (E.obj i₀)).affineOpens) :
    B.Contains (c.π.app i₀ ⁻¹ᵁ U.1 : Scheme) := by
  have hAffSp {i j : J} (f : i ⟶ j) : Space.IsAffineHom B S hS ((E ⋙ yoneda).map f) :=
    Space.isAffineHom_of_presheaf
      ((AlgebraicGeometry.BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS
        @_root_.AlgebraicGeometry.IsAffineHom (E.map f)).mpr (hAffine f))
  have hU : B.Contains (U.1 : Scheme) :=
    Scheme.size_lt_of_isOpenImmersion U.1.ι (E.obj i₀).left.property
  let Zs : BigAffineFppf B S hS :=
    ⟨siteObject B S hS hU (U.1.ι ≫ B.inclusion.map (E.obj i₀).hom), U.2⟩
  let ιs : (BigAffineFppf.inclusion B S hS).obj Zs ⟶ E.obj i₀ :=
    Over.homMk (ObjectProperty.homMk U.1.ι) (ObjectProperty.hom_ext _ rfl)
  let Ch := Space.affineChartSystem B S hS i₀ (E ⋙ yoneda) Zs (yoneda.map ιs) hAffSp
  exact BigFppfOver.contains_of_isPullback_of_limitInSite Ch
    (hconv i₀ Zs (yoneda.map ιs) Ch.diagram Ch.iso) hc
    (c.π.app i₀ ⁻¹ᵁ U.1).ι (c.π.app i₀ ∣_ U.1) (isPullback_morphismRestrict _ _).flip

/-- Let `E` be a cofiltered diagram of the site with affine transition morphisms that satisfies the
site convention. A limit of the represented presheaves is a limit of the underlying schemes. -/
noncomputable def isLimitMapConeToSchemeOfIsLimitMapConeYoneda
    {J : Type u} [Category.{u} J] [IsCofiltered J] (E : J ⥤ BigFppfOver B S hS)
    (hAffine : ∀ {i j : J} (f : i ⟶ j),
      _root_.AlgebraicGeometry.IsAffineHom ((BigFppfOver.toScheme B S hS).map (E.map f)))
    (hconv : Space.SiteContainsBaseChangeLimits B S hS (E ⋙ yoneda))
    (c : Cone E) (hc : IsLimit (yoneda.mapCone c)) :
    IsLimit ((BigFppfOver.toScheme B S hS).mapCone c) := by
  have hcs : IsLimit c := isLimitOfReflects yoneda hc
  let D' := E ⋙ BigFppfOver.toScheme B S hS
  have _ : ∀ {i j : J} (f : i ⟶ j), _root_.AlgebraicGeometry.IsAffineHom (D'.map f) := hAffine
  let φ := limit.lift D' ((BigFppfOver.toScheme B S hS).mapCone c)
  have hmono : Mono φ := BigFppfOver.mono_lift_mapCone_toScheme hcs (limit.isLimit D')
  have : IsIso φ := by
    obtain ⟨i₀⟩ := IsCofiltered.nonempty (C := J)
    have hsec : ∀ U : (D'.obj i₀).affineOpens, ∃ s : (limit.π D' i₀ ⁻¹ᵁ U.1 : Scheme) ⟶
        (BigFppfOver.toScheme B S hS).obj c.pt, s ≫ φ = (limit.π D' i₀ ⁻¹ᵁ U.1).ι := by
      intro U
      obtain ⟨s, hs⟩ := BigFppfOver.exists_toScheme_lift_of_isLimit hcs
        (contains_π_preimage_of_siteContainsBaseChangeLimits E hAffine hconv (limit.isLimit D') i₀
          U)
        (fun j ↦ (limit.π D' i₀ ⁻¹ᵁ U.1).ι ≫ limit.π D' j)
        (fun f ↦ by
          rw [Category.assoc]
          exact congrArg (_ ≫ ·) (limit.w D' f))
      refine ⟨s, limit.hom_ext fun j ↦ ?_⟩
      rw [Category.assoc, limit.lift_π]
      exact hs j
    exact Scheme.isIso_of_mono_of_iSup_eq_top φ
      (fun U : (D'.obj i₀).affineOpens ↦ limit.π D' i₀ ⁻¹ᵁ U.1)
      ((limit.π D' i₀).iSup_preimage_eq_top (iSup_affineOpens_eq_top _))
      (fun U ↦ (hsec U).choose) (fun U ↦ (hsec U).choose_spec)
  have : IsIso ((limit.isLimit D').lift ((BigFppfOver.toScheme B S hS).mapCone c)) := this
  exact IsLimit.ofPointIso (limit.isLimit D')

end SchemeLimit

/-! ### Systems with a chart system satisfy the convention -/

section ChartSystem

/-- Let `V ⟶ D` be a cartesian transformation over the stages above `i`, and let `β` be morphisms
from the base changes of the charts of `C` to `V` that are compatible with the projections to `V i`
and to `D`. Then `β` is natural. -/
private theorem Space.AffineChartSystem.pullbackDiagramAlong_map_comp_eq
    {J : Type u} [Category.{u} J] {D : J ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {i : J}
    {Z : BigAffineFppf B S hS} {g : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj Z) ⟶ D.obj i}
    (C : Space.AffineChartSystem B S hS i D Z g) {V : J ⥤ BigFppfOver B S hS} {v : V ⋙ yoneda ⟶ D}
    (hcart : ∀ k : Over i,
      IsPullback (yoneda.map (V.map k.hom)) (v.app k.left) (v.app i) (D.map k.hom))
    {Z' : BigFppfOver B S hS} (p : Z' ⟶ (BigAffineFppf.inclusion B S hS).obj Z) (q : Z' ⟶ V.obj i)
    (wk : ∀ k, C.siteDiagram.obj k ⟶ (BigAffineFppf.inclusion B S hS).obj Z)
    (hw : ∀ {k l : Over i} (f : k ⟶ l), C.siteDiagram.map f ≫ wk l = wk k)
    (β : ∀ k : Over i, (pullbackDiagramAlong C.siteDiagram wk hw p).obj k ⟶ V.obj k.left)
    (h₁ : ∀ k, yoneda.map (β k) ≫ yoneda.map (V.map k.hom) =
      yoneda.map (pullback.snd (wk k) p) ≫ yoneda.map q)
    (h₂ : ∀ k, yoneda.map (β k) ≫ v.app k.left =
      yoneda.map (pullback.fst (wk k) p) ≫ C.stageMap k) {k l : Over i} (f : k ⟶ l) :
    (pullbackDiagramAlong C.siteDiagram wk hw p).map f ≫ β l = β k ≫ V.map f.left := by
  let Q : Over i ⥤ BigFppfOver B S hS := pullbackDiagramAlong C.siteDiagram wk hw p
  apply yoneda.map_injective
  rw [Functor.map_comp, Functor.map_comp]
  refine (hcart l).hom_ext ?_ ?_
  · have h₃ : yoneda.map (V.map f.left) ≫ yoneda.map (V.map l.hom) = yoneda.map (V.map k.hom) := by
      rw [← Functor.map_comp, ← V.map_comp, Over.w f]
    have h₄ : yoneda.map (Q.map f) ≫ yoneda.map (pullback.snd (wk l) p) =
        yoneda.map (pullback.snd (wk k) p) := by
      rw [← Functor.map_comp, pullbackDiagramAlong_map_snd]
    exact (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (h₁ l)).trans <|
      (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) h₄).trans <| (h₁ k).symm.trans <|
        (congrArg (_ ≫ ·) h₃.symm).trans (Category.assoc _ _ _).symm
  · have h₃ : yoneda.map (Q.map f) ≫ yoneda.map (pullback.fst (wk l) p) =
        yoneda.map (pullback.fst (wk k) p) ≫ yoneda.map (C.siteDiagram.map f) := by
      rw [← Functor.map_comp, pullbackDiagramAlong_map_fst, Functor.map_comp]
    have h₄ : yoneda.map (V.map f.left) ≫ v.app l.left = v.app k.left ≫ D.map f.left :=
      v.naturality f.left
    exact (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (h₂ l)).trans <|
      (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) h₃).trans <|
        (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (C.stageMap_naturality f)).trans <|
          (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) (h₂ k)).symm.trans <|
            (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) h₄.symm).trans
              (Category.assoc _ _ _).symm

/-- Let `V` be a system in the site with a cartesian transformation to `D`, and
`Z' = Z ×_{D i} V i`. The base changes to `Z'` of the charts `D k ×_{D i} Z` are the base changes
`V k ×_{V i} Z'`, compatibly with the transition morphisms. -/
theorem Space.AffineChartSystem.exists_isPullback_pullbackDiagramAlong
    {J : Type u} [Category.{u} J] [IsCofiltered J]
    {D : J ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {i : J} {Z : BigAffineFppf B S hS}
    {g : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj Z) ⟶ D.obj i}
    (C : Space.AffineChartSystem B S hS i D Z g)
    (V : J ⥤ BigFppfOver B S hS) (v : V ⋙ yoneda ⟶ D)
    (hcart : ∀ k : Over i,
      IsPullback (yoneda.map (V.map k.hom)) (v.app k.left) (v.app i) (D.map k.hom))
    {Z' : BigFppfOver B S hS} (p : Z' ⟶ (BigAffineFppf.inclusion B S hS).obj Z)
    (q : Z' ⟶ V.obj i) (hZ' : IsPullback (yoneda.map q) (yoneda.map p) (v.app i) g)
    (wk : ∀ k, C.siteDiagram.obj k ⟶ (BigAffineFppf.inclusion B S hS).obj Z)
    (hwk : ∀ k, yoneda.map (wk k) = C.baseMap k)
    (hw : ∀ {k l : Over i} (f : k ⟶ l), C.siteDiagram.map f ≫ wk l = wk k) :
    ∃ β : ∀ k : Over i, (pullbackDiagramAlong C.siteDiagram wk hw p).obj k ⟶ V.obj k.left,
      (∀ k, IsPullback (β k) (pullback.snd (wk k) p) (V.map k.hom) q) ∧
      ∀ {k l : Over i} (f : k ⟶ l),
        (pullbackDiagramAlong C.siteDiagram wk hw p).map f ≫ β l = β k ≫ V.map f.left := by
  have hout : ∀ k, IsPullback (yoneda.map (pullback.fst (wk k) p) ≫ C.stageMap k)
      (yoneda.map (pullback.snd (wk k) p)) (D.map k.hom) (yoneda.map p ≫ g) := fun k ↦ by
    have h1 := (IsPullback.of_hasPullback (wk k) p).map yoneda
    rw [hwk] at h1
    exact h1.paste_horiz (C.isPullback k)
  have hβw : ∀ k, (yoneda.map (pullback.snd (wk k) p) ≫ yoneda.map q) ≫ v.app i =
      (yoneda.map (pullback.fst (wk k) p) ≫ C.stageMap k) ≫ D.map k.hom := fun k ↦ by
    rw [Category.assoc, hZ'.w]
    exact (hout k).w.symm
  obtain ⟨β, hβ⟩ : ∃ β : ∀ k : Over i,
      (pullbackDiagramAlong C.siteDiagram wk hw p).obj k ⟶ V.obj k.left,
      ∀ k, yoneda.map (β k) = (hcart k).lift _ _ (hβw k) :=
    ⟨fun k ↦ yoneda.preimage ((hcart k).lift _ _ (hβw k)), fun k ↦ Functor.map_preimage _ _⟩
  have hβpb : ∀ k, IsPullback (β k) (pullback.snd (wk k) p) (V.map k.hom) q := fun k ↦ by
    refine IsPullback.of_map_of_faithful yoneda ?_
    rw [hβ]
    refine (IsPullback.of_bot (v₁₁ := (hcart k).lift _ _ (hβw k)) ?_
      ((hcart k).lift_fst _ _ _).symm (hcart k)).flip
    rw [(hcart k).lift_snd, hZ'.w]
    exact (hout k).flip
  exact ⟨β, hβpb, C.pullbackDiagramAlong_map_comp_eq hcart p q wk hw β
    (fun k ↦ by rw [hβ, IsPullback.lift_fst]) (fun k ↦ by rw [hβ, IsPullback.lift_snd])⟩

/-- For a cone over the schemes underlying the charts of `C`, the composites with morphisms from the
charts to a fixed object compatible with the transition morphisms do not depend on the chart. -/
private theorem Space.AffineChartSystem.cone_π_comp_toScheme_map_eq {J : Type u} [Category.{u} J]
    {D : J ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {i : J} {Z : BigAffineFppf B S hS}
    {g : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj Z) ⟶ D.obj i}
    (C : Space.AffineChartSystem B S hS i D Z g) {Y : BigFppfOver B S hS}
    (wk : ∀ k, C.siteDiagram.obj k ⟶ Y)
    (hw : ∀ {k l : Over i} (f : k ⟶ l), C.siteDiagram.map f ≫ wk l = wk k)
    (e : Cone (underlyingDiagram C.siteDiagram)) (k : Over i) :
    e.π.app k ≫ (BigFppfOver.toScheme B S hS).map (wk k) =
      e.π.app (Over.mk (𝟙 i)) ≫ (BigFppfOver.toScheme B S hS).map (wk (Over.mk (𝟙 i))) := by
  let h₀ : k ⟶ Over.mk (𝟙 i) := Over.homMk k.hom (Category.comp_id _)
  have h : e.π.app k ≫ (BigFppfOver.toScheme B S hS).map (C.siteDiagram.map h₀) = _ := e.w h₀
  rw [← hw h₀, Functor.map_comp, ← Category.assoc, h]

/-- Let `p : Z' ⟶ Z` be flat and surjective, and let the base changes along `p` of the charts of `C`
be the base changes along `Z' ⟶ V i` of a system `V` whose limit of schemes lies in the site. Then
the limit of the charts of `C` lies in the site. -/
theorem Space.AffineChartSystem.limitInSite_of_isPullback_pullbackDiagramAlong
    {J : Type u} [Category.{u} J] [IsCofiltered J]
    {D : J ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {i : J} {Z : BigAffineFppf B S hS}
    {g : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj Z) ⟶ D.obj i}
    (C : Space.AffineChartSystem B S hS i D Z g) (V : J ⥤ BigFppfOver B S hS)
    {Z' : BigFppfOver B S hS} (p : Z' ⟶ (BigAffineFppf.inclusion B S hS).obj Z)
    (q : Z' ⟶ V.obj i) [Surjective ((BigFppfOver.toScheme B S hS).map p)]
    [Flat ((BigFppfOver.toScheme B S hS).map p)]
    (c : Cone (V ⋙ BigFppfOver.toScheme B S hS)) (hc : IsLimit c) (hsize : B.Contains c.pt)
    (wk : ∀ k, C.siteDiagram.obj k ⟶ (BigAffineFppf.inclusion B S hS).obj Z)
    (hw : ∀ {k l : Over i} (f : k ⟶ l), C.siteDiagram.map f ≫ wk l = wk k)
    (β : ∀ k : Over i, (pullbackDiagramAlong C.siteDiagram wk hw p).obj k ⟶ V.obj k.left)
    (hβpb : ∀ k, IsPullback (β k) (pullback.snd (wk k) p) (V.map k.hom) q)
    (hβnat : ∀ {k l : Over i} (f : k ⟶ l),
      (pullbackDiagramAlong C.siteDiagram wk hw p).map f ≫ β l = β k ≫ V.map f.left) :
    BigFppfOver.LimitInSite C.siteDiagram := by
  intro e he
  have _ := preservesLimitsOfShape_walkingCospan_toScheme B S hS
  let Q : Over i ⥤ BigFppfOver B S hS := pullbackDiagramAlong C.siteDiagram wk hw p
  let T := BigFppfOver.toScheme B S hS
  let t₁ := e.π.app (Over.mk (𝟙 i)) ≫ T.map (wk (Over.mk (𝟙 i)))
  have hγ {k l : Over i} (f : k ⟶ l) :
      (Q ⋙ T).map f ≫ T.map (pullback.snd (wk l) p) = T.map (pullback.snd (wk k) p) := by
    rw [Functor.comp_map, ← T.map_comp, pullbackDiagramAlong_map_snd]
  have _ : IsConnected (Over i) := IsCofiltered.isConnected _
  have lim₁ := isLimitConeOfIsPullbackStages (G := Q ⋙ T)
    (F := underlyingDiagram C.siteDiagram) (fun k ↦ T.map (pullback.fst (wk k) p))
    (fun f ↦ (T.map_comp _ _).symm.trans ((congrArg T.map
      (pullbackDiagramAlong_map_fst _ wk hw p f)).trans (T.map_comp _ _)))
    (fun k ↦ T.map (wk k)) (T.map p) (fun k ↦ T.map (pullback.snd (wk k) p)) hγ
    (fun k ↦ (IsPullback.of_hasPullback (wk k) p).map T) e t₁
    (C.cone_π_comp_toScheme_map_eq wk hw e)
    (pullback.fst t₁ (T.map p)) (pullback.snd _ _) (IsPullback.of_hasPullback _ _) he
  have lim₂ := isLimitConeOfIsPullbackStages (G := Q ⋙ T)
    (F := Over.forget i ⋙ V ⋙ T) (fun k ↦ T.map (β k))
    (fun f ↦ (T.map_comp _ _).symm.trans ((congrArg T.map (hβnat f)).trans (T.map_comp _ _)))
    (fun k ↦ T.map (V.map k.hom)) (T.map q) (fun k ↦ T.map (pullback.snd (wk k) p)) hγ
    (fun k ↦ (hβpb k).map T) (c.whisker (Over.forget i)) (c.π.app i) (fun k ↦ c.w k.hom)
    (pullback.fst (c.π.app i) (T.map q)) (pullback.snd _ _) (IsPullback.of_hasPullback _ _)
    ((Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc)
  have hsz : B.Contains (pullback t₁ (T.map p)) :=
    (Scheme.size_congr (lim₁.conePointUniqueUpToIso lim₂)).trans_lt
      (Scheme.size_pullback_lt _ _ hsize Z'.left.property)
  exact Scheme.size_lt_of_flat_of_surjective_of_isStrongPrelimit B.cutoff_isStrongPrelimit
    (pullback.fst t₁ (T.map p)) hsz

/-- Let `C` be a chart system of `D` at an affine point `g : Z ⟶ D i`, `v : V ⟶ D` a transformation
from a system of the site with cartesian squares over `i`, and `Z' = Z ×_{D i} V i` flat and
surjective over `Z`. If the limit of the underlying schemes of `V` lies in the site, then so does
the limit of the charts of `C`. -/
theorem Space.AffineChartSystem.limitInSite_of_isPullback
    {J : Type u} [Category.{u} J] [IsCofiltered J]
    {D : J ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {i : J} {Z : BigAffineFppf B S hS}
    {g : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj Z) ⟶ D.obj i}
    (C : Space.AffineChartSystem B S hS i D Z g)
    (V : J ⥤ BigFppfOver B S hS) (v : V ⋙ yoneda ⟶ D)
    (hcart : ∀ k : Over i,
      IsPullback (yoneda.map (V.map k.hom)) (v.app k.left) (v.app i) (D.map k.hom))
    {Z' : BigFppfOver B S hS} (p : Z' ⟶ (BigAffineFppf.inclusion B S hS).obj Z)
    (q : Z' ⟶ V.obj i) (hZ' : IsPullback (yoneda.map q) (yoneda.map p) (v.app i) g)
    [Surjective ((BigFppfOver.toScheme B S hS).map p)]
    [Flat ((BigFppfOver.toScheme B S hS).map p)]
    (c : Cone (V ⋙ BigFppfOver.toScheme B S hS)) (hc : IsLimit c) (hsize : B.Contains c.pt) :
    BigFppfOver.LimitInSite C.siteDiagram := by
  obtain ⟨wk, hwk⟩ : ∃ wk : ∀ k, C.siteDiagram.obj k ⟶ (BigAffineFppf.inclusion B S hS).obj Z,
      ∀ k, yoneda.map (wk k) = C.baseMap k :=
    ⟨fun k ↦ yoneda.preimage (C.baseMap k), fun k ↦ by simp⟩
  have hw : ∀ {k l : Over i} (f : k ⟶ l), C.siteDiagram.map f ≫ wk l = wk k := fun f ↦
    yoneda.map_injective (by simpa only [Functor.map_comp, hwk] using C.baseMap_naturality f)
  obtain ⟨β, hβpb, hβnat⟩ := C.exists_isPullback_pullbackDiagramAlong V v hcart p q hZ' wk hwk hw
  exact C.limitInSite_of_isPullback_pullbackDiagramAlong V p q c hc hsize wk hw β hβpb hβnat

/-- Let `V` be an inverse system in the site with a cartesian transformation `v : V ⟶ D` by
surjective étale morphisms. If the limit of the underlying schemes of `V` lies in the site, then `D`
satisfies the site convention. -/
theorem Space.siteContainsBaseChangeLimits_of_chartSystem
    {J : Type u} [Category.{u} J] [IsCofiltered J]
    (D : J ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (V : J ⥤ BigFppfOver B S hS) (v : V ⋙ yoneda ⟶ D)
    (hvs : ∀ j, (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Surjective.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) (v.app j))
    (hve : ∀ j, (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) (v.app j))
    (hcart : ∀ {i j : J} (f : i ⟶ j),
      IsPullback (yoneda.map (V.map f)) (v.app i) (v.app j) (D.map f))
    (c : Cone (V ⋙ BigFppfOver.toScheme B S hS)) (hc : IsLimit c) (hsize : B.Contains c.pt) :
    Space.SiteContainsBaseChangeLimits B S hS D := by
  intro i Z g W hW
  obtain ⟨Z', p, q₀, hZ'⟩ := (hvs i).1 g
  have _ : Etale ((BigFppfOver.toScheme B S hS).map p) := (hve i).2 g q₀ p hZ'
  have _ : Surjective ((BigFppfOver.toScheme B S hS).map p) := (hvs i).2 g q₀ p hZ'
  exact Space.AffineChartSystem.limitInSite_of_isPullback ⟨W, hW⟩ V v (fun k ↦ hcart k.hom) p
    (yoneda.preimage q₀) (by rwa [Functor.map_preimage]) c hc hsize

end ChartSystem

end AlgebraicGeometry
