/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/AffineChartSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import Preliminaries.Topology.Sober.Defs
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite

/-!
# Affine charts of a limit of algebraic spaces

Let `D` be a cofiltered system of algebraic spaces with affine transition morphisms, and
`f₀ : U₀ ⟶ D i₀` a morphism from an affine scheme. The base changes of `f₀` to the stages over `i₀`
are affine schemes, and their limit is the base change of `f₀` to the limit of `D`.

## Main definitions

* `AlgebraicGeometry.Space.stageBaseChangeDiagram`: the system of the base changes of `f₀`.
* `AlgebraicGeometry.Space.AffineChartSystem`: a system of affine objects of the site that
  represents it; `AlgebraicGeometry.Space.affineChartSystem` constructs one.
* `AlgebraicGeometry.Space.AffineChartSystem.LimitBridge`: a limit of the affine objects in the
  site that represents the base change of `f₀` to the limit of `D`.

## Main results

* `AlgebraicGeometry.Space.AffineChartSystem.isPullback`: an affine object is the base change of
  `f₀` to its stage.
* `AlgebraicGeometry.Space.AffineChartSystem.LimitBridge.isPullback`: so is the limit.

## References

* [Stacks Project, Tag 07SF](https://stacks.math.columbia.edu/tag/07SF)
* [Stacks Project, Tag 03WF](https://stacks.math.columbia.edu/tag/03WF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Diagram

variable {I : Type u} [Category.{u} I] (i₀ : I)
  (D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (U₀ : BigAffineFppf B S hS)
  (f₀ : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj U₀) ⟶ D.obj i₀)

/-- The system of the base changes of `f₀ : U₀ ⟶ D i₀` to the stages over `i₀`. -/
noncomputable abbrev stageBaseChangeDiagram : Over i₀ ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u :=
  (Over.post (X := i₀) D ⋙ Over.pullback f₀) ⋙
    Over.forget (yoneda.obj ((BigAffineFppf.inclusion B S hS).obj U₀))

/-- The projection of a base change to its stage. -/
noncomputable def stageBaseChangeFst (j : Over i₀) :
    (stageBaseChangeDiagram B S hS i₀ D U₀ f₀).obj j ⟶ D.obj j.left :=
  pullback.fst (D.map j.hom) f₀

/-- The projection of a base change to `U₀`. -/
noncomputable def stageBaseChangeSnd (j : Over i₀) :
    (stageBaseChangeDiagram B S hS i₀ D U₀ f₀).obj j ⟶
      yoneda.obj ((BigAffineFppf.inclusion B S hS).obj U₀) :=
  pullback.snd (D.map j.hom) f₀

/-- A base change is the fibre product of its stage and `U₀` over `D i₀`. -/
theorem isPullback_stageBaseChange (j : Over i₀) :
    IsPullback (stageBaseChangeFst B S hS i₀ D U₀ f₀ j)
      (stageBaseChangeSnd B S hS i₀ D U₀ f₀ j) (D.map j.hom) f₀ :=
  IsPullback.of_hasPullback _ _

/-- The projections of the base changes to their stages commute with the transition morphisms. -/
theorem stageBaseChangeDiagram_map_comp_fst {j k : Over i₀} (g : j ⟶ k) :
    (stageBaseChangeDiagram B S hS i₀ D U₀ f₀).map g ≫
        stageBaseChangeFst B S hS i₀ D U₀ f₀ k =
      stageBaseChangeFst B S hS i₀ D U₀ f₀ j ≫ D.map g.left := by
  dsimp [stageBaseChangeFst, Over.pullback, Over.post]
  exact pullback.lift_fst _ _ _

/-- The projections of the base changes to `U₀` commute with the transition morphisms. -/
theorem stageBaseChangeDiagram_map_comp_snd {j k : Over i₀} (g : j ⟶ k) :
    (stageBaseChangeDiagram B S hS i₀ D U₀ f₀).map g ≫
        stageBaseChangeSnd B S hS i₀ D U₀ f₀ k =
      stageBaseChangeSnd B S hS i₀ D U₀ f₀ j := by
  dsimp [stageBaseChangeSnd, Over.pullback, Over.post]
  exact pullback.lift_snd _ _ _

/-- The Yoneda embedding of the big affine site of `S`. -/
abbrev affineYoneda : BigAffineFppf B S hS ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u :=
  BigAffineFppf.inclusion B S hS ⋙ yoneda

/-- A system of affine objects of the big fppf site of `S` that represents the base changes of
`f₀ : U₀ ⟶ D i₀` to the stages over `i₀`. -/
structure AffineChartSystem where
  /-- The system of affine objects. -/
  diagram : Over i₀ ⥤ BigAffineFppf B S hS
  /-- It represents the base changes of `f₀`. -/
  iso : diagram ⋙ affineYoneda B S hS ≅ stageBaseChangeDiagram B S hS i₀ D U₀ f₀

/-- The chart system of a system with affine transition morphisms. -/
noncomputable def affineChartSystem
    (hAffine : ∀ {i j : I} (f : i ⟶ j), IsAffineHom B S hS (D.map f)) :
    AffineChartSystem B S hS i₀ D U₀ f₀ :=
  have hess : ∀ k : Over i₀, (affineYoneda B S hS).essImage
      ((stageBaseChangeDiagram B S hS i₀ D U₀ f₀).obj k) := fun k ↦
    let ⟨A, _, _, hpb⟩ := hAffine k.hom U₀ f₀
    ⟨A, ⟨hpb.isoPullback⟩⟩
  ⟨Functor.essImage.liftFunctor _ (affineYoneda B S hS) hess,
    Functor.essImage.liftFunctorCompIso _ (affineYoneda B S hS) hess⟩

/-- The representable morphisms of presheaves whose base changes to schemes are étale; reducible,
so that the lemmas on `MorphismProperty.presheaf` apply. -/
abbrev representableEtale : MorphismProperty ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
  (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS)).presheaf

/-- The representable morphisms of presheaves whose base changes to schemes are surjective;
reducible, so that the lemmas on `MorphismProperty.presheaf` apply. -/
abbrev representableSurjective : MorphismProperty ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
  (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS)).presheaf

namespace AffineChartSystem

variable {B S hS i₀ D U₀ f₀} (C : AffineChartSystem B S hS i₀ D U₀ f₀)

/-- A chart system as a system of objects of the big fppf site of `S`. -/
abbrev siteDiagram : Over i₀ ⥤ BigFppfOver B S hS :=
  C.diagram ⋙ BigAffineFppf.inclusion B S hS

/-- A chart system as a system of schemes. -/
abbrev schemeDiagram : Over i₀ ⥤ Scheme.{u} :=
  C.siteDiagram ⋙ BigFppfOver.toScheme B S hS

/-- A chart is affine. -/
theorem isAffine_obj (j : Over i₀) : IsAffine (C.schemeDiagram.obj j) :=
  (C.diagram.obj j).property

/-- The transition morphisms of a chart system are affine. -/
theorem isAffineHom_map {j k : Over i₀} (g : j ⟶ k) :
    _root_.AlgebraicGeometry.IsAffineHom (C.schemeDiagram.map g) :=
  have := C.isAffine_obj j
  have := C.isAffine_obj k
  isAffineHom_of_isAffine _

/-- The projection of a chart to its stage. -/
noncomputable def stageMap (j : Over i₀) :
    (C.siteDiagram ⋙ yoneda).obj j ⟶ D.obj j.left :=
  C.iso.hom.app j ≫ stageBaseChangeFst B S hS i₀ D U₀ f₀ j

/-- The projection of a chart to `U₀`. -/
noncomputable def baseMap (j : Over i₀) :
    (C.siteDiagram ⋙ yoneda).obj j ⟶ yoneda.obj ((BigAffineFppf.inclusion B S hS).obj U₀) :=
  C.iso.hom.app j ≫ stageBaseChangeSnd B S hS i₀ D U₀ f₀ j

/-- A chart is the fibre product of its stage and `U₀` over `D i₀`. -/
theorem isPullback (j : Over i₀) :
    IsPullback (C.stageMap j) (C.baseMap j) (D.map j.hom) f₀ :=
  (isPullback_stageBaseChange B S hS i₀ D U₀ f₀ j).of_iso' (C.iso.app j) (Iso.refl _)
    (Iso.refl _) (Iso.refl _) (by simp [stageMap]) (by simp [baseMap]) (by simp) (by simp)

/-- The projection of a chart to `U₀`, as a morphism of the site. -/
noncomputable def toChart (j : Over i₀) :
    C.siteDiagram.obj j ⟶ (BigAffineFppf.inclusion B S hS).obj U₀ :=
  yoneda.preimage (C.baseMap j)

/-- `toChart` represents `baseMap`. -/
@[simp]
theorem yoneda_map_toChart (j : Over i₀) : yoneda.map (C.toChart j) = C.baseMap j :=
  yoneda.map_preimage _

/-- The transition morphisms commute with the projections to the stages. -/
theorem stageMap_naturality {j k : Over i₀} (g : j ⟶ k) :
    yoneda.map (C.siteDiagram.map g) ≫ C.stageMap k = C.stageMap j ≫ D.map g.left := by
  have h : yoneda.map (C.siteDiagram.map g) ≫ C.iso.hom.app k =
      C.iso.hom.app j ≫ (stageBaseChangeDiagram B S hS i₀ D U₀ f₀).map g :=
    C.iso.hom.naturality g
  rw [stageMap, stageMap, Category.assoc, ← stageBaseChangeDiagram_map_comp_fst, ← Category.assoc,
    h, Category.assoc]

/-- The transition morphisms commute with the projections to `U₀`. -/
theorem baseMap_naturality {j k : Over i₀} (g : j ⟶ k) :
    yoneda.map (C.siteDiagram.map g) ≫ C.baseMap k = C.baseMap j := by
  have h : yoneda.map (C.siteDiagram.map g) ≫ C.iso.hom.app k =
      C.iso.hom.app j ≫ (stageBaseChangeDiagram B S hS i₀ D U₀ f₀).map g :=
    C.iso.hom.naturality g
  rw [baseMap, baseMap, ← stageBaseChangeDiagram_map_comp_snd (g := g), ← Category.assoc, h,
    Category.assoc]

/-- `baseMap_naturality` in the site. -/
theorem map_comp_toChart {j k : Over i₀} (g : j ⟶ k) :
    C.siteDiagram.map g ≫ C.toChart k = C.toChart j := by
  apply yoneda.map_injective
  rw [yoneda.map_comp, yoneda_map_toChart, yoneda_map_toChart, baseMap_naturality]

/-- A chart system as a system over `U₀`. -/
noncomputable def overDiagram : Over i₀ ⥤ Over ((BigAffineFppf.inclusion B S hS).obj U₀) :=
  Over.lift C.siteDiagram
    { app := C.toChart
      naturality := fun _ _ g ↦ (C.map_comp_toChart g).trans (Category.comp_id _).symm }

end AffineChartSystem

end Diagram

/-! ### The limit of a chart system -/

section LimitBridge

variable {I : Type u} [Category.{u} I] {i₀ : I}
  {D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U₀ : BigAffineFppf B S hS}
  {f₀ : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj U₀) ⟶ D.obj i₀}

variable (i₀ D U₀ f₀) in
/-- The base change of `f₀` to the limit of `D`, as a cone over the base changes to the stages. -/
noncomputable abbrev stageBaseChangeCone : Cone (stageBaseChangeDiagram B S hS i₀ D U₀ f₀) :=
  (Over.forget (yoneda.obj ((BigAffineFppf.inclusion B S hS).obj U₀))).mapCone
    ((Over.pullback f₀).mapCone ((limit.cone D).overPost i₀))

variable (i₀ D U₀ f₀) in
/-- The projection of the base change of `f₀` to the limit of `D`. -/
noncomputable def stageBaseChangeConeFst :
    (stageBaseChangeCone B S hS i₀ D U₀ f₀).pt ⟶ limit D :=
  pullback.fst (limit.π D i₀) f₀

variable (i₀ D U₀ f₀) in
/-- The projection of the base change of `f₀` to `U₀`. -/
noncomputable def stageBaseChangeConeSnd :
    (stageBaseChangeCone B S hS i₀ D U₀ f₀).pt ⟶
      yoneda.obj ((BigAffineFppf.inclusion B S hS).obj U₀) :=
  pullback.snd (limit.π D i₀) f₀

/-- The vertex of the cone is the fibre product of `limit D` and `U₀` over `D i₀`. -/
theorem isPullback_stageBaseChangeCone :
    IsPullback (stageBaseChangeConeFst B S hS i₀ D U₀ f₀)
      (stageBaseChangeConeSnd B S hS i₀ D U₀ f₀) (limit.π D i₀) f₀ :=
  IsPullback.of_hasPullback _ _

/-- The projections of the cone to a stage through its base change and through `limit D` agree. -/
theorem stageBaseChangeCone_π_comp_fst (j : Over i₀) :
    (stageBaseChangeCone B S hS i₀ D U₀ f₀).π.app j ≫
        stageBaseChangeFst B S hS i₀ D U₀ f₀ j =
      stageBaseChangeConeFst B S hS i₀ D U₀ f₀ ≫ limit.π D j.left := by
  dsimp [stageBaseChangeFst, stageBaseChangeConeFst, Over.pullback, Over.post, Cone.overPost]
  simp only [Over.homMk_left, pullback.lift_fst]

/-- The projection of the cone to `U₀` factors through each base change. -/
theorem stageBaseChangeCone_π_comp_snd (j : Over i₀) :
    (stageBaseChangeCone B S hS i₀ D U₀ f₀).π.app j ≫
        stageBaseChangeSnd B S hS i₀ D U₀ f₀ j =
      stageBaseChangeConeSnd B S hS i₀ D U₀ f₀ := by
  dsimp [stageBaseChangeSnd, stageBaseChangeConeSnd, Over.pullback, Over.post, Cone.overPost]
  simp only [Over.homMk_left, pullback.lift_snd]

namespace AffineChartSystem

variable {B S hS}

/-- A limit of a chart system in the big fppf site of `S`, with an isomorphism to the base change
of `f₀` to the limit of `D`. -/
structure LimitBridge (C : AffineChartSystem B S hS i₀ D U₀ f₀) where
  /-- The cone in the site. -/
  cone : Cone C.siteDiagram
  /-- It is a limit. -/
  isLimit : IsLimit cone
  /-- Its schemes are a limit. -/
  schemeIsLimit : IsLimit ((BigFppfOver.toScheme B S hS).mapCone cone)
  /-- The limit represents the base change of `f₀` to the limit of `D`. -/
  iso : yoneda.obj cone.pt ≅ (stageBaseChangeCone B S hS i₀ D U₀ f₀).pt
  /-- The isomorphism commutes with the projections to the stages. -/
  iso_comp_π : ∀ j : Over i₀,
    iso.hom ≫ (stageBaseChangeCone B S hS i₀ D U₀ f₀).π.app j =
      yoneda.map (cone.π.app j) ≫ C.iso.hom.app j

namespace LimitBridge

variable {C : AffineChartSystem B S hS i₀ D U₀ f₀} (L : LimitBridge C)

/-- The projection of the limit of the chart system to the limit of `D`. -/
noncomputable def toLimit : yoneda.obj L.cone.pt ⟶ limit D :=
  L.iso.hom ≫ stageBaseChangeConeFst B S hS i₀ D U₀ f₀

/-- The projection of the limit of the chart system to `U₀`. -/
noncomputable def toBase :
    yoneda.obj L.cone.pt ⟶ yoneda.obj ((BigAffineFppf.inclusion B S hS).obj U₀) :=
  L.iso.hom ≫ stageBaseChangeConeSnd B S hS i₀ D U₀ f₀

/-- The limit of the chart system is the fibre product of `limit D` and `U₀` over `D i₀`. -/
theorem isPullback : IsPullback L.toLimit L.toBase (limit.π D i₀) f₀ :=
  (isPullback_stageBaseChangeCone B S hS).of_iso' L.iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by rw [Iso.refl_hom, Category.comp_id, toLimit])
    (by rw [Iso.refl_hom, Category.comp_id, toBase]) (by simp) (by simp)

/-- The projections of the limit to a stage through the chart and through `limit D` agree. -/
@[reassoc]
theorem toLimit_comp_limitπ (j : Over i₀) :
    L.toLimit ≫ limit.π D j.left = yoneda.map (L.cone.π.app j) ≫ C.stageMap j := by
  change (L.iso.hom ≫ stageBaseChangeConeFst B S hS i₀ D U₀ f₀) ≫ limit.π D j.left =
    yoneda.map (L.cone.π.app j) ≫ C.iso.hom.app j ≫ stageBaseChangeFst B S hS i₀ D U₀ f₀ j
  rw [Category.assoc, ← stageBaseChangeCone_π_comp_fst B S hS, ← Category.assoc,
    L.iso_comp_π j, Category.assoc]

/-- The projection of the limit to `U₀` factors through each chart. -/
@[reassoc]
theorem baseMap_comp (j : Over i₀) :
    yoneda.map (L.cone.π.app j) ≫ C.baseMap j = L.toBase := by
  change yoneda.map (L.cone.π.app j) ≫ C.iso.hom.app j ≫
      stageBaseChangeSnd B S hS i₀ D U₀ f₀ j =
    L.iso.hom ≫ stageBaseChangeConeSnd B S hS i₀ D U₀ f₀
  rw [← Category.assoc, ← L.iso_comp_π j, Category.assoc, stageBaseChangeCone_π_comp_snd B S hS]

/-- The projection of the limit to `U₀`, as a morphism of the site. -/
noncomputable def toChart : L.cone.pt ⟶ (BigAffineFppf.inclusion B S hS).obj U₀ :=
  yoneda.preimage L.toBase

/-- `toChart` represents `toBase`. -/
@[simp]
theorem yoneda_map_toChart : yoneda.map L.toChart = L.toBase :=
  yoneda.map_preimage _

/-- The projections of the limit to `U₀` directly and through a chart agree. -/
theorem π_comp_toChart (j : Over i₀) : L.cone.π.app j ≫ C.toChart j = L.toChart := by
  apply yoneda.map_injective
  rw [yoneda.map_comp, C.yoneda_map_toChart, yoneda_map_toChart, baseMap_comp]

/-- The limit of a chart system as a cone over `U₀`. -/
noncomputable def overCone : Cone C.overDiagram :=
  Over.liftCone C.siteDiagram _ L.cone L.toChart L.π_comp_toChart

/-- The limit of a chart system is the fibre product of `limit D` and a chart over its stage. -/
theorem isPullback_stage (j : Over i₀) :
    IsPullback L.toLimit (yoneda.map (L.cone.π.app j)) (limit.π D j.left) (C.stageMap j) := by
  refine IsPullback.of_bot (t := C.isPullback j) (p := L.toLimit_comp_limitπ j) ?_
  simpa only [baseMap_comp, limit.w] using L.isPullback

/-- The limit of a chart system is affine. -/
theorem isAffine_pt : IsAffine ((BigFppfOver.toScheme B S hS).obj L.cone.pt) := by
  have : ∀ j, IsAffine (C.schemeDiagram.obj j) := C.isAffine_obj
  exact Scheme.isAffine_of_isLimit _ L.schemeIsLimit

end LimitBridge

/-! ### Existence of the limit -/

/-- The chart system of a system that is small for the site is small. -/
theorem isSiteSmallDiagram_siteDiagram (C : AffineChartSystem B S hS i₀ D U₀ f₀)
    (hb : Space.IsSiteSmall B S hS D) : BigFppfOver.IsSiteSmallDiagram C.siteDiagram := by
  rcases hb with ⟨hSize, hHomSize⟩ | hmono
  · exact .of_lt_cof (mk_over_lt B.aleph0_lt_cutoff_cof hSize hHomSize i₀)
  refine BigFppfOver.IsSiteSmallDiagram.of_mono_yoneda C.iso
    ((BigAffineFppf.inclusion B S hS).obj U₀) (stageBaseChangeSnd B S hS i₀ D U₀ f₀)
    (stageBaseChangeDiagram_map_comp_snd B S hS i₀ D U₀ f₀) (fun j ↦ ?_)
  have : Mono (D.map j.hom) := hmono j.hom
  exact (isPullback_stageBaseChange B S hS i₀ D U₀ f₀ j).mono_snd_of_mono

/-- The limit of a chart system is in the site if the limits of the affine base changes of `D` are.
-/
theorem limitInSite_of_siteContainsBaseChangeLimits
    (C : AffineChartSystem B S hS i₀ D U₀ f₀) (hconv : SiteContainsBaseChangeLimits B S hS D) :
    BigFppfOver.LimitInSite C.siteDiagram :=
  hconv i₀ U₀ f₀ C.diagram C.iso

variable [IsCofiltered I]

/-- The limit of a chart system whose limit is in the site. -/
@[stacks 07SF "limit of the affine charts at a stage"]
noncomputable def limitBridgeOfLimitInSite (C : AffineChartSystem B S hS i₀ D U₀ f₀)
    (hL : BigFppfOver.LimitInSite C.siteDiagram) : LimitBridge C :=
  have := BigFppfOver.hasLimit_of_isAffine_of_limitInSite C.siteDiagram C.isAffine_obj hL
  have := BigFppfOver.preservesLimit_toScheme_of_limitInSite C.siteDiagram C.isAffine_obj hL
  let h : IsLimit ((Cone.postcompose C.iso.hom).obj (yoneda.mapCone (limit.cone C.siteDiagram))) :=
    (IsLimit.postcomposeHomEquiv C.iso (yoneda.mapCone (limit.cone C.siteDiagram))).symm
      (isLimitOfPreserves yoneda (limit.isLimit C.siteDiagram))
  { cone := limit.cone C.siteDiagram
    isLimit := limit.isLimit C.siteDiagram
    schemeIsLimit :=
      isLimitOfPreserves (BigFppfOver.toScheme B S hS) (limit.isLimit C.siteDiagram)
    iso := h.conePointUniqueUpToIso (isLimitPullbackLimitOverPost B S hS D i₀ f₀)
    iso_comp_π := fun j ↦ h.conePointUniqueUpToIso_hom_comp _ j }

/-- The limit of a chart system of a system that is small for the site. -/
@[stacks 07SF "limit of the affine charts at a stage"]
noncomputable def limitBridgeOfIsSiteSmall (C : AffineChartSystem B S hS i₀ D U₀ f₀)
    (hb : Space.IsSiteSmall B S hS D) : LimitBridge C :=
  C.limitBridgeOfLimitInSite ((C.isSiteSmallDiagram_siteDiagram hb).limitInSite C.isAffine_obj)

/-- The limit of a chart system, if the index of `D` has fewer objects than the cofinality of the
cutoff, and fewer morphisms between any two. -/
@[stacks 07SF "limit of the affine charts at a stage"]
noncomputable def limitBridge (C : AffineChartSystem B S hS i₀ D U₀ f₀)
    (hSize : #I < B.cutoff.ord.cof) (hHomSize : ∀ i j : I, #(i ⟶ j) < B.cutoff.ord.cof) :
    LimitBridge C :=
  C.limitBridgeOfIsSiteSmall (.of_lt_cof hSize hHomSize)

/-- The limit of a chart system, if the index of `D` has fewer objects than the cutoff, the numbers
of morphisms have a bound below the cutoff, and so have the sizes of the base changes. -/
noncomputable def limitBridgeOfBaseChangeSizeBounded (C : AffineChartSystem B S hS i₀ D U₀ f₀)
    {ν : Cardinal.{u}} (hSize : #I < B.cutoff) (hν : ν < B.cutoff)
    (hHomSize : ∀ i j : I, #(i ⟶ j) ≤ ν) (hB : BaseChangeSizeBounded B S hS D) : LimitBridge C :=
  have hμ := (hB i₀ _ f₀).choose_spec
  C.limitBridgeOfLimitInSite <| BigFppfOver.limitInSite_of_size_le C.siteDiagram C.isAffine_obj
    (mk_over_lt_of_mk_hom_le B.aleph0_lt_cutoff hSize hν hHomSize i₀) hμ.1
    fun j ↦ hμ.2 j _ (C.stageMap j) (C.baseMap j) (C.isPullback j)

end AffineChartSystem

end LimitBridge

end AlgebraicGeometry.Space
