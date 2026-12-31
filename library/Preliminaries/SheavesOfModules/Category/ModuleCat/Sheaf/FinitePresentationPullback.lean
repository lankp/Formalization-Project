/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FinitePresentationPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.Tags.StacksAttribute

/-!
# The inverse image of a module of finite presentation

## Main definitions

* `DCAG.SheafOfModules.pullbackPresentation`: the inverse image of a presentation along a functor
  that sends the structure sheaf to the structure sheaf.
* `DCAG.SheafOfModules.pullbackOverFunctorIso`: the restriction of `f^* G` to `f⁻¹ V` is the inverse
  image of the restriction of `G` to `V`.
* `DCAG.SheafOfModules.pullbackOverPresentation`: a presentation of `G` over `V` gives one of `f^*
  G` over `f⁻¹ V`.

## Main results

* `DCAG.SheafOfModules.modulePullback_isFinitePresentation`: the inverse image of a module of finite
  presentation is of finite presentation.

## References

* [Stacks Project, Tag 01BQ](https://stacks.math.columbia.edu/tag/01BQ)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SheafOfModules TopologicalSpace

universe u

namespace DCAG.SheafOfModules

open RingedSpaceModuleAdjunction

/-- The inverse image of a presentation along a functor that sends the structure sheaf to the
structure sheaf. -/
noncomputable def pullbackPresentation
    {C D : Type u} [Category C] [Category D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {F : C ⥤ D} [Functor.IsContinuous F J K]
    {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
    (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
    [(_root_.SheafOfModules.pushforward φ).IsRightAdjoint] [F.Final]
    [HasWeakSheafify J AddCommGrpCat.{u}] [HasWeakSheafify K AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {M : _root_.SheafOfModules.{u} S} (P : M.Presentation) :
    ((_root_.SheafOfModules.pullback φ).obj M).Presentation :=
  P.map (_root_.SheafOfModules.pullback φ)
    (asIso (_root_.SheafOfModules.pullbackObjUnitToUnit φ)).symm

/-- The inverse images of a covering of `Y` cover `X`. -/
lemma preimage_opens_cover {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    {I : Type _} (V : I → Opens Y.carrier)
    (hV : (Opens.grothendieckTopology Y.carrier).CoversTop V) :
    (Opens.grothendieckTopology X.carrier).CoversTop
      (fun i ↦ (Opens.map f.hom.base).obj (V i)) := by
  rw [Opens.coversTop_iff] at hV ⊢
  change (iSup V) = ⊤ at hV
  change (iSup (fun i ↦ (Opens.map f.hom.base).obj (V i))) = ⊤
  calc
    iSup (fun i ↦ (Opens.map f.hom.base).obj (V i)) =
        (Opens.map f.hom.base).obj (iSup V) := (Opens.map_iSup _ _).symm
    _ = ⊤ := by rw [hV, Opens.map_top]

/-- The functor `f⁻¹` from the open subsets of `V` to those of `f⁻¹ V` is continuous. -/
instance overMap_isContinuous {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (V : Opens Y.carrier) :
    (Over.post (Opens.map f.hom.base) (X := V)).IsContinuous
      ((Opens.grothendieckTopology Y.carrier).over V)
      ((Opens.grothendieckTopology X.carrier).over ((Opens.map f.hom.base).obj V)) := by
  let F := Opens.map f.hom.base
  have : RepresentablyFlat F := inferInstance
  have : PreservesFiniteLimits F := CategoryTheory.preservesFiniteLimits_of_flat F
  have : Limits.HasPullbacks (Opens Y.carrier) := inferInstance
  have : Limits.PreservesLimitsOfShape Limits.WalkingCospan F := inferInstance
  have : F.PreservesOneHypercovers (Opens.grothendieckTopology Y.carrier)
      (Opens.grothendieckTopology X.carrier) :=
    Functor.PreservesOneHypercovers.of_coverPreserving (coverPreserving_opens_map _)
  have : (Over.post F (X := V)).PreservesOneHypercovers
      ((Opens.grothendieckTopology Y.carrier).over V)
      ((Opens.grothendieckTopology X.carrier).over (F.obj V)) := inferInstance
  infer_instance

/-- The homomorphism of structure sheaves of `f` over `V`. -/
noncomputable def overStructureSheafHom {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (V : Opens Y.carrier) :
    (structureSheafRing Y).over V ⟶
    (((Over.post (Opens.map f.hom.base) (X := V)).sheafPushforwardContinuous RingCat
      ((Opens.grothendieckTopology Y.carrier).over V)
      ((Opens.grothendieckTopology X.carrier).over ((Opens.map f.hom.base).obj V))).obj
        ((structureSheafRing X).over ((Opens.map f.hom.base).obj V))) :=
  ((Over.forget V).sheafPushforwardContinuous RingCat
    ((Opens.grothendieckTopology Y.carrier).over V)
    (Opens.grothendieckTopology Y.carrier)).map (structureSheafHom f)

/-- The inverse image of modules from `V` to `f⁻¹ V`. -/
noncomputable def pullbackOverFunctor {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) (V : Opens Y.carrier) :
    _root_.SheafOfModules ((structureSheafRing Y).over V) ⥤
      _root_.SheafOfModules ((structureSheafRing X).over ((Opens.map f.hom.base).obj V)) := by
  letI : (PresheafOfModules.pushforward (overStructureSheafHom f V).hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  letI : (_root_.SheafOfModules.pushforward (overStructureSheafHom f V)).IsRightAdjoint :=
    _root_.SheafOfModules.instIsRightAdjointPushforward _
  exact _root_.SheafOfModules.pullback (overStructureSheafHom f V)

/-- Intersection with `V` followed by `f⁻¹` is `f⁻¹` followed by intersection with `f⁻¹ V`. -/
noncomputable def siteBaseChangeIso {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (V : Opens Y.carrier) :
    (Over.star V ⋙ Over.post (Opens.map f.hom.base)) ≅
      (Opens.map f.hom.base ⋙ Over.star ((Opens.map f.hom.base).obj V)) := by
  refine NatIso.ofComponents (fun W ↦ Over.isoMk (eqToIso ?_)) ?_
  · ext x
    simp
  · intro W W' g
    ext
    exact Subsingleton.elim _ _

/-- The functor `W ↦ f⁻¹ (V ∩ W)` into the open subsets of `f⁻¹ V` is continuous. -/
instance star_comp_post_isContinuous {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) (V : Opens Y.carrier) :
    (Over.star V ⋙ Over.post (Opens.map f.hom.base)).IsContinuous
      (Opens.grothendieckTopology Y.carrier)
      ((Opens.grothendieckTopology X.carrier).over ((Opens.map f.hom.base).obj V)) :=
  Functor.isContinuous_comp _ _ _ ((Opens.grothendieckTopology Y.carrier).over V) _

/-- The functor `W ↦ f⁻¹ V ∩ f⁻¹ W` into the open subsets of `f⁻¹ V` is continuous. -/
instance map_comp_star_isContinuous {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) (V : Opens Y.carrier) :
    (Opens.map f.hom.base ⋙ Over.star ((Opens.map f.hom.base).obj V)).IsContinuous
      (Opens.grothendieckTopology Y.carrier)
      ((Opens.grothendieckTopology X.carrier).over ((Opens.map f.hom.base).obj V)) :=
  Functor.isContinuous_comp _ _ _ (Opens.grothendieckTopology X.carrier) _

/-- The homomorphism from `𝒪_Y` to the direct image of `𝒪_{f⁻¹ V}`, by way of `V`. -/
noncomputable def structureSheafHomOverLeft {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (V : Opens Y.carrier) :
    structureSheafRing Y ⟶ ((Over.star V ⋙ Over.post (Opens.map f.hom.base)
      ).sheafPushforwardContinuous RingCat (Opens.grothendieckTopology Y.carrier)
        ((Opens.grothendieckTopology X.carrier).over ((Opens.map f.hom.base).obj V))).obj
          ((structureSheafRing X).over ((Opens.map f.hom.base).obj V)) :=
  _root_.SheafOfModules.pushforwardOver (R := structureSheafRing Y) V ≫
    ((Over.star V).sheafPushforwardContinuous RingCat (Opens.grothendieckTopology Y.carrier)
      ((Opens.grothendieckTopology Y.carrier).over V)).map (overStructureSheafHom f V)

/-- The homomorphism from `𝒪_Y` to the direct image of `𝒪_{f⁻¹ V}`, by way of `X`. -/
noncomputable def structureSheafHomOverRight {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (V : Opens Y.carrier) :
    structureSheafRing Y ⟶ ((Opens.map f.hom.base ⋙ Over.star ((Opens.map f.hom.base).obj V)
      ).sheafPushforwardContinuous RingCat (Opens.grothendieckTopology Y.carrier)
        ((Opens.grothendieckTopology X.carrier).over ((Opens.map f.hom.base).obj V))).obj
          ((structureSheafRing X).over ((Opens.map f.hom.base).obj V)) :=
  structureSheafHom f ≫
    ((Opens.map f.hom.base).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology Y.carrier) (Opens.grothendieckTopology X.carrier)).map
        (_root_.SheafOfModules.pushforwardOver (R := structureSheafRing X)
          ((Opens.map f.hom.base).obj V))

/-- The two homomorphisms from `𝒪_Y` to the direct image of `𝒪_{f⁻¹ V}` agree. -/
theorem structureSheafHomOverLeft_comp {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (V : Opens Y.carrier) :
    structureSheafHomOverLeft f V ≫
        (Functor.sheafPushforwardContinuousNatTrans (siteBaseChangeIso f V).symm.hom RingCat
          (Opens.grothendieckTopology Y.carrier)
          ((Opens.grothendieckTopology X.carrier).over ((Opens.map f.hom.base).obj V))).app
            ((structureSheafRing X).over ((Opens.map f.hom.base).obj V)) =
      structureSheafHomOverRight f V := by
  ext W x
  let g : V ⨯ W.unop ⟶ W.unop := Limits.prod.snd
  let i := Over.Hom.left ((siteBaseChangeIso f V).inv.app W.unop)
  have hx : (structureSheafHom f).hom.app (Opposite.op (V ⨯ W.unop))
        ((structureSheafRing Y).obj.map g.op x) =
      (structureSheafRing X).obj.map ((opensMap f).map g).op
        ((structureSheafHom f).hom.app (Opposite.op W.unop) x) :=
    ConcreteCategory.congr_hom ((structureSheafHom f).hom.naturality g.op) x
  exact (congrArg ((structureSheafRing X).obj.map i.op) hx).trans
    (ConcreteCategory.congr_hom ((structureSheafRing X).obj.map_comp _ i.op).symm _)

/-- The direct image from `f⁻¹ V` to `Y` over `V` is that over `X`. -/
noncomputable def pushforwardBaseChangeIso {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (V : Opens Y.carrier) :
    _root_.SheafOfModules.pushforward (overStructureSheafHom f V) ⋙
      _root_.SheafOfModules.pushforward
        (_root_.SheafOfModules.pushforwardOver (R := structureSheafRing Y) V) ≅
    _root_.SheafOfModules.pushforward (_root_.SheafOfModules.pushforwardOver
      (R := structureSheafRing X) ((Opens.map f.hom.base).obj V)) ⋙
      _root_.SheafOfModules.pushforward (structureSheafHom f) :=
  _root_.SheafOfModules.pushforwardComp.{u} _ _ ≪≫
    _root_.SheafOfModules.pushforwardCongr₂.{u} (structureSheafHomOverLeft f V)
      (siteBaseChangeIso f V).symm (structureSheafHomOverLeft_comp f V) ≪≫
    (_root_.SheafOfModules.pushforwardComp.{u} (structureSheafHom f) _).symm

/-- The restriction of `f^* G` to `f⁻¹ V` is the inverse image of the restriction of `G` to `V`. -/
noncomputable def pullbackOverFunctorIso {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (V : Opens Y.carrier) :
    _root_.SheafOfModules.pushforward (𝟙 ((structureSheafRing Y).over V)) ⋙
        pullbackOverFunctor f V ≅
      modulePullback f ⋙
        _root_.SheafOfModules.pushforward
          (𝟙 ((structureSheafRing X).over ((Opens.map f.hom.base).obj V))) := by
  let U := (Opens.map f.hom.base).obj V
  letI : (PresheafOfModules.pushforward (overStructureSheafHom f V).hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  letI : (_root_.SheafOfModules.pushforward (overStructureSheafHom f V)).IsRightAdjoint :=
    _root_.SheafOfModules.instIsRightAdjointPushforward _
  let adj₁ := (_root_.SheafOfModules.overPushforwardOverAdj (R := structureSheafRing Y) V).comp
    (_root_.SheafOfModules.pullbackPushforwardAdjunction (overStructureSheafHom f V))
  let adj₂ := (modulePullbackPushforwardAdjunction f).comp
    (_root_.SheafOfModules.overPushforwardOverAdj (R := structureSheafRing X) U)
  exact adj₁.leftAdjointUniq (adj₂.ofNatIsoRight (pushforwardBaseChangeIso f V).symm)

/-- The functor `Over.post G` is final. -/
instance post_final {C D : Type _} [Category C] [Category D]
    (G : C ⥤ D) (x : C) : (Over.post G (X := x)).Final := by
  refine ⟨fun d ↦ ?_⟩
  let top : Over x := Over.mk (𝟙 x)
  let t : StructuredArrow d (Over.post G (X := x)) :=
    StructuredArrow.mk (Over.homMk (U := d) (V := (Over.post G).obj top) d.hom (by
      change d.hom ≫ G.map (𝟙 x) = d.hom
      simp))
  have : Nonempty (StructuredArrow d (Over.post G (X := x))) := ⟨t⟩
  apply IsConnected.of_induct (j₀ := t)
  intro p hp h j
  let q : j.right ⟶ top := Over.homMk j.right.hom (by
    change j.right.hom ≫ 𝟙 x = j.right.hom
    simp)
  exact (h (StructuredArrow.homMk q (by
    apply Over.OverMorphism.ext
    change j.hom.left ≫ G.map j.right.hom = d.hom
    exact Over.w j.hom))).mpr hp

/-- A presentation of `G` over `V` gives one of `f^* G` over `f⁻¹ V`. -/
noncomputable def pullbackOverPresentation {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (G : _root_.SheafOfModules.{u} (structureSheafRing Y)) (V : Opens Y.carrier)
    (P : (G.over V).Presentation) :
    (((modulePullback f).obj G).over ((Opens.map f.hom.base).obj V)).Presentation := by
  let ψ := overStructureSheafHom f V
  let F := Over.post (Opens.map f.hom.base) (X := V)
  haveI : F.IsContinuous
      ((Opens.grothendieckTopology Y.carrier).over V)
      ((Opens.grothendieckTopology X.carrier).over ((Opens.map f.hom.base).obj V)) :=
    overMap_isContinuous f V
  haveI : F.Final := post_final (Opens.map f.hom.base) V
  letI : (PresheafOfModules.pushforward ψ.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  letI : (_root_.SheafOfModules.pushforward ψ).IsRightAdjoint :=
    _root_.SheafOfModules.instIsRightAdjointPushforward _
  let e := pullbackOverFunctorIso f V
  have he : IsIso (e.app G).hom := (e.app G).isIso_hom
  exact @_root_.SheafOfModules.Presentation.ofIsIso _ _ _ _ _ _ _ _ (e.app G).hom
    he (pullbackPresentation ψ P)

/-- The presentation `pullbackOverPresentation` is finite if the given one is. -/
private theorem pullback_over_presentation_isFinite {X Y : RingedSpace.{u, u}}
    (f : X ⟶ Y) (G : _root_.SheafOfModules.{u} (structureSheafRing Y)) (V : Opens Y.carrier)
    (P : (G.over V).Presentation) [P.IsFinite] :
    (pullbackOverPresentation f G V P).IsFinite := by
  let _ : (PresheafOfModules.pushforward (overStructureSheafHom f V).hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  let _ : (_root_.SheafOfModules.pushforward (overStructureSheafHom f V)).IsRightAdjoint :=
    _root_.SheafOfModules.instIsRightAdjointPushforward _
  have : (pullbackPresentation (overStructureSheafHom f V) P).IsFinite := by
    unfold pullbackPresentation
    constructor <;> refine ⟨?_⟩
    · rw [Presentation.map_generators_I]
      exact (Presentation.IsFinite.isFiniteType_generators (p := P)).finite
    · rw [Presentation.map_relations_I]
      exact (Presentation.IsFinite.isFiniteType_relations (p := P)).finite
  change (Presentation.ofIsIso ((pullbackOverFunctorIso f V).app G).hom
    (pullbackPresentation (overStructureSheafHom f V) P)).IsFinite
  exact @instIsFiniteOfIsIso _ _ _ _ _ _ _ _ _ _ _ this

/-- The inverse image of a module of finite presentation is of finite presentation. -/
@[stacks 01BQ]
lemma modulePullback_isFinitePresentation {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (G : _root_.SheafOfModules.{u} (structureSheafRing Y)) [G.IsFinitePresentation] :
    ((modulePullback f).obj G).IsFinitePresentation := by
  obtain ⟨q, hq⟩ := _root_.SheafOfModules.IsFinitePresentation.exists_quasicoherentData G
  have : q.IsFinitePresentation := hq
  let q' : _root_.SheafOfModules.QuasicoherentData.{u, u, u, u} ((modulePullback f).obj G) := {
    I := q.I
    X := fun i ↦ (Opens.map f.hom.base).obj (q.X i)
    coversTop := preimage_opens_cover f q.X q.coversTop
    presentation := fun i ↦ pullbackOverPresentation f G (q.X i) (q.presentation i)
  }
  have hq' : q'.IsFinitePresentation := by
    constructor
    intro i
    exact pullback_over_presentation_isFinite f G (q.X i) (q.presentation i)
  constructor
  exact ⟨q', hq'⟩

/-- The inclusion of the sheaves of abelian groups on a slice of a slice of the site of open sets
into the presheaves is a right adjoint. Stated because the search for it is long. -/
instance isRightAdjoint_sheafToPresheaf_opensOverOver {T : Type u} [TopologicalSpace T]
    (W : Opens T) (Y : CategoryTheory.Over W) :
    (CategoryTheory.sheafToPresheaf (((Opens.grothendieckTopology T).over W).over Y)
      AddCommGrpCat.{u}).IsRightAdjoint := inferInstance

end DCAG.SheafOfModules

end
