/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleTargetModuleFMapRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.HomDescent
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.PairChartNaturality
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ChartSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartBaseChangeEtaleSquareComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleImageData
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackCompCoherence

/-!
# Morphisms of modules along a composite with an étale second factor

Let `a : X ⟶ Y` be a morphism of algebraic spaces and `p : Y ⟶ Z` a representable étale morphism.
Let `N` be an `𝒪_X`-module and `M` an `𝒪_Z`-module. Morphisms from `M` to `N` along `a ≫ p`
correspond to morphisms from `M|_Y` to `N` along `a`: every chart diagram over `a ≫ p` with chart
`W` of `Z` factors through the chart `W ×_Z Y` of `Y`.

## Main definitions

* `AlgebraicGeometry.Space.ChartDiagram.postcompTarget`: a chart diagram over `a` as a chart diagram
  over `a ≫ p`.
* `AlgebraicGeometry.Space.ChartDiagram.baseChangeTarget`: the base change along `p` of a chart
  diagram over `a ≫ p`.
* `AlgebraicGeometry.Space.moduleFMapEtaleRestrict`,
  `AlgebraicGeometry.Space.moduleFMapEtaleExtend`: the two directions of the correspondence.

## Main results

* `AlgebraicGeometry.Space.bijective_moduleFMapEtaleRestrict`: the statement above.

## References

* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03G3](https://stacks.math.columbia.edu/tag/03G3)
* [Stacks Project, Tag 03G4](https://stacks.math.columbia.edu/tag/03G4)
* [Stacks Project, Tag 03LP](https://stacks.math.columbia.edu/tag/03LP)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y Z : AlgebraicSpaces B S hS}

/-- The restriction of sections along the identity is the identity. -/
theorem val_map_id_apply {W : AlgebraicSpaces B S hS} (M : Modules.{u, u} B S hS W.1 W.2)
    (V : SmallEtale B S hS W.1) (x : M.val.obj (op V)) :
    M.val.map (𝟙 V).op x = x :=
  CategoryTheory.congr_fun (M.val.presheaf.map_id (op V)) x

/-- The morphism of the big fppf site underlying a morphism of étale charts. -/
theorem toOver_map_eq {W : AlgebraicSpaces B S hS} {U V : SmallEtale B S hS W.1} (i : U ⟶ V) :
    (SmallEtale.toOver B S hS W.1).map i = i.hom.left :=
  rfl

/-- The pullback of functions along `ψ` and then along `φ` is the pullback along `φ ≫ ψ`. -/
theorem chartDiagramPullback_comp_apply {U V W : BigFppfOver B S hS} (φ : U ⟶ V) (ψ : V ⟶ W)
    (r : (Scheme.Γ.obj (op ((BigFppfOver.toScheme B S hS).obj W)))) :
    ((forget₂ CommRingCat.{u} RingCat.{u}).map
          (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map φ).op))
        (((forget₂ CommRingCat.{u} RingCat.{u}).map
          (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map ψ).op)) r) =
      ((forget₂ CommRingCat.{u} RingCat.{u}).map
        (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map (φ ≫ ψ)).op)) r := by
  rw [CategoryTheory.Functor.map_comp, op_comp, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp]
  rfl

section Restrict

variable (a : X ⟶ Y) (p : Y ⟶ Z) (hp : IsEtale B S hS p.hom)
    (hrep : yoneda.relativelyRepresentable p.hom)

/-- A chart diagram over `a` as a chart diagram over `a ≫ p`: the chart of `Y` is composed with
`p`. -/
abbrev ChartDiagram.postcompTarget (e : ChartDiagram B S hS X.1 Y.1 a.hom) :
    ChartDiagram B S hS X.1 Z.1 (a ≫ p).hom where
  U := e.U
  V := (smallEtalePostcomp B S hS p hp).obj e.V
  g := e.g
  comm := by
    change e.U.1.hom ≫ a.hom ≫ p.hom = yoneda.map e.g ≫ e.V.1.hom ≫ p.hom
    rw [← Category.assoc, e.comm, Category.assoc]

/-- The base change `W ×_Z Y` along `p` of an étale chart `W` of `Z`, as an étale chart of `Y`. -/
noncomputable abbrev etaleBaseChangeChart (W : SmallEtale B S hS Z.1) : SmallEtale B S hS Y.1 :=
  ⟨CostructuredArrow.mk (hrep.fst W.1.hom),
    isEtaleChart_representablePullback B S hS p hrep W⟩

/-- The base change along `p` of a morphism of étale charts of `Z`. -/
noncomputable abbrev etaleBaseChangeChartMap {W W' : SmallEtale B S hS Z.1} (j : W' ⟶ W) :
    etaleBaseChangeChart B S hS p hrep W' ⟶ etaleBaseChangeChart B S hS p hrep W :=
  ObjectProperty.homMk (CostructuredArrow.homMk
    (hrep.lift (hrep.fst W'.1.hom) (hrep.snd W'.1.hom ≫ j.hom.left)
      (representablePullback_lift_cond B S hS p hrep j))
    (hrep.lift_fst (hrep.fst W'.1.hom) (hrep.snd W'.1.hom ≫ j.hom.left)
      (representablePullback_lift_cond B S hS p hrep j)))

/-- The morphism underlying `etaleBaseChangeChartMap` is the lift to the fibre product. -/
theorem toOver_map_etaleBaseChangeChartMap {W W' : SmallEtale B S hS Z.1} (j : W' ⟶ W) :
    (SmallEtale.toOver B S hS Y.1).map (etaleBaseChangeChartMap B S hS p hrep j) =
      hrep.lift (hrep.fst W'.1.hom) (hrep.snd W'.1.hom ≫ j.hom.left)
        (representablePullback_lift_cond B S hS p hrep j) :=
  rfl

/-- The projection `W ×_Z Y ⟶ W` as a morphism of étale charts of `Z`. -/
noncomputable abbrev etaleChartProjection (W : SmallEtale B S hS Z.1) :
    (smallEtalePostcomp B S hS p hp).obj (etaleBaseChangeChart B S hS p hrep W) ⟶ W :=
  ObjectProperty.homMk (CostructuredArrow.homMk (hrep.snd W.1.hom) (hrep.w W.1.hom).symm)

/-- The projection `W ×_Z Y ⟶ W` is natural in the chart `W`. -/
theorem etaleChartProjection_naturality {W W' : SmallEtale B S hS Z.1} (j : W' ⟶ W) :
    etaleChartProjection B S hS p hp hrep W' ≫ j =
      (smallEtalePostcomp B S hS p hp).map (etaleBaseChangeChartMap B S hS p hrep j) ≫
        etaleChartProjection B S hS p hp hrep W :=
  ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _
    (hrep.lift_snd (hrep.fst W'.1.hom) (hrep.snd W'.1.hom ≫ j.hom.left)
      (representablePullback_lift_cond B S hS p hrep j)).symm)

/-- The structure morphism of the chart of `X` composed with `a` and the vertical morphism of the
diagram agree over `Z`. -/
theorem baseChangeTarget_lift_cond (D : ChartDiagram B S hS X.1 Z.1 (a ≫ p).hom) :
    (D.U.1.hom ≫ a.hom) ≫ p.hom = yoneda.map D.g ≫ D.V.1.hom := by
  rw [Category.assoc]
  exact D.comm

/-- The chart diagram over `a` that a chart diagram over `a ≫ p` defines: the chart `W` of `Z` is
replaced by `W ×_Z Y`. -/
noncomputable abbrev ChartDiagram.baseChangeTarget
    (D : ChartDiagram B S hS X.1 Z.1 (a ≫ p).hom) :
    ChartDiagram B S hS X.1 Y.1 a.hom where
  U := D.U
  V := etaleBaseChangeChart B S hS p hrep D.V
  g := hrep.lift (D.U.1.hom ≫ a.hom) D.g (baseChangeTarget_lift_cond B S hS a p D)
  comm := (hrep.lift_fst (D.U.1.hom ≫ a.hom) D.g
    (baseChangeTarget_lift_cond B S hS a p D)).symm

/-- The vertical morphism of the base change of a diagram, composed with the projection, is the
vertical morphism of the diagram. -/
theorem baseChangeTarget_g_comp_projection
    (D : ChartDiagram B S hS X.1 Z.1 (a ≫ p).hom) :
    (D.baseChangeTarget B S hS a p hrep).g ≫
        (SmallEtale.toOver B S hS Z.1).map (etaleChartProjection B S hS p hp hrep D.V) =
      D.g :=
  hrep.lift_snd (D.U.1.hom ≫ a.hom) D.g (baseChangeTarget_lift_cond B S hS a p D)

/-- A morphism of chart diagrams over `a ≫ p` defines a morphism of their base changes. -/
theorem baseChangeTarget_g_naturality (D D' : ChartDiagram B S hS X.1 Z.1 (a ≫ p).hom)
    (i : D'.U ⟶ D.U) (j : D'.V ⟶ D.V)
    (hcond : (SmallEtale.toOver B S hS X.1).map i ≫ D.g =
      D'.g ≫ (SmallEtale.toOver B S hS Z.1).map j) :
    (SmallEtale.toOver B S hS X.1).map i ≫ (D.baseChangeTarget B S hS a p hrep).g =
      (D'.baseChangeTarget B S hS a p hrep).g ≫
        (SmallEtale.toOver B S hS Y.1).map (etaleBaseChangeChartMap B S hS p hrep j) := by
  rw [toOver_map_etaleBaseChangeChartMap B S hS p hrep j]
  refine hrep.hom_ext ?_ ?_
  · rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc,
      Category.assoc,
      hrep.lift_fst (hrep.fst D'.V.1.hom) (hrep.snd D'.V.1.hom ≫ j.hom.left)
        (representablePullback_lift_cond B S hS p hrep j),
      hrep.lift_fst (D.U.1.hom ≫ a.hom) D.g (baseChangeTarget_lift_cond B S hS a p D),
      hrep.lift_fst (D'.U.1.hom ≫ a.hom) D'.g (baseChangeTarget_lift_cond B S hS a p D'),
      ← Category.assoc, toOver_map_eq B S hS i, CostructuredArrow.w i.hom]
  · rw [Category.assoc, Category.assoc,
      hrep.lift_snd (D.U.1.hom ≫ a.hom) D.g (baseChangeTarget_lift_cond B S hS a p D),
      hrep.lift_snd (hrep.fst D'.V.1.hom) (hrep.snd D'.V.1.hom ≫ j.hom.left)
        (representablePullback_lift_cond B S hS p hrep j), ← Category.assoc,
      hrep.lift_snd (D'.U.1.hom ≫ a.hom) D'.g (baseChangeTarget_lift_cond B S hS a p D')]
    exact hcond

/-- The structure morphism of a chart of `Y` and the identity agree over `Z`. -/
theorem etaleChartGraph_cond (W : SmallEtale B S hS Y.1) :
    W.1.hom ≫ p.hom =
      yoneda.map (𝟙 ((SmallEtale.toOver B S hS Y.1).obj W)) ≫
        ((smallEtalePostcomp B S hS p hp).obj W).1.hom :=
  ((congrArg (fun m : yoneda.obj ((SmallEtale.toOver B S hS Y.1).obj W) ⟶
        yoneda.obj ((SmallEtale.toOver B S hS Y.1).obj W) ↦ m ≫ (W.1.hom ≫ p.hom))
      (yoneda.map_id ((SmallEtale.toOver B S hS Y.1).obj W))).trans
    (Category.id_comp (W.1.hom ≫ p.hom))).symm

/-- The graph `W ⟶ W ×_Z Y` of an étale chart `W` of `Y`. -/
noncomputable abbrev etaleChartGraph (W : SmallEtale B S hS Y.1) :
    W ⟶ etaleBaseChangeChart B S hS p hrep ((smallEtalePostcomp B S hS p hp).obj W) :=
  ObjectProperty.homMk (CostructuredArrow.homMk
    (hrep.lift W.1.hom (𝟙 ((SmallEtale.toOver B S hS Y.1).obj W))
      (etaleChartGraph_cond B S hS p hp W))
    (hrep.lift_fst W.1.hom (𝟙 ((SmallEtale.toOver B S hS Y.1).obj W))
      (etaleChartGraph_cond B S hS p hp W)))

/-- The graph `W ⟶ W ×_Z Y` is a section of the projection. -/
theorem etaleChartGraph_comp_projection (W : SmallEtale B S hS Y.1) :
    (smallEtalePostcomp B S hS p hp).map (etaleChartGraph B S hS p hp hrep W) ≫
        etaleChartProjection B S hS p hp hrep ((smallEtalePostcomp B S hS p hp).obj W) =
      𝟙 ((smallEtalePostcomp B S hS p hp).obj W) :=
  ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _
    (hrep.lift_snd W.1.hom (𝟙 ((SmallEtale.toOver B S hS Y.1).obj W))
      (etaleChartGraph_cond B S hS p hp W)))

/-- For a chart diagram `e` over `a`, the vertical morphism of the base change of `e.postcompTarget`
is that of `e` followed by the graph. -/
theorem baseChangeTarget_postcompTarget_g (e : ChartDiagram B S hS X.1 Y.1 a.hom) :
    ((e.postcompTarget B S hS a p hp).baseChangeTarget B S hS a p hrep).g =
      e.g ≫ (SmallEtale.toOver B S hS Y.1).map (etaleChartGraph B S hS p hp hrep e.V) :=
  hrep.hom_ext
    (Eq.trans
      ((e.postcompTarget B S hS a p hp).baseChangeTarget B S hS a p hrep).comm.symm
      (Eq.trans e.comm
        (Eq.trans
          (congrArg (fun m ↦ yoneda.map e.g ≫ m)
            (hrep.lift_fst e.V.1.hom (𝟙 ((SmallEtale.toOver B S hS Y.1).obj e.V))
              (etaleChartGraph_cond B S hS p hp e.V)).symm)
          (Eq.trans (Category.assoc (yoneda.map e.g) _ _).symm
            (congrArg (fun m ↦ m ≫ hrep.fst (e.postcompTarget B S hS a p hp).V.1.hom)
              (yoneda.map_comp e.g
                (hrep.lift e.V.1.hom (𝟙 ((SmallEtale.toOver B S hS Y.1).obj e.V))
                  (etaleChartGraph_cond B S hS p hp e.V))).symm)))))
    (Eq.trans
      (hrep.lift_snd (e.U.1.hom ≫ a.hom) e.g
        (baseChangeTarget_lift_cond B S hS a p (e.postcompTarget B S hS a p hp)))
      (Eq.trans (Category.comp_id e.g).symm
        (Eq.trans
          (congrArg (fun m ↦ e.g ≫ m)
            (hrep.lift_snd e.V.1.hom (𝟙 ((SmallEtale.toOver B S hS Y.1).obj e.V))
              (etaleChartGraph_cond B S hS p hp e.V)).symm)
          (Category.assoc e.g _ _).symm)))

variable (N : Modules.{u, u} B S hS X.1 X.2) (M : Modules.{u, u} B S hS Z.1 Z.2)

/-- The restriction of a morphism along `a ≫ p` from `M` to `N` to a morphism along `a` from `M|_Y`
to `N`. -/
def moduleFMapEtaleRestrict (ξ : ModuleFMap B S hS (a ≫ p) N M) :
    ModuleFMap B S hS a N ((etaleModulePullback B S hS p hp).obj M) where
  app e := ξ.app (e.postcompTarget B S hS a p hp)
  naturality e e' i j h s := ξ.naturality (e.postcompTarget B S hS a p hp)
    (e'.postcompTarget B S hS a p hp) i ((smallEtalePostcomp B S hS p hp).map j) h s
  map_add e := ξ.map_add (e.postcompTarget B S hS a p hp)
  map_smul e := ξ.map_smul (e.postcompTarget B S hS a p hp)

/-- The value of a morphism along `a ≫ p` at a chart diagram is determined by the value of its
restriction at the base change of the diagram. -/
theorem moduleFMapEtaleRestrict_app_baseChangeTarget (ξ : ModuleFMap B S hS (a ≫ p) N M)
    (D : ChartDiagram B S hS X.1 Z.1 (a ≫ p).hom) (s : M.val.obj (op D.V)) :
    (moduleFMapEtaleRestrict B S hS a p hp N M ξ).app (D.baseChangeTarget B S hS a p hrep)
        (M.val.map (etaleChartProjection B S hS p hp hrep D.V).op s) =
      ξ.app D s := by
  refine Eq.trans (ξ.naturality D
    ((D.baseChangeTarget B S hS a p hrep).postcompTarget B S hS a p hp) (𝟙 D.U)
    (etaleChartProjection B S hS p hp hrep D.V) ?_ s) ?_
  · rw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact (baseChangeTarget_g_comp_projection B S hS a p hp hrep D).symm
  · exact val_map_id_apply B S hS N D.U (ξ.app D s)

include hrep in
/-- A morphism along `a ≫ p` is determined by its restriction. -/
theorem moduleFMapEtaleRestrict_injective :
    Function.Injective (moduleFMapEtaleRestrict B S hS a p hp N M) := by
  intro ξ ξ' h
  refine ModuleFMap.ext B S hS (funext fun D ↦ funext fun s ↦ ?_)
  refine (moduleFMapEtaleRestrict_app_baseChangeTarget B S hS a p hp hrep N M ξ D s).symm.trans
    (Eq.trans ?_ (moduleFMapEtaleRestrict_app_baseChangeTarget B S hS a p hp hrep N M ξ' D s))
  exact congrArg (fun ζ : ModuleFMap B S hS a N ((etaleModulePullback B S hS p hp).obj M) ↦
    ζ.app (D.baseChangeTarget B S hS a p hrep)
      (M.val.map (etaleChartProjection B S hS p hp hrep D.V).op s)) h

/-- The restriction of a section along `j : W' ⟶ W` and then along the projection is the restriction
along the composite. -/
private theorem val_map_comp_etaleChartProjection {W W' : SmallEtale B S hS Z.1} (j : W' ⟶ W)
    (s : M.val.obj (op W)) :
    M.val.map (etaleChartProjection B S hS p hp hrep W').op (M.val.map j.op s) =
      M.val.map (etaleChartProjection B S hS p hp hrep W' ≫ j).op s :=
  compCoherence_val_map_comp_apply B S hS M j (etaleChartProjection B S hS p hp hrep W') s

/-- The two composites in the naturality square of the projection give the same restriction of
sections. -/
private theorem val_map_etaleChartProjection_naturality {W W' : SmallEtale B S hS Z.1} (j : W' ⟶ W)
    (s : M.val.obj (op W)) :
    M.val.map (etaleChartProjection B S hS p hp hrep W' ≫ j).op s =
      M.val.map ((smallEtalePostcomp B S hS p hp).map (etaleBaseChangeChartMap B S hS p hrep j) ≫
        etaleChartProjection B S hS p hp hrep W).op s :=
  congrArg (fun m : (smallEtalePostcomp B S hS p hp).obj
        (etaleBaseChangeChart B S hS p hrep W') ⟶ W ↦ M.val.map m.op s)
    (etaleChartProjection_naturality B S hS p hp hrep j)

/-- The restriction of a section along the projection and then along the base change of `j` is the
restriction along the composite. -/
private theorem val_map_comp_etaleBaseChangeChartMap {W W' : SmallEtale B S hS Z.1} (j : W' ⟶ W)
    (s : M.val.obj (op W)) :
    M.val.map ((smallEtalePostcomp B S hS p hp).map (etaleBaseChangeChartMap B S hS p hrep j) ≫
          etaleChartProjection B S hS p hp hrep W).op s =
      M.val.map ((smallEtalePostcomp B S hS p hp).map
          (etaleBaseChangeChartMap B S hS p hrep j)).op
        (M.val.map (etaleChartProjection B S hS p hp hrep W).op s) :=
  (compCoherence_val_map_comp_apply B S hS M (etaleChartProjection B S hS p hp hrep W)
    ((smallEtalePostcomp B S hS p hp).map (etaleBaseChangeChartMap B S hS p hrep j)) s).symm

/-- The restriction of a section of `M|_Y` along the base change of `j` is the restriction of the
section of `M`. -/
private theorem val_map_etaleBaseChangeChartMap {W W' : SmallEtale B S hS Z.1} (j : W' ⟶ W)
    (s : M.val.obj (op W)) :
    M.val.map ((smallEtalePostcomp B S hS p hp).map
          (etaleBaseChangeChartMap B S hS p hrep j)).op
        (M.val.map (etaleChartProjection B S hS p hp hrep W).op s) =
      ((etaleModulePullback B S hS p hp).obj M).val.map
          (etaleBaseChangeChartMap B S hS p hrep j).op
        (M.val.map (etaleChartProjection B S hS p hp hrep W).op s) :=
  (QuasiCoherentDescent.etaleModulePullback_val_map_apply B S hS p hp M
    (etaleBaseChangeChartMap B S hS p hrep j)
    (M.val.map (etaleChartProjection B S hS p hp hrep W).op s)).symm

/-- The restriction of a section along `j : W' ⟶ W` and then along the projection is the restriction
along the projection and then along the base change of `j`. -/
private theorem val_map_etaleChartProjection_comm {W W' : SmallEtale B S hS Z.1} (j : W' ⟶ W)
    (s : M.val.obj (op W)) :
    M.val.map (etaleChartProjection B S hS p hp hrep W').op (M.val.map j.op s) =
      ((etaleModulePullback B S hS p hp).obj M).val.map
          (etaleBaseChangeChartMap B S hS p hrep j).op
        (M.val.map (etaleChartProjection B S hS p hp hrep W).op s) :=
  ((val_map_comp_etaleChartProjection B S hS p hp hrep M j s).trans
      ((val_map_etaleChartProjection_naturality B S hS p hp hrep M j s).trans
        (val_map_comp_etaleBaseChangeChartMap B S hS p hp hrep M j s))).trans
    (val_map_etaleBaseChangeChartMap B S hS p hp hrep M j s)

/-- The values of `moduleFMapEtaleExtend` are natural in the chart diagram. -/
theorem etaleExtend_naturality
    (η : ModuleFMap B S hS a N ((etaleModulePullback B S hS p hp).obj M))
    (D D' : ChartDiagram B S hS X.1 Z.1 (a ≫ p).hom) (i : D'.U ⟶ D.U) (j : D'.V ⟶ D.V)
    (hcond : (SmallEtale.toOver B S hS X.1).map i ≫ D.g =
      D'.g ≫ (SmallEtale.toOver B S hS Z.1).map j) (s : M.val.obj (op D.V)) :
    η.app (D'.baseChangeTarget B S hS a p hrep)
        (M.val.map (etaleChartProjection B S hS p hp hrep D'.V).op (M.val.map j.op s)) =
      N.val.map i.op (η.app (D.baseChangeTarget B S hS a p hrep)
        (M.val.map (etaleChartProjection B S hS p hp hrep D.V).op s)) :=
  Eq.trans
    (congrArg (fun y : ((etaleModulePullback B S hS p hp).obj M).val.obj
        (op (D'.baseChangeTarget B S hS a p hrep).V) ↦
      η.app (D'.baseChangeTarget B S hS a p hrep) y)
      (val_map_etaleChartProjection_comm B S hS p hp hrep M j s))
    (η.naturality (D.baseChangeTarget B S hS a p hrep) (D'.baseChangeTarget B S hS a p hrep) i
      (etaleBaseChangeChartMap B S hS p hrep j)
      (baseChangeTarget_g_naturality B S hS a p hrep D D' i j hcond)
      (M.val.map (etaleChartProjection B S hS p hp hrep D.V).op s))

/-- The values of `moduleFMapEtaleExtend` are additive. -/
theorem etaleExtend_add
    (η : ModuleFMap B S hS a N ((etaleModulePullback B S hS p hp).obj M))
    (D : ChartDiagram B S hS X.1 Z.1 (a ≫ p).hom) (s t : M.val.obj (op D.V)) :
    η.app (D.baseChangeTarget B S hS a p hrep)
        (M.val.map (etaleChartProjection B S hS p hp hrep D.V).op (s + t)) =
      η.app (D.baseChangeTarget B S hS a p hrep)
          (M.val.map (etaleChartProjection B S hS p hp hrep D.V).op s) +
        η.app (D.baseChangeTarget B S hS a p hrep)
          (M.val.map (etaleChartProjection B S hS p hp hrep D.V).op t) :=
  Eq.trans
    (congrArg (fun y ↦ η.app (D.baseChangeTarget B S hS a p hrep) y)
      ((M.val.map (etaleChartProjection B S hS p hp hrep D.V).op).hom.map_add s t))
    (η.map_add (D.baseChangeTarget B S hS a p hrep) _ _)

/-- The values of `moduleFMapEtaleExtend` are semilinear over the pullback of functions along the
diagram. -/
theorem etaleExtend_smul
    (η : ModuleFMap B S hS a N ((etaleModulePullback B S hS p hp).obj M))
    (D : ChartDiagram B S hS X.1 Z.1 (a ≫ p).hom)
    (r : ((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS Z.1 Z.2).O)).obj.obj (op D.V))
    (s : M.val.obj (op D.V)) :
    η.app (D.baseChangeTarget B S hS a p hrep)
        (M.val.map (etaleChartProjection B S hS p hp hrep D.V).op (r • s)) =
      chartDiagramPullback B S hS (a ≫ p) D r •
        η.app (D.baseChangeTarget B S hS a p hrep)
          (M.val.map (etaleChartProjection B S hS p hp hrep D.V).op s) :=
  Eq.trans
    (congrArg (fun y ↦ η.app (D.baseChangeTarget B S hS a p hrep) y)
      (M.val.map_smul (etaleChartProjection B S hS p hp hrep D.V).op r s))
    (Eq.trans (η.map_smul (D.baseChangeTarget B S hS a p hrep) _ _)
      (congrArg
        (fun c ↦ c • η.app (D.baseChangeTarget B S hS a p hrep)
          (M.val.map (etaleChartProjection B S hS p hp hrep D.V).op s))
        (Eq.trans
          (chartDiagramPullback_comp_apply B S hS (D.baseChangeTarget B S hS a p hrep).g
            ((SmallEtale.toOver B S hS Z.1).map
              (etaleChartProjection B S hS p hp hrep D.V)) r)
          (congrArg (fun m ↦ ((forget₂ CommRingCat.{u} RingCat.{u}).map
              (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map m).op)) r)
            (baseChangeTarget_g_comp_projection B S hS a p hp hrep D)))))

/-- The extension of a morphism along `a` from `M|_Y` to `N` to a morphism along `a ≫ p` from `M` to
`N`: a section over `W` is restricted to `W ×_Z Y` and then mapped. -/
noncomputable def moduleFMapEtaleExtend
    (η : ModuleFMap B S hS a N ((etaleModulePullback B S hS p hp).obj M)) :
    ModuleFMap B S hS (a ≫ p) N M where
  app D s := η.app (D.baseChangeTarget B S hS a p hrep)
    (M.val.map (etaleChartProjection B S hS p hp hrep D.V).op s)
  naturality D D' i j hcond s := etaleExtend_naturality B S hS a p hp hrep N M η D D' i j hcond s
  map_add D s t := etaleExtend_add B S hS a p hp hrep N M η D s t
  map_smul D r s := etaleExtend_smul B S hS a p hp hrep N M η D r s

/-- The restriction of a section of `M|_Y` along the graph is the restriction of the section of
`M`. -/
private theorem val_map_etaleChartGraph (W : SmallEtale B S hS Y.1)
    (t : M.val.obj (op ((smallEtalePostcomp B S hS p hp).obj W))) :
    ((etaleModulePullback B S hS p hp).obj M).val.map
          (etaleChartGraph B S hS p hp hrep W).op
        (M.val.map (etaleChartProjection B S hS p hp hrep
          ((smallEtalePostcomp B S hS p hp).obj W)).op t) =
      M.val.map ((smallEtalePostcomp B S hS p hp).map
          (etaleChartGraph B S hS p hp hrep W)).op
        (M.val.map (etaleChartProjection B S hS p hp hrep
          ((smallEtalePostcomp B S hS p hp).obj W)).op t) :=
  QuasiCoherentDescent.etaleModulePullback_val_map_apply B S hS p hp M
    (etaleChartGraph B S hS p hp hrep W)
    (M.val.map (etaleChartProjection B S hS p hp hrep
      ((smallEtalePostcomp B S hS p hp).obj W)).op t)

/-- The restriction of a section along the projection and then along the graph is the restriction
along the composite. -/
private theorem val_map_comp_etaleChartGraph (W : SmallEtale B S hS Y.1)
    (t : M.val.obj (op ((smallEtalePostcomp B S hS p hp).obj W))) :
    M.val.map ((smallEtalePostcomp B S hS p hp).map
          (etaleChartGraph B S hS p hp hrep W)).op
        (M.val.map (etaleChartProjection B S hS p hp hrep
          ((smallEtalePostcomp B S hS p hp).obj W)).op t) =
      M.val.map ((smallEtalePostcomp B S hS p hp).map
            (etaleChartGraph B S hS p hp hrep W) ≫
          etaleChartProjection B S hS p hp hrep
            ((smallEtalePostcomp B S hS p hp).obj W)).op t :=
  compCoherence_val_map_comp_apply B S hS M
    (etaleChartProjection B S hS p hp hrep ((smallEtalePostcomp B S hS p hp).obj W))
    ((smallEtalePostcomp B S hS p hp).map (etaleChartGraph B S hS p hp hrep W)) t

/-- The restriction of a section along the composite of the graph and the projection is the
restriction along the identity. -/
private theorem val_map_etaleChartGraph_comp_projection (W : SmallEtale B S hS Y.1)
    (t : M.val.obj (op ((smallEtalePostcomp B S hS p hp).obj W))) :
    M.val.map ((smallEtalePostcomp B S hS p hp).map
            (etaleChartGraph B S hS p hp hrep W) ≫
          etaleChartProjection B S hS p hp hrep
            ((smallEtalePostcomp B S hS p hp).obj W)).op t =
      M.val.map (𝟙 ((smallEtalePostcomp B S hS p hp).obj W)).op t :=
  congrArg (fun m : (smallEtalePostcomp B S hS p hp).obj W ⟶
      (smallEtalePostcomp B S hS p hp).obj W ↦ M.val.map m.op t)
    (etaleChartGraph_comp_projection B S hS p hp hrep W)

/-- The restriction of a section along the projection and then along the graph is the section. -/
private theorem val_map_etaleChartGraph_cancel (W : SmallEtale B S hS Y.1)
    (t : M.val.obj (op ((smallEtalePostcomp B S hS p hp).obj W))) :
    ((etaleModulePullback B S hS p hp).obj M).val.map
          (etaleChartGraph B S hS p hp hrep W).op
        (M.val.map (etaleChartProjection B S hS p hp hrep
          ((smallEtalePostcomp B S hS p hp).obj W)).op t) =
      t :=
  ((val_map_etaleChartGraph B S hS p hp hrep M W t).trans
      ((val_map_comp_etaleChartGraph B S hS p hp hrep M W t).trans
        (val_map_etaleChartGraph_comp_projection B S hS p hp hrep M W t))).trans
    (val_map_id_apply B S hS M ((smallEtalePostcomp B S hS p hp).obj W) t)

/-- The identity of the chart of `X` and the graph define a morphism from a chart diagram `e` over
`a` to the base change of `e.postcompTarget`. -/
private theorem baseChangeTarget_postcompTarget_cond (e : ChartDiagram B S hS X.1 Y.1 a.hom) :
    (SmallEtale.toOver B S hS X.1).map (𝟙 e.U) ≫
        ((e.postcompTarget B S hS a p hp).baseChangeTarget B S hS a p hrep).g =
      e.g ≫ (SmallEtale.toOver B S hS Y.1).map (etaleChartGraph B S hS p hp hrep e.V) := by
  rw [CategoryTheory.Functor.map_id, Category.id_comp]
  exact baseChangeTarget_postcompTarget_g B S hS a p hp hrep e

/-- The values of the restriction of the extension. -/
private theorem moduleFMapEtaleRestrict_moduleFMapEtaleExtend_app
    (η : ModuleFMap B S hS a N ((etaleModulePullback B S hS p hp).obj M))
    (e : ChartDiagram B S hS X.1 Y.1 a.hom)
    (t : ((etaleModulePullback B S hS p hp).obj M).val.obj (op e.V)) :
    (moduleFMapEtaleRestrict B S hS a p hp N M
          (moduleFMapEtaleExtend B S hS a p hp hrep N M η)).app e t =
      η.app ((e.postcompTarget B S hS a p hp).baseChangeTarget B S hS a p hrep)
        (M.val.map (etaleChartProjection B S hS p hp hrep
          ((smallEtalePostcomp B S hS p hp).obj e.V)).op t) :=
  rfl

/-- The restriction of the extension of a morphism is the morphism. -/
theorem moduleFMapEtaleRestrict_moduleFMapEtaleExtend
    (η : ModuleFMap B S hS a N ((etaleModulePullback B S hS p hp).obj M)) :
    moduleFMapEtaleRestrict B S hS a p hp N M
        (moduleFMapEtaleExtend B S hS a p hp hrep N M η) = η :=
  ModuleFMap.ext B S hS (funext fun e ↦ funext fun t ↦
    (moduleFMapEtaleRestrict_moduleFMapEtaleExtend_app B S hS a p hp hrep N M η e t).trans
      ((val_map_id_apply B S hS N e.U
            (η.app ((e.postcompTarget B S hS a p hp).baseChangeTarget B S hS a p hrep)
              (M.val.map (etaleChartProjection B S hS p hp hrep
                ((smallEtalePostcomp B S hS p hp).obj e.V)).op t))).symm.trans
        ((η.naturality ((e.postcompTarget B S hS a p hp).baseChangeTarget B S hS a p hrep) e
              (𝟙 e.U) (etaleChartGraph B S hS p hp hrep e.V)
              (baseChangeTarget_postcompTarget_cond B S hS a p hp hrep e)
              (M.val.map (etaleChartProjection B S hS p hp hrep
                ((smallEtalePostcomp B S hS p hp).obj e.V)).op t)).symm.trans
          (congrArg (fun y ↦ η.app e y)
            (val_map_etaleChartGraph_cancel B S hS p hp hrep M e.V t)))))

include hrep in
/-- Let `p` be a representable étale morphism. Morphisms from `M` to `N` along `a ≫ p` correspond to
morphisms from `M|_Y` to `N` along `a`. -/
theorem bijective_moduleFMapEtaleRestrict :
    Function.Bijective (moduleFMapEtaleRestrict B S hS a p hp N M) :=
  ⟨moduleFMapEtaleRestrict_injective B S hS a p hp hrep N M,
    fun η ↦ ⟨moduleFMapEtaleExtend B S hS a p hp hrep N M η,
      moduleFMapEtaleRestrict_moduleFMapEtaleExtend B S hS a p hp hrep N M η⟩⟩

end Restrict

end AlgebraicGeometry.Space
