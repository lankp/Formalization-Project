/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleChartCorrespondence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleImageData
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStructureMapComp

/-!
# Linear maps over a morphism and the direct image of modules

## Main definitions

* `AlgebraicGeometry.Space.moduleSetSheaf`: the sheaf of sets of a module on the small étale site.
* `AlgebraicGeometry.Space.moduleChartProjection`: the restriction of the sections of the direct
  image over `V` to a chart over `X ×_Y V`, as a natural transformation.
* `AlgebraicGeometry.Space.modulePushforwardCounitApp`: the map from the sections of `f_*F` over `V`
  to those of `F` over `U`, for a diagram of charts.
* `AlgebraicGeometry.Space.modulePushforwardCounit`: the canonical `f`-linear map from `f_*F` to
  `F`.
* `AlgebraicGeometry.Space.ModuleFMap.toFMap`: the `f`-map of sheaves of sets of an `f`-linear map.
* `AlgebraicGeometry.Space.moduleFMapSetHom`: the homomorphism of sheaves of sets from `G` to `f_*F`
  of an `f`-linear map.
* `AlgebraicGeometry.Space.moduleFMapSection`: the section of `f_*F` that an `f`-linear map assigns
  to a section of `G`.
* `AlgebraicGeometry.Space.moduleFMapHom`: the homomorphism of modules from `G` to `f_*F` of an
  `f`-linear map.
* `AlgebraicGeometry.Space.modulePushforwardHomFMap`: the `f`-linear map of a homomorphism from `G`
  to `f_*F`.
* `AlgebraicGeometry.Space.modulePushforwardHomEquiv`: the homomorphisms from `G` to `f_*F` are the
  `f`-linear maps from `G` to `F`.

## Main results

* `AlgebraicGeometry.Space.moduleChartProjection_app`: the restriction `moduleChartProjection` is
  the projection of the limit cone of the right Kan extension.
* `AlgebraicGeometry.Space.moduleChartProjection_ext`: two sections of the direct image over `V` are
  equal if their restrictions to all charts over `X ×_Y V` are.
* `AlgebraicGeometry.Space.chartBaseChangeMap_indexOfChartDiagram`: the morphism of charts of
  `indexOfChartDiagram f d` is that of `d`.
* `AlgebraicGeometry.Space.chartPullback_indexOfChartDiagram`: the inverse image of regular
  functions along the morphism of `indexOfChartDiagram f d` is that along the morphism of `d`.
* `AlgebraicGeometry.Space.moduleChartProjection_app_structureSharp`: the restriction of `f♯(r)` to
  a chart over `X ×_Y V` is the inverse image of the regular function `r`.
* `AlgebraicGeometry.Space.modulePushforwardCounitApp_naturality`: the maps
  `modulePushforwardCounitApp` are compatible with restriction.
* `AlgebraicGeometry.Space.moduleChartProjection_app_moduleFMapSection`: the restriction of
  `moduleFMapSection` to a chart is the value of the `f`-linear map.
* `AlgebraicGeometry.Space.modulePushforwardHomFMap_toFMap`: the `f`-map of sheaves of sets of
  `modulePushforwardHomFMap f F G a` is that of the homomorphism `a`.
* `AlgebraicGeometry.Space.moduleFMapSetHom_modulePushforwardHomFMap`: the homomorphism of the
  `f`-linear map of `a` is `a`.

## References

* [Stacks Project, Tag 03G4](https://stacks.math.columbia.edu/tag/03G4)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open DCAG.Sheaves.ToposPullback

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-! ### The chart projections of the direct image of modules -/

/-- The sheaf of sets of a module on the small étale site. -/
noncomputable abbrev moduleSetSheaf (X : AlgebraicSpaces B S hS)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    Sheaf (SmallEtale.topology B S hS X.1) (Type u) :=
  Sheaf.moduleSheaf.{u, u, u + 1} (structureRingSheaf B S hS X) F

/-- The restriction of the sections of the direct image over `V` to a chart over `X ×_Y V`, as a
natural transformation. -/
noncomputable def moduleChartProjection (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op) :
    smallEtaleDirectImage B S hS f ⋙
        sectionsFunctor.{u} (SmallEtale.topology B S hS Y.1) (op V) ⟶
      sectionsFunctor.{u} (SmallEtale.topology B S hS X.1) j.right :=
  Functor.whiskerRight (smallEtaleDirectImageRanIso B S hS f).hom
      (sectionsFunctor.{u} (SmallEtale.topology B S hS Y.1) (op V)) ≫
    chartProjection B S hS f V j

/-- The restriction `moduleChartProjection` is the projection of the limit cone of the right Kan
extension. -/
theorem moduleChartProjection_app (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op)
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (x : ((smallEtaleDirectImage B S hS f).obj P).obj.obj (op V)) :
    (moduleChartProjection B S hS f V j).app P x =
      (ranChartCone B S hS X P.obj (chartBaseChange B S hS f V)).π.app j
        (((smallEtaleDirectImageRanIso B S hS f).hom.app P).hom.app (op V) x) :=
  ranProj_app_apply B S hS X (chartBaseChange B S hS f V) P j _

/-- Two sections of the direct image over `V` are equal if their restrictions to all charts over `X
×_Y V` are. -/
theorem moduleChartProjection_ext (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    {x y : ((smallEtaleDirectImage B S hS f).obj P).obj.obj (op V)}
    (h : ∀ j, (moduleChartProjection B S hS f V j).app P x =
      (moduleChartProjection B S hS f V j).app P y) :
    x = y := by
  have hinv : ∀ z : ((smallEtaleDirectImage B S hS f).obj P).obj.obj (op V),
      ((smallEtaleDirectImageRanIso B S hS f).inv.app P).hom.app (op V)
        (((smallEtaleDirectImageRanIso B S hS f).hom.app P).hom.app (op V) z) = z := fun z ↦
    congrArg
      (fun m : (smallEtaleDirectImage B S hS f).obj P ⟶
          (smallEtaleDirectImage B S hS f).obj P ↦ m.hom.app (op V) z)
      (Iso.hom_inv_id_app (smallEtaleDirectImageRanIso B S hS f) P)
  refine ((hinv x).symm.trans ?_).trans (hinv y)
  refine congrArg
    (fun z ↦ ((smallEtaleDirectImageRanIso B S hS f).inv.app P).hom.app (op V) z) ?_
  refine ranChartCone_π_ext B S hS X P.obj (chartBaseChange B S hS f V) (fun j ↦ ?_)
  exact ((moduleChartProjection_app B S hS f V j P x).symm.trans (h j)).trans
    (moduleChartProjection_app B S hS f V j P y)

/-! ### The chartwise pullback of regular functions, in the two spellings -/

/-- The inverse image of regular functions along a morphism of charts over `f`. -/
private noncomputable def chartMapPullback (U : SmallEtale B S hS X.1)
    (V : SmallEtale B S hS Y.1)
    (g : (SmallEtale.toOver B S hS X.1).obj U ⟶ (SmallEtale.toOver B S hS Y.1).obj V) :
    (structureSetSheaf B S hS Y).obj.obj (op V) ⟶
      (structureSetSheaf B S hS X).obj.obj (op U) :=
  (forget CommRingCat.{u}).map
    (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map g).op)

/-- The morphism of charts of `indexOfChartDiagram f d` is that of `d`. -/
theorem chartBaseChangeMap_indexOfChartDiagram (f : X ⟶ Y)
    (d : ChartDiagram B S hS X.1 Y.1 f.hom) :
    chartBaseChangeMap B S hS f d.V (indexOfChartDiagram B S hS f d) = d.g :=
  yoneda.map_injective
    ((yoneda_map_chartBaseChangeMap B S hS f d.V (indexOfChartDiagram B S hS f d)).trans
      (congrArg (fun q ↦ q.hom) (chartLift_projection B S hS f d)))

/-- The inverse image of regular functions along the morphism of `indexOfChartDiagram f d` is that
along the morphism of `d`. -/
theorem chartPullback_indexOfChartDiagram (f : X ⟶ Y)
    (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (r : ((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS Y.1 Y.2).O)).obj.obj (op d.V)) :
    chartPullback B S hS f d.V (indexOfChartDiagram B S hS f d) r =
      chartDiagramPullback B S hS f d r :=
  congrArg (fun g ↦ chartMapPullback B S hS d.U d.V g r)
    (chartBaseChangeMap_indexOfChartDiagram B S hS f d)

/-! ### The chart projections and the structure map -/

/-- The restriction of `f♯(r)` to a chart over `X ×_Y V` is the inverse image of the regular
function `r`. -/
theorem moduleChartProjection_app_structureSharp (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op)
    (r : ((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS Y.1 Y.2).O)).obj.obj (op V)) :
    (moduleChartProjection B S hS f V j).app (structureSetSheaf B S hS X)
        (((structureSharp B S hS f).hom.app (op V)).hom r) =
      chartPullback B S hS f V j r := by
  have hs : ((structureSharp B S hS f).hom.app (op V)).hom r =
      ((smallEtaleDirectImageRanIso B S hS f).inv.app
        (structureSetSheaf B S hS X)).hom.app (op V) (structureMapApp B S hS f V r) := rfl
  have hid : ((smallEtaleDirectImageRanIso B S hS f).hom.app
        (structureSetSheaf B S hS X)).hom.app (op V)
      (((smallEtaleDirectImageRanIso B S hS f).inv.app
        (structureSetSheaf B S hS X)).hom.app (op V) (structureMapApp B S hS f V r)) =
      structureMapApp B S hS f V r :=
    congrArg (fun m : (smallEtaleDirectImageRan B S hS f).obj (structureSetSheaf B S hS X) ⟶
        (smallEtaleDirectImageRan B S hS f).obj (structureSetSheaf B S hS X) ↦
      m.hom.app (op V) (structureMapApp B S hS f V r))
      (Iso.inv_hom_id_app (smallEtaleDirectImageRanIso B S hS f)
        (structureSetSheaf B S hS X))
  rw [hs, moduleChartProjection_app, hid]
  exact (ranProj_app_apply B S hS X (chartBaseChange B S hS f V)
    (structureSetSheaf B S hS X) j _).symm.trans
    (chartProjection_structureMapApp B S hS f V j r)

/-! ### The counit: the canonical linear map of sections into the direct image -/

/-- The map from the sections of `f_*F` over `V` to those of `F` over `U`, for a diagram of charts.
-/
noncomputable def modulePushforwardCounitApp (f : X ⟶ Y)
    (F : Modules.{u, u} B S hS X.1 X.2) (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (x : ((modulePushforward B S hS f).obj F).val.obj (op d.V)) : F.val.obj (op d.U) :=
  (moduleChartProjection B S hS f d.V (indexOfChartDiagram B S hS f d)).app
    (moduleSetSheaf B S hS X F) x

/-- The maps `modulePushforwardCounitApp` are those of the `f`-map of the identity of `f_*F`, on
sheaves of sets. -/
theorem modulePushforwardCounitApp_eq (f : X ⟶ Y) (F : Modules.{u, u} B S hS X.1 X.2)
    (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (x : ((modulePushforward B S hS f).obj F).val.obj (op d.V)) :
    modulePushforwardCounitApp B S hS f F d x =
      (ranFmap B S hS f (moduleSetSheaf B S hS X F)
        ((smallEtaleDirectImage B S hS f).obj (moduleSetSheaf B S hS X F))
        ((smallEtaleDirectImageRanIso B S hS f).hom.app
          (moduleSetSheaf B S hS X F))).app d x :=
  moduleChartProjection_app B S hS f d.V (indexOfChartDiagram B S hS f d)
    (moduleSetSheaf B S hS X F) x

/-- The maps `modulePushforwardCounitApp` are compatible with restriction. -/
theorem modulePushforwardCounitApp_naturality (f : X ⟶ Y)
    (F : Modules.{u, u} B S hS X.1 X.2) (d d' : ChartDiagram B S hS X.1 Y.1 f.hom)
    (i : d'.U ⟶ d.U) (j : d'.V ⟶ d.V)
    (hcond : (SmallEtale.toOver B S hS X.1).map i ≫ d.g =
      d'.g ≫ (SmallEtale.toOver B S hS Y.1).map j)
    (x : ((modulePushforward B S hS f).obj F).val.obj (op d.V)) :
    modulePushforwardCounitApp B S hS f F d'
        (((modulePushforward B S hS f).obj F).val.map j.op x) =
      F.val.map i.op (modulePushforwardCounitApp B S hS f F d x) := by
  have h := (ranFmap B S hS f (moduleSetSheaf B S hS X F)
    ((smallEtaleDirectImage B S hS f).obj (moduleSetSheaf B S hS X F))
    ((smallEtaleDirectImageRanIso B S hS f).hom.app
      (moduleSetSheaf B S hS X F))).naturality d d' i j hcond x
  refine Eq.trans (modulePushforwardCounitApp_eq B S hS f F d' _) (Eq.trans h ?_)
  exact congrArg (fun z : F.val.obj (op d.U) ↦ (F.val.map i.op) z)
    (modulePushforwardCounitApp_eq B S hS f F d x).symm

/-- The restriction `moduleChartProjection` is additive. -/
private theorem moduleChartProjection_app_add (f : X ⟶ Y) (F : Modules.{u, u} B S hS X.1 X.2)
    (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op)
    (x y : ((modulePushforward B S hS f).obj F).val.obj (op V)) :
    (show F.val.obj j.right from
        (moduleChartProjection B S hS f V j).app (moduleSetSheaf B S hS X F) (x + y)) =
      (show F.val.obj j.right from
          (moduleChartProjection B S hS f V j).app (moduleSetSheaf B S hS X F) x) +
        (show F.val.obj j.right from
          (moduleChartProjection B S hS f V j).app (moduleSetSheaf B S hS X F) y) := by
  have hP : PreservesFiniteProducts (smallEtaleDirectImage B S hS f ⋙
      sectionsFunctor.{u} (SmallEtale.topology B S hS Y.1) (op V)) := inferInstance
  have hQ : PreservesFiniteProducts (sectionsFunctor.{u} (SmallEtale.topology B S hS X.1)
      j.right) := inferInstance
  refine Eq.trans (@moduleAddObj_naturality _ _ _ _
    (structureRingSheaf B S hS X) F _ hP _ hQ
    (moduleChartProjection B S hS f V j) x y) ?_
  exact sectionsFunctor_map_moduleAddHom (structureRingSheaf B S hS X) F j.right _ _

/-- The restriction `moduleChartProjection` is semilinear. -/
private theorem moduleChartProjection_app_smul (f : X ⟶ Y) (F : Modules.{u, u} B S hS X.1 X.2)
    (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op)
    (r : ((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS Y.1 Y.2).O)).obj.obj (op V))
    (x : ((modulePushforward B S hS f).obj F).val.obj (op V)) :
    (moduleChartProjection B S hS f V j).app (moduleSetSheaf B S hS X F) (r • x) =
      (show ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS X.1 X.2).O)).obj.obj j.right from
          chartPullback B S hS f V j r) •
        (show F.val.obj j.right from
          (moduleChartProjection B S hS f V j).app (moduleSetSheaf B S hS X F) x) := by
  have hP : PreservesFiniteProducts (smallEtaleDirectImage B S hS f ⋙
      sectionsFunctor.{u} (SmallEtale.topology B S hS Y.1) (op V)) := inferInstance
  have hQ : PreservesFiniteProducts (sectionsFunctor.{u} (SmallEtale.topology B S hS X.1)
      j.right) := inferInstance
  have hR : (SmallEtale.topology B S hS X.1).HasSheafCompose
      (forget RingCat.{u}) := inferInstance
  have hA : (SmallEtale.topology B S hS X.1).HasSheafCompose
      (forget AddCommGrpCat.{u}) := inferInstance
  refine Eq.trans (@moduleSMulObj_naturality _ _ _ hR hA
    (structureRingSheaf B S hS X) F _ hP _ hQ
    (moduleChartProjection B S hS f V j)
    (show ((smallEtaleDirectImage B S hS f ⋙
        sectionsFunctor.{u} (SmallEtale.topology B S hS Y.1) (op V)).obj
      (structureSetSheaf B S hS X)) from
      ((structureSharp B S hS f).hom.app (op V)).hom r) x) ?_
  rw [moduleChartProjection_app_structureSharp]
  exact sectionsFunctor_map_moduleSMulHom (structureRingSheaf B S hS X) F j.right _ _

/-- The map `modulePushforwardCounitApp` is additive. -/
theorem modulePushforwardCounitApp_add (f : X ⟶ Y) (F : Modules.{u, u} B S hS X.1 X.2)
    (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (x y : ((modulePushforward B S hS f).obj F).val.obj (op d.V)) :
    modulePushforwardCounitApp B S hS f F d (x + y) =
      modulePushforwardCounitApp B S hS f F d x +
        modulePushforwardCounitApp B S hS f F d y :=
  moduleChartProjection_app_add B S hS f F d.V (indexOfChartDiagram B S hS f d) x y

/-- The map `modulePushforwardCounitApp` is semilinear. -/
theorem modulePushforwardCounitApp_smul (f : X ⟶ Y) (F : Modules.{u, u} B S hS X.1 X.2)
    (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (r : ((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS Y.1 Y.2).O)).obj.obj (op d.V))
    (x : ((modulePushforward B S hS f).obj F).val.obj (op d.V)) :
    modulePushforwardCounitApp B S hS f F d (r • x) =
      chartDiagramPullback B S hS f d r • modulePushforwardCounitApp B S hS f F d x := by
  rw [← chartPullback_indexOfChartDiagram]
  exact moduleChartProjection_app_smul B S hS f F d.V (indexOfChartDiagram B S hS f d) r x

/-- The map `modulePushforwardCounitApp` is natural in the module. -/
theorem modulePushforwardCounitApp_map (f : X ⟶ Y) {F F' : Modules.{u, u} B S hS X.1 X.2}
    (a : F ⟶ F') (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (x : ((modulePushforward B S hS f).obj F).val.obj (op d.V)) :
    modulePushforwardCounitApp B S hS f F' d
        (((modulePushforward B S hS f).map a).val.app (op d.V) x) =
      a.val.app (op d.U) (modulePushforwardCounitApp B S hS f F d x) :=
  Functor.natTrans_app_map_apply
    (moduleChartProjection B S hS f d.V (indexOfChartDiagram B S hS f d))
    ((Sheaf.moduleSheafFunctor
      (structureRingSheaf B S hS X)).map a) x

/-- The canonical `f`-linear map from `f_*F` to `F`. -/
noncomputable def modulePushforwardCounit (f : X ⟶ Y) (F : Modules.{u, u} B S hS X.1 X.2) :
    ModuleFMap B S hS f F ((modulePushforward B S hS f).obj F) where
  app := modulePushforwardCounitApp B S hS f F
  naturality := modulePushforwardCounitApp_naturality B S hS f F
  map_add := modulePushforwardCounitApp_add B S hS f F
  map_smul := modulePushforwardCounitApp_smul B S hS f F

/-! ### The homomorphism attached to a linear map of sections -/

/-- The `f`-map of sheaves of sets of an `f`-linear map. -/
def ModuleFMap.toFMap {f : X ⟶ Y} {F : Modules.{u, u} B S hS X.1 X.2}
    {G : Modules.{u, u} B S hS Y.1 Y.2} (ξ : ModuleFMap B S hS f F G) :
    FMap B S hS X.1 Y.1 f.hom (moduleSetSheaf B S hS X F).obj
      (moduleSetSheaf B S hS Y G).obj where
  app := ξ.app
  naturality := ξ.naturality

/-- The homomorphism of sheaves of sets from `G` to `f_*F` of an `f`-linear map. -/
noncomputable def moduleFMapSetHom (f : X ⟶ Y) (F : Modules.{u, u} B S hS X.1 X.2)
    (G : Modules.{u, u} B S hS Y.1 Y.2) (ξ : ModuleFMap B S hS f F G) :
    moduleSetSheaf B S hS Y G ⟶
      (smallEtaleDirectImage B S hS f).obj (moduleSetSheaf B S hS X F) :=
  fmapDirectImageEquiv B S hS f (moduleSetSheaf B S hS X F) (moduleSetSheaf B S hS Y G)
    (ModuleFMap.toFMap B S hS ξ)

/-- The section of `f_*F` that an `f`-linear map assigns to a section of `G`. -/
noncomputable def moduleFMapSection (f : X ⟶ Y) (F : Modules.{u, u} B S hS X.1 X.2)
    (G : Modules.{u, u} B S hS Y.1 Y.2) (ξ : ModuleFMap B S hS f F G)
    (V : SmallEtale B S hS Y.1) (s : G.val.obj (op V)) :
    ((modulePushforward B S hS f).obj F).val.obj (op V) :=
  (moduleFMapSetHom B S hS f F G ξ).hom.app (op V) s

/-- The restriction of `moduleFMapSection` to a chart is the value of the `f`-linear map. -/
theorem moduleChartProjection_app_moduleFMapSection (f : X ⟶ Y)
    (F : Modules.{u, u} B S hS X.1 X.2) (G : Modules.{u, u} B S hS Y.1 Y.2)
    (ξ : ModuleFMap B S hS f F G) (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op)
    (s : G.val.obj (op V)) :
    (moduleChartProjection B S hS f V j).app (moduleSetSheaf B S hS X F)
        (moduleFMapSection B S hS f F G ξ V s) =
      ξ.app (chartDiagramOfIndex B S hS f V j) s := by
  have hc : moduleFMapSetHom B S hS f F G ξ ≫
      (smallEtaleDirectImageRanIso B S hS f).hom.app (moduleSetSheaf B S hS X F) =
      fmapRan B S hS f (moduleSetSheaf B S hS X F) (moduleSetSheaf B S hS Y G)
        (ModuleFMap.toFMap B S hS ξ) := by
    change (fmapRan B S hS f (moduleSetSheaf B S hS X F) (moduleSetSheaf B S hS Y G)
          (ModuleFMap.toFMap B S hS ξ) ≫
        (smallEtaleDirectImageRanIso B S hS f).inv.app (moduleSetSheaf B S hS X F)) ≫
        (smallEtaleDirectImageRanIso B S hS f).hom.app (moduleSetSheaf B S hS X F) = _
    rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  have h2 : ((smallEtaleDirectImageRanIso B S hS f).hom.app
        (moduleSetSheaf B S hS X F)).hom.app (op V)
      (moduleFMapSection B S hS f F G ξ V s) =
      fmapRanApp B S hS f (moduleSetSheaf B S hS X F) (moduleSetSheaf B S hS Y G)
        (ModuleFMap.toFMap B S hS ξ) V s :=
    congrArg (fun m : moduleSetSheaf B S hS Y G ⟶
        (smallEtaleDirectImageRan B S hS f).obj (moduleSetSheaf B S hS X F) ↦
      m.hom.app (op V) s) hc
  refine Eq.trans (moduleChartProjection_app B S hS f V j (moduleSetSheaf B S hS X F)
    (moduleFMapSection B S hS f F G ξ V s)) ?_
  refine Eq.trans (congrArg (fun z : ((comparisonFunctor B S hS X).op.ran.obj
      (moduleSetSheaf B S hS X F).obj).obj (op (chartBaseChange B S hS f V)) ↦
    (ranChartCone B S hS X (moduleSetSheaf B S hS X F).obj
      (chartBaseChange B S hS f V)).π.app j z) h2) ?_
  exact fmapRanApp_π B S hS f (moduleSetSheaf B S hS X F) (moduleSetSheaf B S hS Y G)
    (ModuleFMap.toFMap B S hS ξ) V j s

/-- The map `moduleFMapSection` is additive. -/
theorem moduleFMapSection_add (f : X ⟶ Y) (F : Modules.{u, u} B S hS X.1 X.2)
    (G : Modules.{u, u} B S hS Y.1 Y.2) (ξ : ModuleFMap B S hS f F G)
    (V : SmallEtale B S hS Y.1) (s t : G.val.obj (op V)) :
    moduleFMapSection B S hS f F G ξ V (s + t) =
      moduleFMapSection B S hS f F G ξ V s + moduleFMapSection B S hS f F G ξ V t := by
  refine moduleChartProjection_ext B S hS f V (moduleSetSheaf B S hS X F) (fun j ↦ ?_)
  refine Eq.trans (moduleChartProjection_app_moduleFMapSection B S hS f F G ξ V j (s + t)) ?_
  refine Eq.trans (ξ.map_add (chartDiagramOfIndex B S hS f V j) s t) ?_
  refine Eq.trans ?_ (moduleChartProjection_app_add B S hS f F V j _ _).symm
  exact (congrArg₂ (fun a b : F.val.obj j.right ↦ a + b)
    (moduleChartProjection_app_moduleFMapSection B S hS f F G ξ V j s)
    (moduleChartProjection_app_moduleFMapSection B S hS f F G ξ V j t)).symm

/-- The map `moduleFMapSection` is `𝒪_Y`-linear. -/
theorem moduleFMapSection_smul (f : X ⟶ Y) (F : Modules.{u, u} B S hS X.1 X.2)
    (G : Modules.{u, u} B S hS Y.1 Y.2) (ξ : ModuleFMap B S hS f F G)
    (V : SmallEtale B S hS Y.1)
    (r : ((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS Y.1 Y.2).O)).obj.obj (op V))
    (s : G.val.obj (op V)) :
    moduleFMapSection B S hS f F G ξ V (r • s) =
      r • moduleFMapSection B S hS f F G ξ V s := by
  refine moduleChartProjection_ext B S hS f V (moduleSetSheaf B S hS X F) (fun j ↦ ?_)
  refine Eq.trans (moduleChartProjection_app_moduleFMapSection B S hS f F G ξ V j (r • s)) ?_
  refine Eq.trans (ξ.map_smul (chartDiagramOfIndex B S hS f V j) r s) ?_
  refine Eq.trans ?_ (moduleChartProjection_app_smul B S hS f F V j r _).symm
  exact (congrArg _ (moduleChartProjection_app_moduleFMapSection B S hS f F G ξ V j s)).symm

/-- The map `moduleFMapSection` is compatible with restriction. -/
theorem moduleFMapSection_naturality (f : X ⟶ Y) (F : Modules.{u, u} B S hS X.1 X.2)
    (G : Modules.{u, u} B S hS Y.1 Y.2) (ξ : ModuleFMap B S hS f F G)
    {V W : SmallEtale B S hS Y.1} (g : W ⟶ V) (s : G.val.obj (op V)) :
    moduleFMapSection B S hS f F G ξ W (G.val.map g.op s) =
      ((modulePushforward B S hS f).obj F).val.map g.op
        (moduleFMapSection B S hS f F G ξ V s) := by
  change (moduleFMapSetHom B S hS f F G ξ).hom.app (op W)
      ((moduleSetSheaf B S hS Y G).obj.map g.op s) =
    ((smallEtaleDirectImage B S hS f).obj (moduleSetSheaf B S hS X F)).obj.map g.op
      ((moduleFMapSetHom B S hS f F G ξ).hom.app (op V) s)
  exact ConcreteCategory.congr_hom
    ((moduleFMapSetHom B S hS f F G ξ).hom.naturality g.op) s

/-- The homomorphism of modules from `G` to `f_*F` of an `f`-linear map. -/
noncomputable def moduleFMapHom (f : X ⟶ Y) (F : Modules.{u, u} B S hS X.1 X.2)
    (G : Modules.{u, u} B S hS Y.1 Y.2) (ξ : ModuleFMap B S hS f F G) :
    G ⟶ (modulePushforward B S hS f).obj F where
  val :=
    { app := fun V ↦ ModuleCat.ofHom
        (Y := ((modulePushforward B S hS f).obj F).val.obj V)
        { toFun := moduleFMapSection B S hS f F G ξ V.unop
          map_add' := moduleFMapSection_add B S hS f F G ξ V.unop
          map_smul' := moduleFMapSection_smul B S hS f F G ξ V.unop }
      naturality := fun g ↦ by
        refine ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_)
        exact moduleFMapSection_naturality B S hS f F G ξ g.unop s }

/-! ### The chartwise universal property of the direct image of modules -/

/-- The `f`-linear map of a homomorphism from `G` to `f_*F`. -/
noncomputable def modulePushforwardHomFMap (f : X ⟶ Y) (F : Modules.{u, u} B S hS X.1 X.2)
    (G : Modules.{u, u} B S hS Y.1 Y.2) (a : G ⟶ (modulePushforward B S hS f).obj F) :
    ModuleFMap B S hS f F G where
  app := fun d s ↦ modulePushforwardCounitApp B S hS f F d (a.val.app (op d.V) s)
  naturality := fun d d' i j hcond s ↦ by
    refine Eq.trans (congrArg (modulePushforwardCounitApp B S hS f F d')
      (PresheafOfModules.naturality_apply a.val j.op s)) ?_
    exact modulePushforwardCounitApp_naturality B S hS f F d d' i j hcond
      (a.val.app (op d.V) s)
  map_add := fun d s t ↦ by
    refine Eq.trans (congrArg (modulePushforwardCounitApp B S hS f F d)
      ((a.val.app (op d.V)).hom.map_add s t)) ?_
    exact modulePushforwardCounitApp_add B S hS f F d (a.val.app (op d.V) s)
      (a.val.app (op d.V) t)
  map_smul := fun d r s ↦ by
    refine Eq.trans (congrArg (modulePushforwardCounitApp B S hS f F d)
      ((a.val.app (op d.V)).hom.map_smul r s)) ?_
    exact modulePushforwardCounitApp_smul B S hS f F d r (a.val.app (op d.V) s)

/-- The `f`-map of sheaves of sets of `modulePushforwardHomFMap f F G a` is that of the homomorphism
`a`. -/
theorem modulePushforwardHomFMap_toFMap (f : X ⟶ Y) (F : Modules.{u, u} B S hS X.1 X.2)
    (G : Modules.{u, u} B S hS Y.1 Y.2) (a : G ⟶ (modulePushforward B S hS f).obj F) :
    ModuleFMap.toFMap B S hS (modulePushforwardHomFMap B S hS f F G a) =
      (fmapDirectImageEquiv B S hS f (moduleSetSheaf B S hS X F)
          (moduleSetSheaf B S hS Y G)).symm
        ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Y)).map a) := by
  refine FMap.ext B S hS (funext fun d ↦ funext fun s ↦ ?_)
  exact modulePushforwardCounitApp_eq B S hS f F d (a.val.app (op d.V) s)

/-- The homomorphism of the `f`-linear map of `a` is `a`. -/
theorem moduleFMapSetHom_modulePushforwardHomFMap (f : X ⟶ Y)
    (F : Modules.{u, u} B S hS X.1 X.2) (G : Modules.{u, u} B S hS Y.1 Y.2)
    (a : G ⟶ (modulePushforward B S hS f).obj F) :
    moduleFMapSetHom B S hS f F G (modulePushforwardHomFMap B S hS f F G a) =
      (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Y)).map a := by
  refine Eq.trans (congrArg (fun ξ : FMap B S hS X.1 Y.1 f.hom
      (moduleSetSheaf B S hS X F).obj (moduleSetSheaf B S hS Y G).obj ↦
    fmapDirectImageEquiv B S hS f (moduleSetSheaf B S hS X F)
      (moduleSetSheaf B S hS Y G) ξ)
    (modulePushforwardHomFMap_toFMap B S hS f F G a)) ?_
  exact (fmapDirectImageEquiv B S hS f (moduleSetSheaf B S hS X F)
    (moduleSetSheaf B S hS Y G)).apply_symm_apply _

/-- The homomorphisms from `G` to `f_*F` are the `f`-linear maps from `G` to `F`. -/
noncomputable def modulePushforwardHomEquiv (f : X ⟶ Y) (F : Modules.{u, u} B S hS X.1 X.2)
    (G : Modules.{u, u} B S hS Y.1 Y.2) :
    (G ⟶ (modulePushforward B S hS f).obj F) ≃ ModuleFMap B S hS f F G where
  toFun := modulePushforwardHomFMap B S hS f F G
  invFun := moduleFMapHom B S hS f F G
  left_inv a := by
    refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext (fun V ↦ ?_))
    refine ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_)
    exact congrArg (fun m : moduleSetSheaf B S hS Y G ⟶
        (smallEtaleDirectImage B S hS f).obj (moduleSetSheaf B S hS X F) ↦ m.hom.app V s)
      (moduleFMapSetHom_modulePushforwardHomFMap B S hS f F G a)
  right_inv ξ := by
    refine ModuleFMap.ext B S hS (funext fun d ↦ funext fun s ↦ ?_)
    refine Eq.trans (moduleChartProjection_app_moduleFMapSection B S hS f F G ξ d.V
      (indexOfChartDiagram B S hS f d) s) ?_
    exact eq_of_heq (FMap.app_heq B S hS (ModuleFMap.toFMap B S hS ξ)
      (chartDiagramOfIndex_indexOfChartDiagram B S hS f d) HEq.rfl)

end AlgebraicGeometry.Space

end
