/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModulePushforwardCounitComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleChartCorrespondenceComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleFMapCompChartFormula

/-!
# The chart component of a composite direct image

Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of algebraic spaces and `M` a module on `X`. A diagram
of
charts over a morphism gives a map from the sections of a direct image over the lower chart to the
sections of the module over the upper chart, the chart component of the direct image.

## Main results

* `AlgebraicGeometry.Space.modulePushforwardCounit_eq_compOfIso`: the canonical linear map of
  sections along `f ≫ g` is the composite of the ones along `g` and along `f`.
* `AlgebraicGeometry.Space.modulePushforwardCounitApp_chartDiagram_comp` and
  `AlgebraicGeometry.Space.modulePushforwardCounitApp_comp`: the chart component along `f ≫ g` at a
  composite chart diagram is the composite of the chart components along `g` and along `f`.
* `AlgebraicGeometry.Space.modulePushforwardCounitApp_map_mk`: the chart component is natural in the
  module.
* `AlgebraicGeometry.Space.modulePushforwardCounitApp_congr`: the chart component along equal
  morphisms and equal chart diagrams.

## References

* [Stacks Project, Tag 03G4](https://stacks.math.columbia.edu/tag/03G4)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y Z : AlgebraicSpaces B S hS}

/-- The canonical linear map of sections `AlgebraicGeometry.Space.modulePushforwardCounit` along
`f ≫ g` is the composite, by `AlgebraicGeometry.Space.ModuleFMap.compOfIso`, of the ones along `g`
and along `f`, up to the comparison `(f ≫ g)_* ≅ g_*f_*` of Stacks 03LU. -/
theorem modulePushforwardCounit_eq_compOfIso (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    modulePushforwardCounit B S hS (f ≫ g) F =
      ModuleFMap.compOfIso B S hS f g F ((modulePushforward B S hS f).obj F)
        ((modulePushforward B S hS (f ≫ g)).obj F)
        (modulePushforwardHomFMap B S hS g ((modulePushforward B S hS f).obj F)
          ((modulePushforward B S hS (f ≫ g)).obj F)
          ((modulePushforwardCompIso B S hS f g).inv.app F))
        (modulePushforwardCounit B S hS f F) (modulePushforwardCompIso B S hS f g) := by
  refine (modulePushforwardHomEquiv B S hS (f ≫ g) F
    ((modulePushforward B S hS (f ≫ g)).obj F)).symm.injective ?_
  refine Eq.trans (moduleFMapHom_modulePushforwardCounit B S hS (f ≫ g) F) ?_
  refine Eq.symm (Eq.trans (moduleFMapHom_modulePushforwardHomFMap B S hS (f ≫ g) F
    ((modulePushforward B S hS (f ≫ g)).obj F) _) ?_)
  rw [moduleFMapCompHom_eq, moduleFMapHom_modulePushforwardHomFMap,
    moduleFMapHom_modulePushforwardCounit, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.inv_hom_id_app]

/-- The component of the counit of the chartwise universal property, as the chart component of the
direct image. -/
theorem modulePushforwardCounit_app_eq (k : X ⟶ Y) (F : Modules.{u, u} B S hS X.1 X.2)
    (d : ChartDiagram B S hS X.1 Y.1 k.hom)
    (s : ((modulePushforward B S hS k).obj F).val.obj (op d.V)) :
    (modulePushforwardCounit B S hS k F).app d s =
      modulePushforwardCounitApp B S hS k F d s := rfl

/-- `AlgebraicGeometry.Space.modulePushforwardHomFMap_app` with the chart diagram given unbundled,
by its two charts and its vertical morphism of schemes. -/
theorem modulePushforwardHomFMap_app_mk (k : X ⟶ Y) (F : Modules.{u, u} B S hS X.1 X.2)
    (G : Modules.{u, u} B S hS Y.1 Y.2) (a : G ⟶ (modulePushforward B S hS k).obj F)
    {U : SmallEtale B S hS X.1} {V : SmallEtale B S hS Y.1}
    (c : (SmallEtale.toOver B S hS X.1).obj U ⟶ (SmallEtale.toOver B S hS Y.1).obj V)
    (hc : U.1.hom ≫ k.hom = yoneda.map c ≫ V.1.hom) (s : G.val.obj (op V)) :
    (modulePushforwardHomFMap B S hS k F G a).app ⟨U, V, c, hc⟩ s =
      modulePushforwardCounitApp B S hS k F ⟨U, V, c, hc⟩ (a.val.app (op V) s) := rfl

section Factor

variable (f : X ⟶ Y) (g : Y ⟶ Z)
    {U : SmallEtale B S hS X.1} {V : SmallEtale B S hS Y.1} {W : SmallEtale B S hS Z.1}
    (a : (SmallEtale.toOver B S hS X.1).obj U ⟶ (SmallEtale.toOver B S hS Y.1).obj V)
    (b : (SmallEtale.toOver B S hS Y.1).obj V ⟶ (SmallEtale.toOver B S hS Z.1).obj W)
    (ha : U.1.hom ≫ f.hom = yoneda.map a ≫ V.1.hom)
    (hb : V.1.hom ≫ g.hom = yoneda.map b ≫ W.1.hom)

/-- At the composite of a chart diagram over `f` and one over `g`, the chart component along `f ≫ g`
in terms of the canonical linear maps of sections along `g` and along `f`. -/
theorem modulePushforwardCounitApp_chartDiagram_comp (F : Modules.{u, u} B S hS X.1 X.2)
    (s : ((modulePushforward B S hS (f ≫ g)).obj F).val.obj (op W)) :
    modulePushforwardCounitApp B S hS (f ≫ g) F
        (ChartDiagram.comp B S hS f g a b ha hb) s =
      (modulePushforwardCounit B S hS f F).app ⟨U, V, a, ha⟩
        ((modulePushforwardHomFMap B S hS g ((modulePushforward B S hS f).obj F)
            ((modulePushforward B S hS (f ≫ g)).obj F)
            ((modulePushforwardCompIso B S hS f g).inv.app F)).app ⟨V, W, b, hb⟩ s) :=
  have h0 := (modulePushforwardCounit_app_eq B S hS (f ≫ g) F
    (ChartDiagram.comp B S hS f g a b ha hb) s).symm
  have h1 := congrArg
    (fun ξ : ModuleFMap B S hS (f ≫ g) F ((modulePushforward B S hS (f ≫ g)).obj F) ↦
      ξ.app (ChartDiagram.comp B S hS f g a b ha hb) s)
    (modulePushforwardCounit_eq_compOfIso B S hS f g F)
  have h2 := ModuleFMap.compOfIso_app B S hS f g a b ha hb F
    ((modulePushforward B S hS f).obj F) ((modulePushforward B S hS (f ≫ g)).obj F)
    (modulePushforwardHomFMap B S hS g ((modulePushforward B S hS f).obj F)
      ((modulePushforward B S hS (f ≫ g)).obj F)
      ((modulePushforwardCompIso B S hS f g).inv.app F))
    (modulePushforwardCounit B S hS f F) (modulePushforwardCompIso B S hS f g)
    (moduleSheafFunctor_map_modulePushforwardCompIso_hom_app B S hS f g F) s
  h0.trans (h1.trans h2)

/-- At the composite of a chart diagram over `f` and one over `g`, the chart component of the direct
image along `f ≫ g` is the chart component along `g` followed by the one along `f`, up to the
comparison of Stacks 03LU. -/
theorem modulePushforwardCounitApp_comp (F : Modules.{u, u} B S hS X.1 X.2)
    (s : ((modulePushforward B S hS (f ≫ g)).obj F).val.obj (op W)) :
    modulePushforwardCounitApp B S hS (f ≫ g) F
        (ChartDiagram.comp B S hS f g a b ha hb) s =
      modulePushforwardCounitApp B S hS f F ⟨U, V, a, ha⟩
        (modulePushforwardCounitApp B S hS g ((modulePushforward B S hS f).obj F)
            ⟨V, W, b, hb⟩
          (((modulePushforwardCompIso B S hS f g).inv.app F).val.app (op W) s)) :=
  (modulePushforwardCounitApp_chartDiagram_comp B S hS f g a b ha hb F s).trans
    ((modulePushforwardCounit_app_eq B S hS f F ⟨U, V, a, ha⟩ _).trans
      (congrArg (modulePushforwardCounitApp B S hS f F ⟨U, V, a, ha⟩)
        (modulePushforwardHomFMap_app_mk B S hS g ((modulePushforward B S hS f).obj F)
          ((modulePushforward B S hS (f ≫ g)).obj F)
          ((modulePushforwardCompIso B S hS f g).inv.app F) b hb s)))

end Factor

/-- Naturality of the chart component of a direct image in the module, with the chart diagram given
unbundled, by its two charts and its vertical morphism of schemes. -/
theorem modulePushforwardCounitApp_map_mk (k : X ⟶ Z) {F F' : Modules.{u, u} B S hS X.1 X.2}
    (a : F ⟶ F') {U : SmallEtale B S hS X.1} {V : SmallEtale B S hS Z.1}
    (c : (SmallEtale.toOver B S hS X.1).obj U ⟶ (SmallEtale.toOver B S hS Z.1).obj V)
    (hc : U.1.hom ≫ k.hom = yoneda.map c ≫ V.1.hom)
    (x : ((modulePushforward B S hS k).obj F).val.obj (op V)) :
    modulePushforwardCounitApp B S hS k F' ⟨U, V, c, hc⟩
        (((modulePushforward B S hS k).map a).val.app (op V) x) =
      a.val.app (op U) (modulePushforwardCounitApp B S hS k F ⟨U, V, c, hc⟩ x) :=
  modulePushforwardCounitApp_map B S hS k a ⟨U, V, c, hc⟩ x

/-- The chart component of a direct image commutes with the identifications given by an equality of
the morphism and an equality of the vertical morphism of the chart diagram. -/
theorem modulePushforwardCounitApp_congr {k k' : X ⟶ Z} (h : k = k')
    (F : Modules.{u, u} B S hS X.1 X.2)
    {U : SmallEtale B S hS X.1} {V : SmallEtale B S hS Z.1}
    {c c' : (SmallEtale.toOver B S hS X.1).obj U ⟶ (SmallEtale.toOver B S hS Z.1).obj V}
    (hcc : c = c') (hc : U.1.hom ≫ k.hom = yoneda.map c ≫ V.1.hom)
    (hc' : U.1.hom ≫ k'.hom = yoneda.map c' ≫ V.1.hom)
    (s : ((modulePushforward B S hS k).obj F).val.obj (op V)) :
    modulePushforwardCounitApp B S hS k' F ⟨U, V, c', hc'⟩
        (((eqToHom (congrArg (fun m : X ⟶ Z ↦ modulePushforward B S hS m) h)).app F).val.app
          (op V) s) =
      modulePushforwardCounitApp B S hS k F ⟨U, V, c, hc⟩ s := by
  subst h
  subst hcc
  rfl

end AlgebraicGeometry.Space
