/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleBaseChangeChartIdentification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ModuleAffineBaseChangeIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleBaseChangeChartSection
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleBaseChangeChartSquare
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardCounitComp

/-!
# The base change map of a square, on the chart sections of the base-changed charts

Let `f' ≫ g = g' ≫ f` be a commutative square of algebraic spaces with `f : X ⟶ Y`, `g : Y' ⟶ Y`,
and let `K` be an `𝒪_X`-module. For a diagram `d` of charts over `g`, with base change `i` of its
charts, the base change map `g^*f_*K ⟶ f'_*g'^*K` is computed on the sections `s` of `f_*K` over the
chart `d.V`.

## Main results

* `AlgebraicGeometry.Space.modulePushforwardSquareComparison_eq` and
  `AlgebraicGeometry.Space.modulePushforwardSquareComparison_app`: the comparison of the two
  composite direct images around the square, as a natural transformation and at a module.
* `AlgebraicGeometry.Space.modulePushforward_map_unit_comp_compIso_hom_comp_compIso_inv`: a
  factorization, through the direct image along `i ≫ f`, of the morphism of `𝒪_Y`-modules that
  defines the base change map.
* `AlgebraicGeometry.Space.counitApp_smallBaseChangeDiagram_comp` and
  `AlgebraicGeometry.Space.counitApp_chartDiagramOfSquare_comp`: the chart components along `f' ≫ g`
  and along `i ≫ f` as composites of chart components.
* `AlgebraicGeometry.Space.counitApp_val_app_moduleBaseChangeMap_modulePullbackUnitSection`: the
  base change map sends the unit section of `s` to the section whose chart component along `f'` is
  the unit section along `i` of the chart component of `s` along `f`.

## References

* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X X' Y Y' : AlgebraicSpaces B S hS} (i : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)

/-- If a morphism of sheaves of modules is a composite `a ≫ b`, then its value at a section is the
value of `b` at the value of `a`. -/
theorem val_app_apply_of_eq_comp {Z : AlgebraicSpaces B S hS}
    {P Q R : Modules.{u, u} B S hS Z.1 Z.2} {m : P ⟶ R} (β : P ⟶ Q) (c : Q ⟶ R)
    (h : m = β ≫ c) (V : SmallEtale B S hS Z.1) (w : P.val.obj (op V)) :
    m.val.app (op V) w = c.val.app (op V) (β.val.app (op V) w) := by
  subst h; rfl

/-! ### The comparison of the two composite direct images around the square -/

/-- The comparison of the two composite direct images around a commutative square. -/
theorem modulePushforwardSquareComparison_eq (comm : i ≫ f = f' ≫ g) :
    modulePushforwardSquareComparison B S hS i f' f g comm =
      (modulePushforwardCompIso B S hS i f).hom ≫
        (eqToHom (congrArg (fun k : X' ⟶ Y ↦ modulePushforward B S hS k) comm) ≫
          (modulePushforwardCompIso B S hS f' g).inv) := rfl

/-- `AlgebraicGeometry.Space.modulePushforwardSquareComparison_eq` at a module. -/
theorem modulePushforwardSquareComparison_app (comm : i ≫ f = f' ≫ g)
    (N : Modules.{u, u} B S hS X'.1 X'.2) :
    (modulePushforwardSquareComparison B S hS i f' f g comm).app N =
      (modulePushforwardCompIso B S hS i f).hom.app N ≫
        ((eqToHom (congrArg (fun k : X' ⟶ Y ↦ modulePushforward B S hS k) comm)).app N ≫
          (modulePushforwardCompIso B S hS f' g).inv.app N) :=
  (congrArg
      (fun α : modulePushforward B S hS i ⋙ modulePushforward B S hS f ⟶
          modulePushforward B S hS f' ⋙ modulePushforward B S hS g ↦ α.app N)
      (modulePushforwardSquareComparison_eq B S hS i f' f g comm)).trans
  ((NatTrans.comp_app (modulePushforwardCompIso B S hS i f).hom
      (eqToHom (congrArg (fun k : X' ⟶ Y ↦ modulePushforward B S hS k) comm) ≫
        (modulePushforwardCompIso B S hS f' g).inv) N).trans
    (congrArg
      (fun m : (modulePushforward B S hS (i ≫ f)).obj N ⟶
          (modulePushforward B S hS f' ⋙ modulePushforward B S hS g).obj N ↦
        (modulePushforwardCompIso B S hS i f).hom.app N ≫ m)
      (NatTrans.comp_app
        (eqToHom (congrArg (fun k : X' ⟶ Y ↦ modulePushforward B S hS k) comm))
        (modulePushforwardCompIso B S hS f' g).inv N)))

/-! ### The factorisation of the base change map through the direct image along `i ≫ f` -/

variable (K : Modules.{u, u} B S hS X.1 X.2)

/-- The direct image along `f` of the unit `K ⟶ i_*i^*K`, followed by the comparison of the two
composite direct images around the square, factors through `(i ≫ f)_*(i^*K)` and the comparisons
`g_* h_* ≅ (g ∘ h)_*` of direct images. -/
theorem modulePushforward_map_unit_comp_compIso_hom_comp_compIso_inv
    (comm : i ≫ f = f' ≫ g) :
    ((modulePushforward B S hS f).map ((modulePullbackAdjunction B S hS i).unit.app K) ≫
          ((modulePushforwardCompIso B S hS i f).hom.app
              ((modulePullback B S hS i).obj K) ≫
            (eqToHom (congrArg (fun k : X' ⟶ Y ↦ modulePushforward B S hS k) comm)).app
              ((modulePullback B S hS i).obj K))) ≫
        (modulePushforwardCompIso B S hS f' g).inv.app ((modulePullback B S hS i).obj K) =
      (modulePushforward B S hS f).map ((modulePullbackAdjunction B S hS i).unit.app K) ≫
        (modulePushforwardSquareComparison B S hS i f' f g comm).app
          ((modulePullback B S hS i).obj K) := by
  rw [modulePushforwardSquareComparison_app B S hS i f' f g comm
    ((modulePullback B S hS i).obj K)]
  simp only [Category.assoc]

/-- The unit section along `i` is the chart component of the value of the unit of `i^* ⊣ i_*`. -/
theorem modulePullbackUnitSection_eq_counitApp (q : ChartDiagram B S hS X'.1 X.1 i.hom)
    (y : K.val.obj (op q.V)) :
    modulePullbackUnitSection B S hS i K q y =
      modulePushforwardCounitApp B S hS i ((modulePullback B S hS i).obj K) q
        (((modulePullbackAdjunction B S hS i).unit.app K).val.app (op q.V) y) := rfl

/-! ### The two sides of the identification, as chart components of a composite direct image -/

variable (hf : yoneda.relativelyRepresentable f.hom)
    (hf' : yoneda.relativelyRepresentable f'.hom)
    (d : ChartDiagram B S hS Y'.1 Y.1 g.hom)

/-- The chart component along `g` at `d` followed by the chart component along `f'` at the
base-changed chart of `d.U` is the chart component along `f' ≫ g` at the composite chart diagram, up
to the comparison `g_*f'_* ≅ (f' ≫ g)_*`. -/
theorem counitApp_smallBaseChangeDiagram_comp (N : Modules.{u, u} B S hS X'.1 X'.2)
    (σ : ((modulePushforward B S hS (f' ≫ g)).obj N).val.obj (op d.V)) :
    modulePushforwardCounitApp B S hS f' N (smallBaseChangeDiagram f' hf' d.U)
        (modulePushforwardCounitApp B S hS g ((modulePushforward B S hS f').obj N) d
          (((modulePushforwardCompIso B S hS f' g).inv.app N).val.app (op d.V) σ)) =
      modulePushforwardCounitApp B S hS (f' ≫ g) N
        (ChartDiagram.comp B S hS f' g (smallBaseChangeDiagram f' hf' d.U).g d.g
          (smallBaseChangeDiagram f' hf' d.U).comm d.comm) σ :=
  (modulePushforwardCounitApp_comp B S hS f' g
    (U := (smallBaseChangeDiagram f' hf' d.U).U) (V := d.U) (W := d.V)
    (smallBaseChangeDiagram f' hf' d.U).g d.g
    (smallBaseChangeDiagram f' hf' d.U).comm d.comm N σ).symm

/-- The chart component along `i ≫ f` at the composite of the diagram of the chart square and the
base-changed chart of `d.V` is the chart component along `f` at the latter followed by the chart
component along `i` at the former, up to the comparison `f_*i_* ≅ (i ≫ f)_*`. -/
theorem counitApp_chartDiagramOfSquare_comp (comm : i ≫ f = f' ≫ g)
    (ζ : ((modulePushforward B S hS (i ≫ f)).obj
      ((modulePullback B S hS i).obj K)).val.obj (op d.V)) :
    modulePushforwardCounitApp B S hS (i ≫ f) ((modulePullback B S hS i).obj K)
        (ChartDiagram.comp B S hS i f
          (chartDiagramOfSquare B S hS i f' f g hf hf' d comm).g
          (smallBaseChangeDiagram f hf d.V).g
          (chartDiagramOfSquare B S hS i f' f g hf hf' d comm).comm
          (smallBaseChangeDiagram f hf d.V).comm) ζ =
      modulePushforwardCounitApp B S hS i ((modulePullback B S hS i).obj K)
        (chartDiagramOfSquare B S hS i f' f g hf hf' d comm)
        (modulePushforwardCounitApp B S hS f
          ((modulePushforward B S hS i).obj ((modulePullback B S hS i).obj K))
          (smallBaseChangeDiagram f hf d.V)
          (((modulePushforwardCompIso B S hS i f).inv.app
            ((modulePullback B S hS i).obj K)).val.app (op d.V) ζ)) :=
  modulePushforwardCounitApp_comp B S hS i f
    (U := (chartDiagramOfSquare B S hS i f' f g hf hf' d comm).U)
    (V := (chartDiagramOfSquare B S hS i f' f g hf hf' d comm).V) (W := d.V)
    (chartDiagramOfSquare B S hS i f' f g hf hf' d comm).g
    (smallBaseChangeDiagram f hf d.V).g
    (chartDiagramOfSquare B S hS i f' f g hf hf' d comm).comm
    (smallBaseChangeDiagram f hf d.V).comm ((modulePullback B S hS i).obj K) ζ

/-- For a section `s` of `f_*K` over `d.V`, the chart components along `f` and then along `i` of the
image of `s` under the unit `K ⟶ i_*i^*K` give the unit section along `i` of the chart component of
`s` along `f`. -/
theorem counitApp_chartDiagramOfSquare_unit (comm : i ≫ f = f' ≫ g)
    (s : ((modulePushforward B S hS f).obj K).val.obj (op d.V)) :
    modulePushforwardCounitApp B S hS i ((modulePullback B S hS i).obj K)
        (chartDiagramOfSquare B S hS i f' f g hf hf' d comm)
        (modulePushforwardCounitApp B S hS f
          ((modulePushforward B S hS i).obj ((modulePullback B S hS i).obj K))
          (smallBaseChangeDiagram f hf d.V)
          (((modulePushforward B S hS f).map
            ((modulePullbackAdjunction B S hS i).unit.app K)).val.app (op d.V) s)) =
      modulePullbackUnitSection B S hS i K
        (chartDiagramOfSquare B S hS i f' f g hf hf' d comm)
        (modulePushforwardCounitApp B S hS f K
          (smallBaseChangeDiagram f hf d.V) s) :=
  Eq.trans
    (congrArg
      (fun y : ((modulePullback B S hS i ⋙ modulePushforward B S hS i).obj K).val.obj
          (op (smallBaseChangeDiagram f hf d.V).U) ↦
        modulePushforwardCounitApp B S hS i ((modulePullback B S hS i).obj K)
          (chartDiagramOfSquare B S hS i f' f g hf hf' d comm) y)
      (modulePushforwardCounitApp_map_mk B S hS f
        ((modulePullbackAdjunction B S hS i).unit.app K)
        (U := (smallBaseChangeDiagram f hf d.V).U) (V := d.V)
        (smallBaseChangeDiagram f hf d.V).g
        (smallBaseChangeDiagram f hf d.V).comm s))
    (modulePullbackUnitSection_eq_counitApp B S hS i K
      (chartDiagramOfSquare B S hS i f' f g hf hf' d comm)
      (modulePushforwardCounitApp B S hS f K
        (smallBaseChangeDiagram f hf d.V) s)).symm

/-! ### The junction of the two sides, and the chartwise identification -/

/-- The chart component along `f' ≫ g` at the composite of the base-changed chart of `d.U` and `d`,
after the transport along the commutativity of the square, is the chart component along `i ≫ f` at
the composite of the diagram of the chart square and the base-changed chart of `d.V`. -/
theorem counitApp_smallBaseChangeDiagram_comp_eq_counitApp_chartDiagramOfSquare_comp
    (comm : i ≫ f = f' ≫ g) (N : Modules.{u, u} B S hS X'.1 X'.2)
    (ζ : ((modulePushforward B S hS (i ≫ f)).obj N).val.obj (op d.V)) :
    modulePushforwardCounitApp B S hS (f' ≫ g) N
        (ChartDiagram.comp B S hS f' g (smallBaseChangeDiagram f' hf' d.U).g d.g
          (smallBaseChangeDiagram f' hf' d.U).comm d.comm)
        (((eqToHom (congrArg (fun m : X' ⟶ Y ↦ modulePushforward B S hS m) comm)).app N).val.app
          (op d.V) ζ) =
      modulePushforwardCounitApp B S hS (i ≫ f) N
        (ChartDiagram.comp B S hS i f
          (chartDiagramOfSquare B S hS i f' f g hf hf' d comm).g
          (smallBaseChangeDiagram f hf d.V).g
          (chartDiagramOfSquare B S hS i f' f g hf hf' d comm).comm
          (smallBaseChangeDiagram f hf d.V).comm) ζ :=
  modulePushforwardCounitApp_congr B S hS comm N
    (baseChangeChartSquareMap_snd B S hS i f' f g hf hf' d comm) _ _ ζ

/-- The chart component along `f'` of the value of the base change map at a unit section, when the
morphism that defines the base change map is a composite `a ≫ e`. -/
theorem counitApp_val_app_moduleBaseChangeMap_of_eq_comp (comm : i ≫ f = f' ≫ g)
    (a : (modulePushforward B S hS f).obj K ⟶
      (modulePushforward B S hS (i ≫ f)).obj ((modulePullback B S hS i).obj K))
    (e : (modulePushforward B S hS (i ≫ f)).obj ((modulePullback B S hS i).obj K) ⟶
      (modulePushforward B S hS (f' ≫ g)).obj ((modulePullback B S hS i).obj K))
    (hfac : (modulePushforward B S hS f).map ((modulePullbackAdjunction B S hS i).unit.app K) ≫
          (modulePushforwardSquareComparison B S hS i f' f g comm).app
            ((modulePullback B S hS i).obj K) =
        a ≫ (e ≫ (modulePushforwardCompIso B S hS f' g).inv.app
          ((modulePullback B S hS i).obj K)))
    (s : ((modulePushforward B S hS f).obj K).val.obj (op d.V)) :
    modulePushforwardCounitApp B S hS f' ((modulePullback B S hS i).obj K)
        (smallBaseChangeDiagram f' hf' d.U)
        (((moduleBaseChangeMap f g f' i comm).app K).val.app (op d.U)
          (modulePullbackUnitSection B S hS g ((modulePushforward B S hS f).obj K) d s)) =
      modulePushforwardCounitApp B S hS (f' ≫ g) ((modulePullback B S hS i).obj K)
        (ChartDiagram.comp B S hS f' g (smallBaseChangeDiagram f' hf' d.U).g d.g
          (smallBaseChangeDiagram f' hf' d.U).comm d.comm)
        (e.val.app (op d.V) (a.val.app (op d.V) s)) := by
  rw [val_app_modulePullbackUnitSection_moduleBaseChangeMap B S hS i f' f g comm K d s,
    val_app_apply_of_eq_comp B S hS a
      (e ≫ (modulePushforwardCompIso B S hS f' g).inv.app ((modulePullback B S hS i).obj K))
      hfac d.V s,
    val_app_apply_of_eq_comp B S hS e
      ((modulePushforwardCompIso B S hS f' g).inv.app ((modulePullback B S hS i).obj K))
      rfl d.V (a.val.app (op d.V) s)]
  exact counitApp_smallBaseChangeDiagram_comp B S hS f' g hf' d
    ((modulePullback B S hS i).obj K) (e.val.app (op d.V) (a.val.app (op d.V) s))

/-- The unit section along `i` of the chart component of a section of `f_*K` along `f`, when the
unit composed with the comparison of direct images is a composite with first factor `a`. -/
theorem counitApp_chartDiagramOfSquare_comp_of_eq_comp (comm : i ≫ f = f' ≫ g)
    (a : (modulePushforward B S hS f).obj K ⟶
      (modulePushforward B S hS (i ≫ f)).obj ((modulePullback B S hS i).obj K))
    (hfac : (modulePushforward B S hS f).map ((modulePullbackAdjunction B S hS i).unit.app K) =
      a ≫ (modulePushforwardCompIso B S hS i f).inv.app ((modulePullback B S hS i).obj K))
    (s : ((modulePushforward B S hS f).obj K).val.obj (op d.V)) :
    modulePushforwardCounitApp B S hS (i ≫ f) ((modulePullback B S hS i).obj K)
        (ChartDiagram.comp B S hS i f
          (chartDiagramOfSquare B S hS i f' f g hf hf' d comm).g
          (smallBaseChangeDiagram f hf d.V).g
          (chartDiagramOfSquare B S hS i f' f g hf hf' d comm).comm
          (smallBaseChangeDiagram f hf d.V).comm) (a.val.app (op d.V) s) =
      modulePullbackUnitSection B S hS i K
        (chartDiagramOfSquare B S hS i f' f g hf hf' d comm)
        (modulePushforwardCounitApp B S hS f K
          (smallBaseChangeDiagram f hf d.V) s) := by
  rw [counitApp_chartDiagramOfSquare_comp B S hS i f' f g K hf hf' d comm
      (a.val.app (op d.V) s),
    ← val_app_apply_of_eq_comp B S hS a
      ((modulePushforwardCompIso B S hS i f).inv.app ((modulePullback B S hS i).obj K))
      hfac d.V s]
  exact counitApp_chartDiagramOfSquare_unit B S hS i f' f g K hf hf' d comm s

/-- The base change map of a commutative square on charts: for a section `s` of `f_*K` over `d.V`,
the chart component along `f'` of the value of the base change map at the unit section of `s` along
`g` is the unit section along `i` of the chart component of `s` along `f`. -/
theorem counitApp_val_app_moduleBaseChangeMap_modulePullbackUnitSection
    (comm : i ≫ f = f' ≫ g)
    (s : ((modulePushforward B S hS f).obj K).val.obj (op d.V)) :
    modulePushforwardCounitApp B S hS f' ((modulePullback B S hS i).obj K)
        (smallBaseChangeDiagram f' hf' d.U)
        (((moduleBaseChangeMap f g f' i comm).app K).val.app (op d.U)
          (modulePullbackUnitSection B S hS g ((modulePushforward B S hS f).obj K) d s)) =
      modulePullbackUnitSection B S hS i K
        (chartDiagramOfSquare B S hS i f' f g hf hf' d comm)
        (modulePushforwardCounitApp B S hS f K
          (smallBaseChangeDiagram f hf d.V) s) := by
  have hL : (modulePushforward B S hS f).map
          ((modulePullbackAdjunction B S hS i).unit.app K) ≫
        (modulePushforwardSquareComparison B S hS i f' f g comm).app
          ((modulePullback B S hS i).obj K) =
      ((modulePushforward B S hS f).map ((modulePullbackAdjunction B S hS i).unit.app K) ≫
          (modulePushforwardCompIso B S hS i f).hom.app ((modulePullback B S hS i).obj K)) ≫
        ((eqToHom (congrArg (fun k : X' ⟶ Y ↦ modulePushforward B S hS k) comm)).app
            ((modulePullback B S hS i).obj K) ≫
          (modulePushforwardCompIso B S hS f' g).inv.app
            ((modulePullback B S hS i).obj K)) := by
    simpa only [Category.assoc] using
      (modulePushforward_map_unit_comp_compIso_hom_comp_compIso_inv B S hS i f' f g K comm).symm
  have hR : (modulePushforward B S hS f).map
          ((modulePullbackAdjunction B S hS i).unit.app K) =
      ((modulePushforward B S hS f).map ((modulePullbackAdjunction B S hS i).unit.app K) ≫
          (modulePushforwardCompIso B S hS i f).hom.app ((modulePullback B S hS i).obj K)) ≫
        (modulePushforwardCompIso B S hS i f).inv.app ((modulePullback B S hS i).obj K) := by
    simp
  exact (counitApp_val_app_moduleBaseChangeMap_of_eq_comp B S hS i f' f g K hf' d comm _ _
      hL s).trans
    ((counitApp_smallBaseChangeDiagram_comp_eq_counitApp_chartDiagramOfSquare_comp B S hS i f' f g
        hf hf' d comm ((modulePullback B S hS i).obj K) _).trans
      (counitApp_chartDiagramOfSquare_comp_of_eq_comp B S hS i f' f g K hf hf' d comm _ hR s))

end AlgebraicGeometry.Space
