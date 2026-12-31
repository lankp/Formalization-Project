/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleStructureMapChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartCorrespondenceRingUniverse

/-!
# The homomorphism of structure sheaves on charts

## Main definitions

* `AlgebraicGeometry.Space.comparisonRanPresentation`: a sheaf of sets on the small étale site is
  the restriction of its right Kan extension to étale spaces.
* `AlgebraicGeometry.Space.structureFMap`: the homomorphism of structure sheaves of a morphism `f`
  of algebraic spaces, as an `f`-map.

## Main results

* `AlgebraicGeometry.Space.comparisonRanPresentation_inv`: the inverse of
  `comparisonRanPresentation` is the counit of the adjunction of restriction and Kan extension.
* `AlgebraicGeometry.Space.pushforward_map_comparisonRanPresentation`: the comparison of the two
  direct images at a right Kan extension is the comparison `smallEtaleDirectImageRanIso`.
* `AlgebraicGeometry.Space.descendedHomTypeU_structureFMap`: the homomorphism of the `f`-map
  `structureFMap` to the direct image of the Kan extension is `structureSharpRanSet`.
* `AlgebraicGeometry.Space.counit_app_structureMapApp`: the value of the homomorphism of structure
  sheaves on a chart over `X ×_Y V` is the inverse image of regular functions.
* `AlgebraicGeometry.Space.structureFMap_app`: the `f`-map `structureFMap` is the inverse image of
  regular functions along the morphism of a diagram of charts.
* `AlgebraicGeometry.Space.smallEtaleRingedToposHom_chart`: on a diagram of charts, the homomorphism
  of structure sheaves of `f` is the inverse image of regular functions.

## References

* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03G6](https://stacks.math.columbia.edu/tag/03G6)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A sheaf of sets on the small étale site is the restriction of its right Kan extension to étale
spaces. -/
noncomputable def comparisonRanPresentation (Z : AlgebraicSpaces B S hS)
    (P : Sheaf (SmallEtale.topology B S hS Z.1) (Type u)) :
    P ≅ (smallEtaleComparisonRestriction B S hS Z).obj
      ((smallEtaleComparisonRan B S hS Z).obj P) :=
  ((smallEtaleComparisonRestriction B S hS Z).asEquivalence.counitIso.app P).symm ≪≫
    (smallEtaleComparisonRestriction B S hS Z).mapIso
      ((smallEtaleComparisonRanIso B S hS Z).app P)

/-- The inverse of `comparisonRanPresentation` is the counit of the adjunction of restriction and
Kan extension. -/
theorem comparisonRanPresentation_inv (Z : AlgebraicSpaces B S hS)
    (P : Sheaf (SmallEtale.topology B S hS Z.1) (Type u)) :
    (comparisonRanPresentation B S hS Z P).inv =
      (comparisonAdjunction B S hS Z).counit.app P :=
  restriction_map_ranIso_inv_comp_counitIso B S hS Z P

variable {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)

/-- The presentation of `F` as a restriction corresponds to the comparison of the right Kan
extension with the inverse of the restriction. -/
private theorem inverse_map_comparisonRanPresentation
    (F : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) :
    let E := (smallEtaleComparisonRestriction B S hS X).asEquivalence
    E.inverse.map (comparisonRanPresentation B S hS X F).hom ≫
        E.unitIso.inv.app ((smallEtaleComparisonRan B S hS X).obj F) =
      (smallEtaleComparisonRanIso B S hS X).hom.app F := by
  intro E
  let φ := (smallEtaleComparisonRanIso B S hS X).hom.app F
  have hnat : E.inverse.map (E.functor.map φ) ≫
      E.unitIso.inv.app ((smallEtaleComparisonRan B S hS X).obj F) =
      E.unitIso.inv.app (E.inverse.obj F) ≫ φ := E.unitIso.inv.naturality φ
  have htri : E.inverse.map (E.counitIso.inv.app F) ≫ E.unitIso.inv.app (E.inverse.obj F) =
      𝟙 _ := by
    simp
  have h : E.inverse.map (comparisonRanPresentation B S hS X F).hom =
      E.inverse.map (E.counitIso.inv.app F) ≫ E.inverse.map (E.functor.map φ) :=
    CategoryTheory.Functor.map_comp _ _ _
  refine (congrArg (fun m ↦ m ≫ _) h).trans ((Category.assoc _ _ _).trans ?_)
  exact (congrArg (fun m ↦ _ ≫ m) hnat).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (fun m ↦ m ≫ φ) htri).trans (Category.id_comp _)))

/-- The comparison of the two direct images at a right Kan extension is the comparison
`smallEtaleDirectImageRanIso`. -/
theorem pushforward_map_comparisonRanPresentation
    (F : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) :
    (smallEtaleRingedToposHom B S hS f).toToposHom.pushforward.map
          (comparisonRanPresentation B S hS X F).hom ≫
        (smallEtaleRingedToposHomPushforwardIso B S hS f).hom.app
          ((smallEtaleComparisonRan B S hS X).obj F) =
      (smallEtaleDirectImageRanIso B S hS f).hom.app F := by
  let E := (smallEtaleComparisonRestriction B S hS X).asEquivalence
  let D := spacesDirectImage B S hS f ⋙ smallEtaleComparisonRestriction B S hS Y
  change D.map (E.inverse.map (comparisonRanPresentation B S hS X F).hom) ≫
    (D.map (E.unitIso.inv.app ((smallEtaleComparisonRan B S hS X).obj F)) ≫ 𝟙 _) = _
  rw [Category.comp_id]
  exact (D.map_comp _ _).symm.trans
    (congrArg D.map (inverse_map_comparisonRanPresentation B S hS F))

/-- The homomorphism of structure sheaves of a morphism `f` of algebraic spaces, as an `f`-map. -/
noncomputable def structureFMap :
    FMap B S hS X.1 Y.1 f.hom (structureSetSheaf B S hS X).obj
      (structureSetSheaf B S hS Y).obj :=
  (fMapEquivPushforwardHomRingUniverse B S hS f (structureSetSheaf B S hS X)
      (structureSetSheaf B S hS Y)).symm
    ((smallEtaleRingedTopos B S hS Y).forgetRing.map
      (smallEtaleRingedToposHom B S hS f).fSharp)

/-- The homomorphism of the `f`-map `structureFMap` to the direct image of the Kan extension is
`structureSharpRanSet`. -/
theorem descendedHomTypeU_structureFMap :
    descendedHomTypeU B S hS f (structureSetSheaf B S hS X) (structureSetSheaf B S hS Y)
        ((smallEtaleComparisonRan B S hS X).obj (structureSetSheaf B S hS X))
        (comparisonRanPresentation B S hS X (structureSetSheaf B S hS X))
        (structureFMap B S hS f) =
      structureSharpRanSet B S hS f := by
  have hcomp := fMapEquivPushforwardHomRingUniverse_comparison B S hS f
    (structureSetSheaf B S hS X) (structureSetSheaf B S hS Y)
    ((smallEtaleComparisonRan B S hS X).obj (structureSetSheaf B S hS X))
    (comparisonRanPresentation B S hS X (structureSetSheaf B S hS X))
    (structureFMap B S hS f)
  have happ : (fMapEquivPushforwardHomRingUniverse B S hS f (structureSetSheaf B S hS X)
      (structureSetSheaf B S hS Y)) (structureFMap B S hS f) =
      (smallEtaleRingedTopos B S hS Y).forgetRing.map
        (smallEtaleRingedToposHom B S hS f).fSharp :=
    (fMapEquivPushforwardHomRingUniverse B S hS f (structureSetSheaf B S hS X)
      (structureSetSheaf B S hS Y)).apply_symm_apply _
  rw [happ, forgetRing_map_fSharp] at hcomp
  exact hcomp.symm.trans (Eq.trans (congrArg (fun m ↦ structureSharpSet B S hS f ≫ m)
    (pushforward_map_comparisonRanPresentation B S hS f (structureSetSheaf B S hS X)))
      (structureSharpSet_comp_ranIso B S hS f))

/-- The value of the homomorphism of structure sheaves on a chart over `X ×_Y V` is the inverse
image of regular functions. -/
theorem counit_app_structureMapApp (U : SmallEtale B S hS X.1) (V : SmallEtale B S hS Y.1)
    (k : (comparisonFunctor B S hS X).obj U ⟶ chartBaseChange B S hS f V)
    (g : (SmallEtale.toOver B S hS X.1).obj U ⟶ (SmallEtale.toOver B S hS Y.1).obj V)
    (hkg : chartBaseChangeMap B S hS f V (StructuredArrow.mk (Y := op U) k.op) = g)
    (s : (structureSetSheaf B S hS Y).obj.obj (op V)) :
    ((comparisonAdjunction B S hS X).counit.app (structureSetSheaf B S hS X)).hom.app (op U)
        (((smallEtaleComparisonRan B S hS X).obj (structureSetSheaf B S hS X)).obj.map k.op
          (structureMapApp B S hS f V s)) =
      Scheme.Γ.map (op ((BigFppfOver.toScheme B S hS).map g)) s := by
  subst hkg
  exact chartProjection_structureMapApp B S hS f V (StructuredArrow.mk (Y := op U) k.op) s

/-- The `f`-map `structureFMap` is the inverse image of regular functions along the morphism of a
diagram of charts. -/
theorem structureFMap_app (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (s : (structureSetSheaf B S hS Y).obj.obj (op d.V)) :
    (structureFMap B S hS f).app d s =
      Scheme.Γ.map (op ((BigFppfOver.toScheme B S hS).map d.g)) s := by
  let r := comparisonRanPresentation B S hS X (structureSetSheaf B S hS X)
  let e := baseChangeArrowOfChartDiagram B S hS f d
  have hsec : fMapDescendedSectionTypeU B S hS f (structureSetSheaf B S hS X)
        (structureSetSheaf B S hS Y)
        ((smallEtaleComparisonRan B S hS X).obj (structureSetSheaf B S hS X)) r
        (structureFMap B S hS f) d.V s = structureMapApp B S hS f d.V s :=
    congrArg (fun m ↦ m.hom.app (op d.V) s) (descendedHomTypeU_structureFMap B S hS f)
  have hres := descendedSectionTypeU_restrict B S hS f (structureSetSheaf B S hS X)
    (structureSetSheaf B S hS Y)
    ((smallEtaleComparisonRan B S hS X).obj (structureSetSheaf B S hS X)) r
    (structureFMap B S hS f) d.U d.V e s
  have hd : (structureFMap B S hS f).app (chartDiagramOfBaseChangeArrow B S hS f d.U d.V e) s =
      (structureFMap B S hS f).app d s := by
    obtain ⟨U, V, g, hc⟩ := d
    exact FMap.app_congr B S hS f (structureFMap B S hS f)
      (chartDiagramOfBaseChangeArrow_baseChangeArrow_g B S hS f ⟨U, V, g, hc⟩) s
  rw [hsec, hd] at hres
  refine ((Sheaf.iso_inv_hom_app_apply r (op d.U) ((structureFMap B S hS f).app d s)).symm.trans
    (congrArg (fun y ↦ r.inv.hom.app (op d.U) y) hres).symm).trans ?_
  exact (Sheaf.hom_congr_app_apply (comparisonRanPresentation_inv B S hS X
    (structureSetSheaf B S hS X)) (op d.U) _).trans (counit_app_structureMapApp B S hS f d.U d.V e
      d.g (chartDiagramOfBaseChangeArrow_baseChangeArrow_g B S hS f d) s)

/-- On a diagram of charts, the homomorphism of structure sheaves of `f` is the inverse image of
regular functions. -/
theorem smallEtaleRingedToposHom_chart (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (s : ((smallEtaleRingedTopos B S hS Y).forgetRing.obj
      (smallEtaleRingedTopos B S hS Y).O).obj.obj (op d.V)) :
    let RX := smallEtaleRingedTopos B S hS X
    let RY := smallEtaleRingedTopos B S hS Y
    let ξ := (fMapEquivPushforwardHomRingUniverse B S hS f
      (RX.forgetRing.obj RX.O) (RY.forgetRing.obj RY.O)).symm
        (RY.forgetRing.map (smallEtaleRingedToposHom B S hS f).fSharp)
    ξ.app d s =
      Scheme.Γ.map (op ((BigFppfOver.toScheme B S hS).map d.g)) s :=
  structureFMap_app B S hS f d s

end AlgebraicGeometry.Space

end
