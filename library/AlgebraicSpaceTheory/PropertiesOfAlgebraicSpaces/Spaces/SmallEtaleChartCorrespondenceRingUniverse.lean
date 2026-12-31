/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleChartCorrespondenceRingUniverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStructureMapComp

/-!
# Maps of sheaves over a morphism of algebraic spaces

## Main definitions

* `AlgebraicGeometry.Space.spacesDirectImageRestrictionTypeU`: the direct image along `f` on the
  sites of étale spaces, restricted to the étale charts of `Y`.
* `AlgebraicGeometry.Space.fMapSectionConeTypeU`: the cone of the values of an `f`-map on the charts
  over `X ×_Y V`.
* `AlgebraicGeometry.Space.fMapDescendedSectionTypeU`: the section over `X ×_Y V` that an `f`-map
  assigns to a section over the chart `V` of `Y`.
* `AlgebraicGeometry.Space.descendedHomTypeU`: the homomorphism from `G` to the direct image that an
  `f`-map defines, for the restriction of a sheaf on étale spaces.
* `AlgebraicGeometry.Space.fMapOfPushforwardHomTypeU`: the `f`-map of a homomorphism from `G` to the
  direct image.
* `AlgebraicGeometry.Space.descendedHomEquivTypeU`: the `f`-maps from `G` to the restriction of a
  sheaf `H` on étale spaces are the homomorphisms from `G` to the direct image of `H`.
* `AlgebraicGeometry.Space.fMapEquivPushforwardHomRingUniverse`: the `f`-maps from `G` to `F` are
  the homomorphisms from `G` to the direct image of `F`.

## Main results

* `AlgebraicGeometry.Space.FMap.app_congr`: an `f`-map depends on the morphism of a diagram of
  charts, not on the proof that it commutes.
* `AlgebraicGeometry.Space.FMap.ext_app`: two `f`-maps with the same maps of sections are equal.
* `AlgebraicGeometry.Space.spacesEtale_section_ext_charts`: two sections of a sheaf over an étale
  space over `X` are equal if their restrictions to all charts are.
* `AlgebraicGeometry.Space.descendedSectionTypeU_restrict`: the restriction of the section over `X
  ×_Y V` to a chart `U` is the value of the `f`-map on the diagram of `U` and `V`.
* `AlgebraicGeometry.Space.descendedSectionTypeU_naturality`: the sections over `X ×_Y V` are
  compatible with restriction in `V`.
* `AlgebraicGeometry.Space.descendedHomTypeU_map`: the homomorphism of an `f`-map is compatible with
  morphisms of sheaves on étale spaces.
* `AlgebraicGeometry.Space.fMapEquivPushforwardHomRingUniverse_comparison`: the homomorphism of an
  `f`-map becomes the one of `descendedHomTypeU` if `F` is the restriction of a sheaf on étale
  spaces.
* `AlgebraicGeometry.Space.fMapEquivPushforwardHomRingUniverse_chart`: the homomorphism of an
  `f`-map has on every diagram of charts the value of the `f`-map.

## References

* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03G3](https://stacks.math.columbia.edu/tag/03G3)
* [Stacks Project, Tag 03G4](https://stacks.math.columbia.edu/tag/03G4)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.Sheaf

universe w v₁ u₁

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {P Q : Sheaf J (Type w)}

/-- Equal homomorphisms of sheaves of sets have equal values on sections. -/
theorem hom_congr_app_apply {a b : P ⟶ Q} (h : a = b) (W : Cᵒᵖ) (x : P.obj.obj W) :
    a.hom.app W x = b.hom.app W x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun m ↦ m.hom) h) W) x

/-- The inverse of an isomorphism of sheaves of sets is its inverse on sections. -/
theorem iso_inv_hom_app_apply (e : P ≅ Q) (W : Cᵒᵖ) (x : P.obj.obj W) :
    e.inv.hom.app W (e.hom.hom.app W x) = x :=
  hom_congr_app_apply e.hom_inv_id W x

end CategoryTheory.Sheaf

namespace AlgebraicGeometry.Space

universe u v w

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)

/-- An `f`-map depends on the morphism of a diagram of charts, not on the proof that it commutes. -/
theorem FMap.app_congr {P : (SmallEtale B S hS X.1)ᵒᵖ ⥤ Type v}
    {Q : (SmallEtale B S hS Y.1)ᵒᵖ ⥤ Type w}
    (ξ : FMap B S hS X.1 Y.1 f.hom P Q)
    {U : SmallEtale B S hS X.1} {V : SmallEtale B S hS Y.1}
    {g g' : (SmallEtale.toOver B S hS X.1).obj U ⟶ (SmallEtale.toOver B S hS Y.1).obj V}
    {hc : U.1.hom ≫ f.hom = yoneda.map g ≫ V.1.hom}
    {hc' : U.1.hom ≫ f.hom = yoneda.map g' ≫ V.1.hom}
    (hg : g = g') (s : Q.obj (op V)) :
    ξ.app ⟨U, V, g, hc⟩ s = ξ.app ⟨U, V, g', hc'⟩ s := by
  cases hg
  rfl

/-- Two `f`-maps with the same maps of sections are equal. -/
theorem FMap.ext_app {P : (SmallEtale B S hS X.1)ᵒᵖ ⥤ Type v}
    {Q : (SmallEtale B S hS Y.1)ᵒᵖ ⥤ Type w}
    {ξ η : FMap B S hS X.1 Y.1 f.hom P Q} (h : ξ.app = η.app) : ξ = η := by
  cases ξ
  cases η
  cases h
  rfl

/-- Two sections of a sheaf over an étale space over `X` are equal if their restrictions to all
charts are. -/
theorem spacesEtale_section_ext_charts (Z : AlgebraicSpaces B S hS) (A : SpacesEtale B S hS Z)
    (Q : Sheaf (SpacesEtale.topology B S hS Z) (Type u)) {a b : Q.obj.obj (op A)}
    (h : ∀ (U : SmallEtale B S hS Z.1) (k : (comparisonFunctor B S hS Z).obj U ⟶ A),
      Q.obj.map k.op a = Q.obj.map k.op b) : a = b :=
  spacesEtale_section_ext B S hS Z A Q fun k ↦ h k.right.unop k.hom.unop

/-- The direct image along `f` on the sites of étale spaces, restricted to the étale charts of `Y`.
-/
noncomputable abbrev spacesDirectImageRestrictionTypeU :
    Sheaf (SpacesEtale.topology B S hS X) (Type u) ⥤
      Sheaf (SmallEtale.topology B S hS Y.1) (Type u) :=
  spacesDirectImage B S hS f ⋙ smallEtaleComparisonRestriction B S hS Y

/-! ### The section of a spaces-étale sheaf attached to an `f`-map -/

section Descend

variable (F : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
  (G : Sheaf (SmallEtale.topology B S hS Y.1) (Type u))
  (H : Sheaf (SpacesEtale.topology B S hS X) (Type u))
  (i : F ≅ (smallEtaleComparisonRestriction B S hS X).obj H)
  (ξ : FMap B S hS X.1 Y.1 f.hom F.obj G.obj)

/-- The values of an `f`-map on two charts over `X ×_Y V` are compatible with restriction. -/
theorem fMap_app_chartDiagramOfBaseChangeArrow {V : SmallEtale B S hS Y.1}
    {U U' : SmallEtale B S hS X.1}
    (k : (comparisonFunctor B S hS X).obj U ⟶ chartBaseChange B S hS f V)
    (k' : (comparisonFunctor B S hS X).obj U' ⟶ chartBaseChange B S hS f V) (m : U' ⟶ U)
    (h : (comparisonFunctor B S hS X).map m ≫ k = k') (s : G.obj.obj (op V)) :
    ξ.app (chartDiagramOfBaseChangeArrow B S hS f U' V k') s =
      F.obj.map m.op (ξ.app (chartDiagramOfBaseChangeArrow B S hS f U V k) s) := by
  have hid : (spacesBaseChange B S hS f).functor.map ((comparisonFunctor B S hS Y).map (𝟙 V)) =
      𝟙 _ := (congrArg (spacesBaseChange B S hS f).functor.map
    ((comparisonFunctor B S hS Y).map_id V)).trans ((spacesBaseChange B S hS f).functor.map_id _)
  have hc := (chartDiagram_square_iff B S hS f k k' m (𝟙 V)).mp
    (h.trans ((Category.comp_id _).symm.trans (congrArg (fun a ↦ k' ≫ a) hid.symm)))
  exact (congrArg (ξ.app (chartDiagramOfBaseChangeArrow B S hS f U' V k'))
    (ConcreteCategory.congr_hom (G.obj.map_id (op V)) s)).symm.trans
      (ξ.naturality (chartDiagramOfBaseChangeArrow B S hS f U V k)
        (chartDiagramOfBaseChangeArrow B S hS f U' V k') m (𝟙 V) hc s)

/-- The cone of the values of an `f`-map on the charts over `X ×_Y V`. -/
noncomputable def fMapSectionConeTypeU (V : SmallEtale B S hS Y.1) :
    Cone (StructuredArrow.proj (op (chartBaseChange B S hS f V))
      (comparisonFunctor B S hS X).op ⋙
        ((smallEtaleComparisonRestriction B S hS X).obj H).obj) where
  pt := G.obj.obj (op V)
  π :=
    { app := fun k ↦ TypeCat.ofHom (fun s ↦ i.hom.hom.app k.right
        (ξ.app (chartDiagramOfBaseChangeArrow B S hS f k.right.unop V k.hom.unop) s))
      naturality := by
        intro k k' m
        apply TypeCat.homEquiv.injective
        funext s
        exact (congrArg (fun t ↦ i.hom.hom.app k'.right t)
          (fMap_app_chartDiagramOfBaseChangeArrow B S hS f F G ξ k.hom.unop k'.hom.unop
            m.right.unop (congrArg Quiver.Hom.unop m.w) s)).trans
          (ConcreteCategory.congr_hom (i.hom.hom.naturality m.right)
            (ξ.app (chartDiagramOfBaseChangeArrow B S hS f k.right.unop V k.hom.unop) s)) }

/-- The section over `X ×_Y V` that an `f`-map assigns to a section over the chart `V` of `Y`. -/
noncomputable def fMapDescendedSectionTypeU (V : SmallEtale B S hS Y.1) :
    G.obj.obj (op V) → H.obj.obj (op (chartBaseChange B S hS f V)) := fun s ↦
  (comparisonUnitIso B S hS X H).inv.hom.app (op (chartBaseChange B S hS f V))
    ((ranIsLimit B S hS X (chartBaseChange B S hS f V)
        ((smallEtaleComparisonRestriction B S hS X).obj H)).lift
      (fMapSectionConeTypeU B S hS f F G H i ξ V) s)

/-- The restriction of the section over `X ×_Y V` to a chart `U` is the value of the `f`-map on the
diagram of `U` and `V`. -/
theorem descendedSectionTypeU_restrict (U : SmallEtale B S hS X.1)
    (V : SmallEtale B S hS Y.1)
    (k : (comparisonFunctor B S hS X).obj U ⟶ chartBaseChange B S hS f V)
    (s : G.obj.obj (op V)) :
    H.obj.map k.op (fMapDescendedSectionTypeU B S hS f F G H i ξ V s) =
      i.hom.hom.app (op U)
        (ξ.app (chartDiagramOfBaseChangeArrow B S hS f U V k) s) := by
  have hcone : (ranProj B S hS X (chartBaseChange B S hS f V)
        (StructuredArrow.mk k.op)).app ((smallEtaleComparisonRestriction B S hS X).obj H)
        ((ranIsLimit B S hS X (chartBaseChange B S hS f V)
          ((smallEtaleComparisonRestriction B S hS X).obj H)).lift
            (fMapSectionConeTypeU B S hS f F G H i ξ V) s) =
      i.hom.hom.app (op U)
        (ξ.app (chartDiagramOfBaseChangeArrow B S hS f U V k) s) := by
    rw [ranProj_app_apply]
    exact ConcreteCategory.congr_hom ((ranIsLimit B S hS X (chartBaseChange B S hS f V)
      ((smallEtaleComparisonRestriction B S hS X).obj H)).fac
        (fMapSectionConeTypeU B S hS f F G H i ξ V) (StructuredArrow.mk k.op)) s
  have hkey : ((comparisonAdjunction B S hS X).unit.app H).hom.app
        (op (chartBaseChange B S hS f V))
        (fMapDescendedSectionTypeU B S hS f F G H i ξ V s) =
      (ranIsLimit B S hS X (chartBaseChange B S hS f V)
        ((smallEtaleComparisonRestriction B S hS X).obj H)).lift
          (fMapSectionConeTypeU B S hS f F G H i ξ V) s := by
    rw [← comparisonUnitIso_hom]
    exact Sheaf.hom_congr_app_apply (comparisonUnitIso B S hS X H).inv_hom_id _ _
  refine (ranProj_unit_app B S hS X (chartBaseChange B S hS f V) H (StructuredArrow.mk k.op)
    (fMapDescendedSectionTypeU B S hS f F G H i ξ V s)).symm.trans ?_
  rw [hkey]
  exact hcone

/-- The sections over `X ×_Y V` are compatible with restriction in `V`. -/
theorem descendedSectionTypeU_naturality {V V' : SmallEtale B S hS Y.1} (j : V' ⟶ V)
    (s : G.obj.obj (op V)) :
    fMapDescendedSectionTypeU B S hS f F G H i ξ V' (G.obj.map j.op s) =
      H.obj.map ((spacesBaseChange B S hS f).functor.map
        ((comparisonFunctor B S hS Y).map j)).op
          (fMapDescendedSectionTypeU B S hS f F G H i ξ V s) := by
  refine spacesEtale_section_ext B S hS X (chartBaseChange B S hS f V') H (fun k ↦ ?_)
  let k' := k.hom.unop ≫ (spacesBaseChange B S hS f).functor.map
    ((comparisonFunctor B S hS Y).map j)
  have hc := (chartDiagram_square_iff B S hS f k' k.hom.unop (𝟙 k.right.unop) j).mp
    ((congrArg (fun a ↦ a ≫ k') ((comparisonFunctor B S hS X).map_id k.right.unop)).trans
      (Category.id_comp _))
  have hn : ξ.app (chartDiagramOfBaseChangeArrow B S hS f k.right.unop V' k.hom.unop)
        (G.obj.map j.op s) =
      ξ.app (chartDiagramOfBaseChangeArrow B S hS f k.right.unop V k') s :=
    (ξ.naturality (chartDiagramOfBaseChangeArrow B S hS f k.right.unop V k')
      (chartDiagramOfBaseChangeArrow B S hS f k.right.unop V' k.hom.unop)
      (𝟙 k.right.unop) j hc s).trans
      (ConcreteCategory.congr_hom (F.obj.map_id (op k.right.unop)) _)
  have hr : H.obj.map k.hom (H.obj.map ((spacesBaseChange B S hS f).functor.map
        ((comparisonFunctor B S hS Y).map j)).op
          (fMapDescendedSectionTypeU B S hS f F G H i ξ V s)) =
      H.obj.map k'.op (fMapDescendedSectionTypeU B S hS f F G H i ξ V s) :=
    (ConcreteCategory.congr_hom (H.obj.map_comp ((spacesBaseChange B S hS f).functor.map
      ((comparisonFunctor B S hS Y).map j)).op k.hom) _).symm
  rw [hr]
  exact (descendedSectionTypeU_restrict B S hS f F G H i ξ k.right.unop V' k.hom.unop
    (G.obj.map j.op s)).trans ((congrArg (fun x ↦ i.hom.hom.app (op k.right.unop) x) hn).trans
      (descendedSectionTypeU_restrict B S hS f F G H i ξ k.right.unop V k' s).symm)

/-- The homomorphism from `G` to the direct image that an `f`-map defines, for the restriction of a
sheaf on étale spaces. -/
noncomputable def descendedHomTypeU :
    G ⟶ (spacesDirectImageRestrictionTypeU B S hS f).obj H :=
  ⟨{ app := fun V ↦ TypeCat.ofHom (fMapDescendedSectionTypeU B S hS f F G H i ξ V.unop)
     naturality := by
       intro V V' j
       apply TypeCat.homEquiv.injective
       funext s
       exact descendedSectionTypeU_naturality B S hS f F G H i ξ j.unop s }⟩

end Descend

/-! ### The bijection, for a presented source sheaf -/

section Equiv

variable (F : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
  (G : Sheaf (SmallEtale.topology B S hS Y.1) (Type u))
  (H : Sheaf (SpacesEtale.topology B S hS X) (Type u))
  (i : F ≅ (smallEtaleComparisonRestriction B S hS X).obj H)

/-- The restrictions of a section over `X ×_Y V` to the charts of two diagrams are compatible. -/
theorem map_baseChangeArrowOfChartDiagram (d d' : ChartDiagram B S hS X.1 Y.1 f.hom)
    (a : d'.U ⟶ d.U) (b : d'.V ⟶ d.V)
    (hab : (SmallEtale.toOver B S hS X.1).map a ≫ d.g = d'.g ≫ (SmallEtale.toOver B S hS Y.1).map b)
    (t : H.obj.obj (op (chartBaseChange B S hS f d.V))) :
    H.obj.map (baseChangeArrowOfChartDiagram B S hS f d').op
        (H.obj.map ((spacesBaseChange B S hS f).functor.map
          ((comparisonFunctor B S hS Y).map b)).op t) =
      H.obj.map ((comparisonFunctor B S hS X).map a).op
        (H.obj.map (baseChangeArrowOfChartDiagram B S hS f d).op t) := by
  have hs := (chartDiagram_square_iff B S hS f (baseChangeArrowOfChartDiagram B S hS f d)
    (baseChangeArrowOfChartDiagram B S hS f d') a b).mpr (by
      rw [chartDiagramOfBaseChangeArrow_baseChangeArrow_g,
        chartDiagramOfBaseChangeArrow_baseChangeArrow_g]
      exact hab)
  exact (H.obj.map_comp_apply _ _ t).symm.trans ((congrArg
    (fun k : (comparisonFunctor B S hS X).obj d'.U ⟶ chartBaseChange B S hS f d.V ↦
      H.obj.map k.op t) hs.symm).trans (H.obj.map_comp_apply _ _ t))

/-- The `f`-map of a homomorphism from `G` to the direct image. -/
noncomputable def fMapOfPushforwardHomTypeU
    (ψ : G ⟶ (spacesDirectImageRestrictionTypeU B S hS f).obj H) :
    FMap B S hS X.1 Y.1 f.hom F.obj G.obj where
  app d s := i.inv.hom.app (op d.U)
    (H.obj.map (baseChangeArrowOfChartDiagram B S hS f d).op (ψ.hom.app (op d.V) s))
  naturality d d' a b hab s := by
    change i.inv.hom.app (op d'.U)
      (H.obj.map (baseChangeArrowOfChartDiagram B S hS f d').op
        (ψ.hom.app (op d'.V) (G.obj.map b.op s))) =
      F.obj.map a.op (i.inv.hom.app (op d.U)
        (H.obj.map (baseChangeArrowOfChartDiagram B S hS f d).op
          (ψ.hom.app (op d.V) s)))
    rw [NatTrans.naturality_apply ψ.hom b.op s]
    exact (congrArg (fun y ↦ i.inv.hom.app (op d'.U) y)
      (map_baseChangeArrowOfChartDiagram B S hS f H d d' a b hab _)).trans
      (NatTrans.naturality_apply i.inv.hom a.op _)

/-- The `f`-map of the homomorphism of an `f`-map `ξ` is `ξ`. -/
theorem fMapOfPushforwardHomTypeU_descendedHomTypeU
    (ξ : FMap B S hS X.1 Y.1 f.hom F.obj G.obj) :
    fMapOfPushforwardHomTypeU B S hS f F G H i (descendedHomTypeU B S hS f F G H i ξ) = ξ := by
  refine FMap.ext_app B S hS f ?_
  funext d s
  change i.inv.hom.app (op d.U)
    (H.obj.map (baseChangeArrowOfChartDiagram B S hS f d).op
      (fMapDescendedSectionTypeU B S hS f F G H i ξ d.V s)) = _
  rw [descendedSectionTypeU_restrict]
  have hx : ξ.app (chartDiagramOfBaseChangeArrow B S hS f d.U d.V
      (baseChangeArrowOfChartDiagram B S hS f d)) s = ξ.app d s := by
    obtain ⟨U, V, g, hc⟩ := d
    exact FMap.app_congr B S hS f ξ
      (chartDiagramOfBaseChangeArrow_baseChangeArrow_g B S hS f ⟨U, V, g, hc⟩) s
  rw [hx]
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg (fun k ↦ k.hom) i.hom_inv_id) (op d.U)) (ξ.app d s)

/-- The `f`-maps from `G` to the restriction of a sheaf `H` on étale spaces are the homomorphisms
from `G` to the direct image of `H`. -/
noncomputable def descendedHomEquivTypeU :
    FMap B S hS X.1 Y.1 f.hom F.obj G.obj ≃
      (G ⟶ (spacesDirectImageRestrictionTypeU B S hS f).obj H) where
  toFun := descendedHomTypeU B S hS f F G H i
  invFun := fMapOfPushforwardHomTypeU B S hS f F G H i
  left_inv ξ := fMapOfPushforwardHomTypeU_descendedHomTypeU B S hS f F G H i ξ
  right_inv ψ := by
    apply Sheaf.hom_ext
    ext V s
    obtain ⟨V⟩ := V
    refine spacesEtale_section_ext_charts B S hS X (chartBaseChange B S hS f V) H
      (fun U k ↦ ?_)
    change H.obj.map k.op
      (fMapDescendedSectionTypeU B S hS f F G H i
        (fMapOfPushforwardHomTypeU B S hS f F G H i ψ) V s) =
      H.obj.map k.op (ψ.hom.app (op V) s)
    refine (descendedSectionTypeU_restrict B S hS f F G H i
      (fMapOfPushforwardHomTypeU B S hS f F G H i ψ) U V k s).trans ?_
    change i.hom.hom.app (op U)
      (i.inv.hom.app (op U)
        (H.obj.map (baseChangeArrowOfChartDiagram B S hS f
          (chartDiagramOfBaseChangeArrow B S hS f U V k)).op
            (ψ.hom.app (op V) s))) = _
    rw [baseChangeArrowOfChartDiagram_chartDiagram]
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg (fun k ↦ k.hom) i.inv_hom_id) (op U)) _

/-- The homomorphism of an `f`-map is compatible with morphisms of sheaves on étale spaces. -/
theorem descendedHomTypeU_map (ξ : FMap B S hS X.1 Y.1 f.hom F.obj G.obj)
    (H' : Sheaf (SpacesEtale.topology B S hS X) (Type u))
    (i' : F ≅ (smallEtaleComparisonRestriction B S hS X).obj H')
    (α : H ⟶ H')
    (hα : (smallEtaleComparisonRestriction B S hS X).map α = i.inv ≫ i'.hom) :
    descendedHomTypeU B S hS f F G H i ξ ≫
        (spacesDirectImageRestrictionTypeU B S hS f).map α =
      descendedHomTypeU B S hS f F G H' i' ξ := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  apply TypeCat.homEquiv.injective
  funext s
  obtain ⟨V⟩ := V
  refine spacesEtale_section_ext_charts B S hS X (chartBaseChange B S hS f V) H'
    (fun U k ↦ ?_)
  change H'.obj.map k.op
    (α.hom.app _ (fMapDescendedSectionTypeU B S hS f F G H i ξ V s)) =
      H'.obj.map k.op (fMapDescendedSectionTypeU B S hS f F G H' i' ξ V s)
  rw [← NatTrans.naturality_apply α.hom k.op
    (fMapDescendedSectionTypeU B S hS f F G H i ξ V s)]
  refine (congrArg (fun t ↦ α.hom.app (op ((comparisonFunctor B S hS X).obj U)) t)
    (descendedSectionTypeU_restrict B S hS f F G H i ξ U V k s)).trans ?_
  refine Eq.trans ?_ (descendedSectionTypeU_restrict B S hS f F G H' i' ξ U V k s).symm
  have he : i.hom ≫ (smallEtaleComparisonRestriction B S hS X).map α = i'.hom := by
    rw [hα]
    simp
  exact Sheaf.hom_congr_app_apply he _ _

end Equiv

/-! ### The chart correspondence -/

section Main

variable (F : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
  (G : Sheaf (SmallEtale.topology B S hS Y.1) (Type u))

/-- The `f`-maps from `G` to `F` are the homomorphisms from `G` to the direct image of `F`. -/
noncomputable def fMapEquivPushforwardHomRingUniverse :
    FMap B S hS X.1 Y.1 f.hom F.obj G.obj ≃
      (G ⟶ (smallEtaleRingedToposHom B S hS f).toToposHom.pushforward.obj F) :=
  (descendedHomEquivTypeU B S hS f F G
      ((smallEtaleComparisonRestriction B S hS X).objPreimage F)
      ((smallEtaleComparisonRestriction B S hS X).objObjPreimageIso F).symm).trans
    ((Iso.refl G).homCongr
      ((smallEtaleRingedToposHom B S hS f).toToposHom.pushforward.mapIso
          ((smallEtaleComparisonRestriction B S hS X).objObjPreimageIso F).symm ≪≫
        (smallEtaleRingedToposHomPushforwardIso B S hS f).app
          ((smallEtaleComparisonRestriction B S hS X).objPreimage F)).symm)

/-- The homomorphism of an `f`-map becomes the one of `descendedHomTypeU` if `F` is the restriction
of a sheaf on étale spaces. -/
theorem fMapEquivPushforwardHomRingUniverse_comparison
    (H : Sheaf (SpacesEtale.topology B S hS X) (Type u))
    (i : F ≅ (smallEtaleComparisonRestriction B S hS X).obj H)
    (ξ : FMap B S hS X.1 Y.1 f.hom F.obj G.obj) :
    fMapEquivPushforwardHomRingUniverse B S hS f F G ξ ≫
        (smallEtaleRingedToposHom B S hS f).toToposHom.pushforward.map i.hom ≫
        (smallEtaleRingedToposHomPushforwardIso B S hS f).hom.app H =
      descendedHomTypeU B S hS f F G H i ξ := by
  let R := smallEtaleComparisonRestriction B S hS X
  let P := (smallEtaleRingedToposHom B S hS f).toToposHom.pushforward
  let n := smallEtaleRingedToposHomPushforwardIso B S hS f
  let H₀ := R.objPreimage F
  let i₀ : F ≅ R.obj H₀ := (R.objObjPreimageIso F).symm
  let α : H₀ ⟶ H := R.preimage (i₀.inv ≫ i.hom)
  have hα : R.map α = i₀.inv ≫ i.hom := R.map_preimage _
  have hnat : P.map (R.map α) ≫ n.hom.app H =
      n.hom.app H₀ ≫ (spacesDirectImageRestrictionTypeU B S hS f).map α := n.hom.naturality _
  change (𝟙 G ≫ descendedHomTypeU B S hS f F G H₀ i₀ ξ ≫ (n.inv.app H₀ ≫ P.map i₀.inv)) ≫
    P.map i.hom ≫ n.hom.app H = _
  simp only [Category.id_comp]
  calc _ = descendedHomTypeU B S hS f F G H₀ i₀ ξ ≫ n.inv.app H₀ ≫ P.map (R.map α) ≫
          n.hom.app H := by
        rw [hα, CategoryTheory.Functor.map_comp]
        simp only [Category.assoc]
    _ = descendedHomTypeU B S hS f F G H₀ i₀ ξ ≫
          (spacesDirectImageRestrictionTypeU B S hS f).map α := by
        rw [hnat, Iso.inv_hom_id_app_assoc]
    _ = _ := descendedHomTypeU_map B S hS f F G H₀ i₀ ξ H i _ hα

/-- The homomorphism of an `f`-map has on every diagram of charts the value of the `f`-map. -/
theorem fMapEquivPushforwardHomRingUniverse_chart :
    IsChartCorrespondence B S hS f F G
      (fMapEquivPushforwardHomRingUniverse B S hS f F G) := by
  intro H i ξ d h hh s
  dsimp only
  change i.hom.hom.app (op d.U) (ξ.app d s) = H.obj.map h.op
    ((fMapEquivPushforwardHomRingUniverse B S hS f F G ξ ≫
      (smallEtaleRingedToposHom B S hS f).toToposHom.pushforward.map i.hom ≫
      (smallEtaleRingedToposHomPushforwardIso B S hS f).hom.app H).hom.app (op d.V) s)
  rw [fMapEquivPushforwardHomRingUniverse_comparison]
  change i.hom.hom.app (op d.U) (ξ.app d s) = H.obj.map h.op
    (fMapDescendedSectionTypeU B S hS f F G H i ξ d.V s)
  rw [descendedSectionTypeU_restrict]
  congr 1
  obtain ⟨U, V, g, hc⟩ := d
  exact (FMap.app_congr B S hS f ξ
    (chartDiagramOfBaseChangeArrow_g_eq B S hS f ⟨U, V, g, hc⟩ h (eq_of_heq hh)) s).symm

end Main

end AlgebraicGeometry.Space

end
