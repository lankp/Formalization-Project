/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartCorrespondenceComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStructureMapComp

/-!
# Composition of `f`-maps

Let $f : X → Y$ and $g : Y → Z$ be morphisms of algebraic spaces over $S$. This file composes a
$g$-map from $R$ to $Q$ with an $f$-map from $Q$ to $P$, for sheaves of sets $P$, $Q$, $R$ on the
small étale sites of $X$, $Y$, $Z$. A chart diagram over $f ≫ g$ need not factor through a chart of
$Y$. So the composite is defined through the bijection
`AlgebraicGeometry.Space.fmapDirectImageEquiv` between $f$-maps and homomorphisms $Q → f_*P$.

## Main definitions

* `AlgebraicGeometry.Space.FMap.comp`: the composite of a $g$-map and an $f$-map.
* `AlgebraicGeometry.Space.ChartDiagram.comp`: the composite of two chart diagrams with the same
  middle chart.
* `AlgebraicGeometry.Space.ranSpacesHom`: a homomorphism $Q → f_*P$, transported to the spaces-étale
  site of $Y$.

## Main results

* `AlgebraicGeometry.Space.FMap.comp_app`: on a composite of chart diagrams, the composite $f$-map
  is the composite of the two components.
* `AlgebraicGeometry.Space.fmapDirectImageEquiv_comp`, `AlgebraicGeometry.Space.FMap.comp_unique`:
  the composite is the only $(f ≫ g)$-map whose homomorphism is $R → g_*Q → g_*f_*P → (f ≫ g)_*P$.
* `AlgebraicGeometry.Space.fmapRan_comp`: the same homomorphism in terms of right Kan extensions.

## Implementation notes

The sections of the right Kan extension have two spellings that agree by definition but not at
implicit transparency. Each lemma uses one of them.

## References

* [Stacks Project, Tag 03G4](https://stacks.math.columbia.edu/tag/03G4)
* [Stacks Project, Tag 03G3](https://stacks.math.columbia.edu/tag/03G3)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y Z : AlgebraicSpaces B S hS}

/-! ### A homomorphism into the direct image, transported to the spaces-étale site -/

/-- The homomorphism on the spaces-étale site of $Y$ that corresponds to a homomorphism
`ψ : Q ⟶ f_*P` of sheaves of sets on the small étale site of $Y$ under the equivalence of the
sheaves on the small étale and on the spaces-étale site, with values in right Kan extensions. -/
noncomputable def ranSpacesHom (f : X ⟶ Y)
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (Q : Sheaf (SmallEtale.topology B S hS Y.1) (Type u))
    (ψ : Q ⟶ (smallEtaleDirectImage B S hS f).obj P) :
    (smallEtaleComparisonRan B S hS Y).obj Q ⟶
      (spacesDirectImage B S hS f).obj ((smallEtaleComparisonRan B S hS X).obj P) :=
  ((smallEtaleComparisonRanIso B S hS Y).inv.app Q ≫
      (smallEtaleComparisonRestriction B S hS Y).asEquivalence.inverse.map ψ ≫
      (smallEtaleComparisonRestriction B S hS Y).asEquivalence.unitIso.inv.app
        ((spacesDirectImage B S hS f).obj
          ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj P))) ≫
    (spacesDirectImage B S hS f).map ((smallEtaleComparisonRanIso B S hS X).hom.app P)

/-- The restriction of `AlgebraicGeometry.Space.ranSpacesHom` to the small étale site is the given
homomorphism, up to the counit of the Kan extension and the comparison of direct images. -/
theorem restriction_map_ranSpacesHom (f : X ⟶ Y)
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (Q : Sheaf (SmallEtale.topology B S hS Y.1) (Type u))
    (ψ : Q ⟶ (smallEtaleDirectImage B S hS f).obj P) :
    (smallEtaleComparisonRestriction B S hS Y).map (ranSpacesHom B S hS f P Q ψ) =
      (comparisonAdjunction B S hS Y).counit.app Q ≫
        ψ ≫ (smallEtaleDirectImageRanIso B S hS f).hom.app P := by
  have haux : (smallEtaleComparisonRestriction B S hS Y).map
        ((smallEtaleComparisonRestriction B S hS Y).asEquivalence.inverse.map ψ ≫
          (smallEtaleComparisonRestriction B S hS Y).asEquivalence.unitIso.inv.app
            ((spacesDirectImage B S hS f).obj
              ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj P))) =
      (smallEtaleComparisonRestriction B S hS Y).asEquivalence.counitIso.hom.app Q ≫ ψ :=
    (CategoryTheory.Functor.map_comp _ _ _).trans
      ((congrArg (fun m ↦ (smallEtaleComparisonRestriction B S hS Y).map
          ((smallEtaleComparisonRestriction B S hS Y).asEquivalence.inverse.map ψ) ≫ m)
        (restriction_map_unitIso_inv B S hS Y _)).trans
        ((smallEtaleComparisonRestriction B S hS Y).asEquivalence.counitIso.hom.naturality ψ))
  have e2 := congrArg
    (fun m ↦ ((smallEtaleComparisonRestriction B S hS Y).map
          ((smallEtaleComparisonRanIso B S hS Y).inv.app Q) ≫ m) ≫
        (smallEtaleComparisonRestriction B S hS Y).map
          ((spacesDirectImage B S hS f).map
            ((smallEtaleComparisonRanIso B S hS X).hom.app P)))
    haux
  exact e2.trans (congrArg₂ (fun p q ↦ p ≫ q)
    (restriction_map_ranIso_inv_comp_counitIso B S hS Y Q)
    (rfl : ψ ≫ (smallEtaleDirectImageRanIso B S hS f).hom.app P =
      ψ ≫ (smallEtaleDirectImageRanIso B S hS f).hom.app P))

/-- On sections over an étale chart of $Y$, the transported homomorphism is the given one after the
counit of the Kan extension. -/
theorem ranSpacesHom_app_chart (f : X ⟶ Y)
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (Q : Sheaf (SmallEtale.topology B S hS Y.1) (Type u))
    (ψ : Q ⟶ (smallEtaleDirectImage B S hS f).obj P) (V : SmallEtale B S hS Y.1)
    (q : ((smallEtaleComparisonRan B S hS Y).obj Q).obj.obj
      (op ((comparisonFunctor B S hS Y).obj V))) :
    (ranSpacesHom B S hS f P Q ψ).hom.app (op ((comparisonFunctor B S hS Y).obj V)) q =
      (ψ ≫ (smallEtaleDirectImageRanIso B S hS f).hom.app P).hom.app (op V)
        (((comparisonAdjunction B S hS Y).counit.app Q).hom.app (op V) q) :=
  congrArg (fun m ↦ m.hom.app (op V) q) (restriction_map_ranSpacesHom B S hS f P Q ψ)

/-- The restriction to an étale chart over $A$ of the image of a section under the transported
homomorphism is the image of its chart projection under the given homomorphism. -/
theorem ranSpacesHom_app_ranProj (f : X ⟶ Y)
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (Q : Sheaf (SmallEtale.topology B S hS Y.1) (Type u))
    (ψ : Q ⟶ (smallEtaleDirectImage B S hS f).obj P) (A : SpacesEtale B S hS Y)
    (j : StructuredArrow (op A) (comparisonFunctor B S hS Y).op)
    (σ : ((smallEtaleComparisonRan B S hS Y).obj Q).obj.obj (op A)) :
    ((spacesDirectImage B S hS f).obj
          ((smallEtaleComparisonRan B S hS X).obj P)).obj.map j.hom
        ((ranSpacesHom B S hS f P Q ψ).hom.app (op A) σ) =
      (ψ ≫ (smallEtaleDirectImageRanIso B S hS f).hom.app P).hom.app (op j.right.unop)
        ((ranProj B S hS Y A j).app Q σ) := by
  rw [← NatTrans.naturality_apply (ranSpacesHom B S hS f P Q ψ).hom j.hom σ]
  exact ranSpacesHom_app_chart B S hS f P Q ψ j.right.unop
    (((smallEtaleComparisonRan B S hS Y).obj Q).obj.map j.hom σ)

/-- The homomorphism $Q → f_*P$ of an $f$-map, followed by the comparison with the Kan extension
form of the direct image, is `AlgebraicGeometry.Space.fmapRan`. -/
theorem fmapDirectImageEquiv_comp_ranIso (f : X ⟶ Y)
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (Q : Sheaf (SmallEtale.topology B S hS Y.1) (Type u))
    (η : FMap B S hS X.1 Y.1 f.hom P.obj Q.obj) :
    fmapDirectImageEquiv B S hS f P Q η ≫
        (smallEtaleDirectImageRanIso B S hS f).hom.app P =
      fmapRan B S hS f P Q η := by
  change (fmapRan B S hS f P Q η ≫
    (smallEtaleDirectImageRanIso B S hS f).inv.app P) ≫ _ = _
  rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

/-! ### The composite homomorphism into the direct image -/

/-- The homomorphism from $R$ to the direct image of $P$ along $f ≫ g$ given by a $g$-map from $R$
to $Q$ and an $f$-map from $Q$ to $P$, in terms of right Kan extensions. -/
noncomputable def fmapRanComp (f : X ⟶ Y) (g : Y ⟶ Z)
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (Q : Sheaf (SmallEtale.topology B S hS Y.1) (Type u))
    (R : Sheaf (SmallEtale.topology B S hS Z.1) (Type u))
    (ξ : FMap B S hS Y.1 Z.1 g.hom Q.obj R.obj)
    (η : FMap B S hS X.1 Y.1 f.hom P.obj Q.obj) :
    R ⟶ (smallEtaleDirectImageRan B S hS (f ≫ g)).obj P :=
  fmapRan B S hS g Q R ξ ≫
    (smallEtaleComparisonRestriction B S hS Z).map
      ((spacesDirectImage B S hS g).map
          (ranSpacesHom B S hS f P Q (fmapDirectImageEquiv B S hS f P Q η)) ≫
        (spacesBaseChangePushforwardCompTypeU B S hS f g).hom.app
          ((smallEtaleComparisonRan B S hS X).obj P))

/-- The composite of a $g$-map and an $f$-map: the $(f ≫ g)$-map that corresponds, under
`AlgebraicGeometry.Space.fmapDirectImageEquiv`, to the composite $R → g_*Q → g_*f_*P → (f ≫ g)_*P$,
where the last arrow is the comparison of the direct image of a composite with the composite of the
direct images. -/
noncomputable def FMap.comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (Q : Sheaf (SmallEtale.topology B S hS Y.1) (Type u))
    (R : Sheaf (SmallEtale.topology B S hS Z.1) (Type u))
    (ξ : FMap B S hS Y.1 Z.1 g.hom Q.obj R.obj)
    (η : FMap B S hS X.1 Y.1 f.hom P.obj Q.obj) :
    FMap B S hS X.1 Z.1 (f ≫ g).hom P.obj R.obj :=
  (fmapDirectImageEquiv B S hS (f ≫ g) P R).symm
    (fmapDirectImageEquiv B S hS g Q R ξ ≫
      (smallEtaleDirectImage B S hS g).map (fmapDirectImageEquiv B S hS f P Q η) ≫
      (smallToposMorphismTypeUComp B S hS f g).hom.app P)

/-! ### The iterated-limit identification -/

/-- In the right Kan extension, the restrictions along the two directions of
`AlgebraicGeometry.Space.spacesBaseChangeComp` are inverse to each other. -/
theorem ranMap_spacesBaseChange_comp_cancel (f : X ⟶ Y) (g : Y ⟶ Z)
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) (W : SmallEtale B S hS Z.1)
    (τ : ((comparisonFunctor B S hS X).op.ran.obj P.obj).obj
      (op ((spacesBaseChange B S hS f).functor.obj (chartBaseChange B S hS g W)))) :
    ((comparisonFunctor B S hS X).op.ran.obj P.obj).map
        ((spacesBaseChangeComp B S hS f g).hom.app
          ((comparisonFunctor B S hS Z).obj W)).op
        (((comparisonFunctor B S hS X).op.ran.obj P.obj).map
          ((spacesBaseChangeComp B S hS f g).inv.app
            ((comparisonFunctor B S hS Z).obj W)).op τ) = τ := by
  rw [← Functor.map_comp_apply, ← op_comp, Iso.hom_inv_id_app, op_id,
    CategoryTheory.Functor.map_id]
  rfl

/-- Restriction along `AlgebraicGeometry.Space.chartBaseChangeComp` after the comparison of base
changes is restriction along the base change of the chart morphism of $Y$. -/
theorem ranMap_chartBaseChangeComp (f : X ⟶ Y) (g : Y ⟶ Z)
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) (W : SmallEtale B S hS Z.1)
    (j : StructuredArrow (op (chartBaseChange B S hS g W)) (comparisonFunctor B S hS Y).op)
    (τ : ((comparisonFunctor B S hS X).op.ran.obj P.obj).obj
      (op ((spacesBaseChange B S hS f).functor.obj (chartBaseChange B S hS g W)))) :
    ((comparisonFunctor B S hS X).op.ran.obj P.obj).map
        (chartBaseChangeComp B S hS f g W j).op
        (((comparisonFunctor B S hS X).op.ran.obj P.obj).map
          ((spacesBaseChangeComp B S hS f g).inv.app
            ((comparisonFunctor B S hS Z).obj W)).op τ) =
      ((comparisonFunctor B S hS X).op.ran.obj P.obj).map
        ((spacesBaseChange B S hS f).functor.map j.hom.unop).op τ := by
  rw [chartBaseChangeComp, op_comp, Functor.map_comp_apply, ranMap_spacesBaseChange_comp_cancel]

/-- The projection to a chart of $X$ over $X ×_Z W$ that comes from a chart of $Y$ over $Y ×_Z W$ is
the iterated projection. -/
theorem ranProj_spacesBaseChange_comp_inv (f : X ⟶ Y) (g : Y ⟶ Z)
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) (W : SmallEtale B S hS Z.1)
    (j : StructuredArrow (op (chartBaseChange B S hS g W)) (comparisonFunctor B S hS Y).op)
    (k : StructuredArrow (op (chartBaseChange B S hS f j.right.unop))
      (comparisonFunctor B S hS X).op)
    (τ : ((comparisonFunctor B S hS X).op.ran.obj P.obj).obj
      (op ((spacesBaseChange B S hS f).functor.obj (chartBaseChange B S hS g W)))) :
    (ranProj B S hS X (chartBaseChange B S hS (f ≫ g) W)
          (StructuredArrow.mk ((chartBaseChangeComp B S hS f g W j).op ≫ k.hom))).app P
        (((comparisonFunctor B S hS X).op.ran.obj P.obj).map
          ((spacesBaseChangeComp B S hS f g).inv.app
            ((comparisonFunctor B S hS Z).obj W)).op τ) =
      (ranProj B S hS X (chartBaseChange B S hS f j.right.unop) k).app P
        (((comparisonFunctor B S hS X).op.ran.obj P.obj).map
          ((spacesBaseChange B S hS f).functor.map j.hom.unop).op τ) := by
  rw [← ranProj_map B S hS X (chartBaseChangeComp B S hS f g W j) P k,
    ranMap_chartBaseChangeComp]

/-- The projection of the transported homomorphism, after the comparison of base changes, to a chart
of $X$ over $X ×_Z W$ that comes from a chart `j` of $Y$ over $Y ×_Z W$ is the given homomorphism
applied to the projection to `j`. -/
theorem ranProj_ranSpacesHom_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (Q : Sheaf (SmallEtale.topology B S hS Y.1) (Type u))
    (ψ : Q ⟶ (smallEtaleDirectImage B S hS f).obj P) (W : SmallEtale B S hS Z.1)
    (j : StructuredArrow (op (chartBaseChange B S hS g W)) (comparisonFunctor B S hS Y).op)
    (k : StructuredArrow (op (chartBaseChange B S hS f j.right.unop))
      (comparisonFunctor B S hS X).op)
    (σ : ((smallEtaleComparisonRan B S hS Y).obj Q).obj.obj
      (op (chartBaseChange B S hS g W))) :
    (ranProj B S hS X (chartBaseChange B S hS (f ≫ g) W)
          (StructuredArrow.mk ((chartBaseChangeComp B S hS f g W j).op ≫ k.hom))).app P
        (((comparisonFunctor B S hS X).op.ran.obj P.obj).map
          ((spacesBaseChangeComp B S hS f g).inv.app
            ((comparisonFunctor B S hS Z).obj W)).op
          ((ranSpacesHom B S hS f P Q ψ).hom.app
            (op (chartBaseChange B S hS g W)) σ)) =
      (ranProj B S hS X (chartBaseChange B S hS f j.right.unop) k).app P
        ((ψ ≫ (smallEtaleDirectImageRanIso B S hS f).hom.app P).hom.app (op j.right.unop)
          ((ranProj B S hS Y (chartBaseChange B S hS g W) j).app Q σ)) := by
  rw [ranProj_spacesBaseChange_comp_inv B S hS f g P W j k
      ((ranSpacesHom B S hS f P Q ψ).hom.app (op (chartBaseChange B S hS g W)) σ),
    ← ranSpacesHom_app_ranProj B S hS f P Q ψ (chartBaseChange B S hS g W) j σ]
  rfl

/-- The projection of the section `fmapRanApp` of an $f$-map to a chart is the component of the
$f$-map at the chart diagram of that chart. -/
private theorem ranProj_fmapRanApp (f : X ⟶ Y)
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (Q : Sheaf (SmallEtale.topology B S hS Y.1) (Type u))
    (ξ : FMap B S hS X.1 Y.1 f.hom P.obj Q.obj) (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op)
    (s : Q.obj.obj (op V)) :
    (ranProj B S hS X (chartBaseChange B S hS f V) j).app P (fmapRanApp B S hS f P Q ξ V s) =
      ξ.app (chartDiagramOfIndex B S hS f V j) s :=
  (ranProj_app_apply B S hS X (chartBaseChange B S hS f V) P j _).trans
    (fmapRanApp_π B S hS f P Q ξ V j s)

/-- The projection of `AlgebraicGeometry.Space.fmapRanComp` to a chart of $X$ that comes from a
chart `j` of $Y$ is the component of the $f$-map applied to the component of the $g$-map at `j`. -/
theorem ranProj_fmapRanComp (f : X ⟶ Y) (g : Y ⟶ Z)
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (Q : Sheaf (SmallEtale.topology B S hS Y.1) (Type u))
    (R : Sheaf (SmallEtale.topology B S hS Z.1) (Type u))
    (ξ : FMap B S hS Y.1 Z.1 g.hom Q.obj R.obj)
    (η : FMap B S hS X.1 Y.1 f.hom P.obj Q.obj) (W : SmallEtale B S hS Z.1)
    (j : StructuredArrow (op (chartBaseChange B S hS g W)) (comparisonFunctor B S hS Y).op)
    (k : StructuredArrow (op (chartBaseChange B S hS f j.right.unop))
      (comparisonFunctor B S hS X).op)
    (s : R.obj.obj (op W)) :
    (ranProj B S hS X (chartBaseChange B S hS (f ≫ g) W)
          (StructuredArrow.mk ((chartBaseChangeComp B S hS f g W j).op ≫ k.hom))).app P
        ((fmapRanComp B S hS f g P Q R ξ η).hom.app (op W) s) =
      η.app (chartDiagramOfIndex B S hS f j.right.unop k)
        (ξ.app (chartDiagramOfIndex B S hS g W j) s) := by
  refine (ranProj_ranSpacesHom_comp B S hS f g P Q (fmapDirectImageEquiv B S hS f P Q η) W j k
    (fmapRanApp B S hS g Q R ξ W s)).trans ?_
  rw [fmapDirectImageEquiv_comp_ranIso, ranProj_fmapRanApp B S hS g Q R ξ W j s]
  exact ranProj_fmapRanApp B S hS f P Q η j.right.unop k _

/-! ### The composite and the bijection with homomorphisms into the direct image -/

/-- The homomorphism $g_*Q → g_*f_*P → (f ≫ g)_*P$, in terms of right Kan extensions. -/
theorem ranSpacesHom_comp_formula (f : X ⟶ Y) (g : Y ⟶ Z)
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (Q : Sheaf (SmallEtale.topology B S hS Y.1) (Type u))
    (ψ : Q ⟶ (smallEtaleDirectImage B S hS f).obj P) :
    (smallEtaleDirectImageRanIso B S hS g).inv.app Q ≫
        (smallEtaleDirectImage B S hS g).map ψ ≫
        (smallToposMorphismTypeUComp B S hS f g).hom.app P ≫
        (smallEtaleDirectImageRanIso B S hS (f ≫ g)).hom.app P =
      (smallEtaleComparisonRestriction B S hS Z).map
        ((spacesDirectImage B S hS g).map (ranSpacesHom B S hS f P Q ψ) ≫
          (spacesBaseChangePushforwardCompTypeU B S hS f g).hom.app
            ((smallEtaleComparisonRan B S hS X).obj P)) :=
  congrArg (fun m ↦ (smallEtaleComparisonRestriction B S hS Z).map
      ((spacesDirectImage B S hS g).map
          ((smallEtaleComparisonRanIso B S hS Y).inv.app Q) ≫
        (spacesDirectImage B S hS g).map
          ((smallEtaleComparisonRestriction B S hS Y).asEquivalence.inverse.map ψ) ≫
        (spacesDirectImage B S hS g).map
          ((smallEtaleComparisonRestriction B S hS Y).asEquivalence.unitIso.inv.app
            ((spacesDirectImage B S hS f).obj
              ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj P))) ≫ m))
    ((spacesBaseChangePushforwardCompTypeU B S hS f g).hom.naturality
      ((smallEtaleComparisonRanIso B S hS X).hom.app P)).symm

/-- The homomorphism of the composite of a $g$-map and an $f$-map is the composite $R → g_*Q →
g_*f_*P → (f ≫ g)_*P$ of their homomorphisms and the comparison of direct images. -/
theorem fmapDirectImageEquiv_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (Q : Sheaf (SmallEtale.topology B S hS Y.1) (Type u))
    (R : Sheaf (SmallEtale.topology B S hS Z.1) (Type u))
    (ξ : FMap B S hS Y.1 Z.1 g.hom Q.obj R.obj)
    (η : FMap B S hS X.1 Y.1 f.hom P.obj Q.obj) :
    fmapDirectImageEquiv B S hS (f ≫ g) P R (FMap.comp B S hS f g P Q R ξ η) =
      fmapDirectImageEquiv B S hS g Q R ξ ≫
        (smallEtaleDirectImage B S hS g).map (fmapDirectImageEquiv B S hS f P Q η) ≫
        (smallToposMorphismTypeUComp B S hS f g).hom.app P :=
  (fmapDirectImageEquiv B S hS (f ≫ g) P R).apply_symm_apply _

/-- In terms of right Kan extensions, the homomorphism of the composite is
`AlgebraicGeometry.Space.fmapRanComp`. -/
theorem fmapRan_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (Q : Sheaf (SmallEtale.topology B S hS Y.1) (Type u))
    (R : Sheaf (SmallEtale.topology B S hS Z.1) (Type u))
    (ξ : FMap B S hS Y.1 Z.1 g.hom Q.obj R.obj)
    (η : FMap B S hS X.1 Y.1 f.hom P.obj Q.obj) :
    fmapRan B S hS (f ≫ g) P R (FMap.comp B S hS f g P Q R ξ η) =
      fmapRanComp B S hS f g P Q R ξ η := by
  refine Eq.trans (fmapDirectImageEquiv_comp_ranIso B S hS (f ≫ g) P R
    (FMap.comp B S hS f g P Q R ξ η)).symm ?_
  refine Eq.trans (congrArg
    (fun m ↦ m ≫ (smallEtaleDirectImageRanIso B S hS (f ≫ g)).hom.app P)
    (fmapDirectImageEquiv_comp B S hS f g P Q R ξ η)) ?_
  exact congrArg (fun m ↦ fmapRan B S hS g Q R ξ ≫ m)
    (ranSpacesHom_comp_formula B S hS f g P Q (fmapDirectImageEquiv B S hS f P Q η))

/-- The composite is the $(f ≫ g)$-map of `AlgebraicGeometry.Space.fmapRanComp`. -/
theorem FMap.comp_eq_ranFmap (f : X ⟶ Y) (g : Y ⟶ Z)
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (Q : Sheaf (SmallEtale.topology B S hS Y.1) (Type u))
    (R : Sheaf (SmallEtale.topology B S hS Z.1) (Type u))
    (ξ : FMap B S hS Y.1 Z.1 g.hom Q.obj R.obj)
    (η : FMap B S hS X.1 Y.1 f.hom P.obj Q.obj) :
    FMap.comp B S hS f g P Q R ξ η =
      ranFmap B S hS (f ≫ g) P R (fmapRanComp B S hS f g P Q R ξ η) :=
  (fmapRanEquiv B S hS (f ≫ g) P R).injective
    ((fmapRan_comp B S hS f g P Q R ξ η).trans
      ((fmapRanEquiv B S hS (f ≫ g) P R).apply_symm_apply
        (fmapRanComp B S hS f g P Q R ξ η)).symm)

/-- The composite is the only $(f ≫ g)$-map whose homomorphism is the composite of the two
homomorphisms and the comparison $g_*f_*P → (f ≫ g)_*P$. -/
theorem FMap.comp_unique (f : X ⟶ Y) (g : Y ⟶ Z)
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (Q : Sheaf (SmallEtale.topology B S hS Y.1) (Type u))
    (R : Sheaf (SmallEtale.topology B S hS Z.1) (Type u))
    (ξ : FMap B S hS Y.1 Z.1 g.hom Q.obj R.obj)
    (η : FMap B S hS X.1 Y.1 f.hom P.obj Q.obj)
    (θ : FMap B S hS X.1 Z.1 (f ≫ g).hom P.obj R.obj)
    (h : fmapDirectImageEquiv B S hS (f ≫ g) P R θ =
      fmapDirectImageEquiv B S hS g Q R ξ ≫
        (smallEtaleDirectImage B S hS g).map (fmapDirectImageEquiv B S hS f P Q η) ≫
        (smallToposMorphismTypeUComp B S hS f g).hom.app P) :
    θ = FMap.comp B S hS f g P Q R ξ η :=
  (fmapDirectImageEquiv B S hS (f ≫ g) P R).injective
    (h.trans (fmapDirectImageEquiv_comp B S hS f g P Q R ξ η).symm)

/-! ### The chart formula -/

section Factor

variable (f : X ⟶ Y) (g : Y ⟶ Z)
    {U : SmallEtale B S hS X.1} {V : SmallEtale B S hS Y.1} {W : SmallEtale B S hS Z.1}
    (a : (SmallEtale.toOver B S hS X.1).obj U ⟶ (SmallEtale.toOver B S hS Y.1).obj V)
    (b : (SmallEtale.toOver B S hS Y.1).obj V ⟶ (SmallEtale.toOver B S hS Z.1).obj W)
    (ha : U.1.hom ≫ f.hom = yoneda.map a ≫ V.1.hom)
    (hb : V.1.hom ≫ g.hom = yoneda.map b ≫ W.1.hom)

/-- The chart diagram over $f ≫ g$ made of a chart diagram over $f$ and one over $g$ with the same
middle chart, both given by their charts and vertical morphisms. -/
def ChartDiagram.comp : ChartDiagram B S hS X.1 Z.1 (f ≫ g).hom where
  U := U
  V := W
  g := a ≫ b
  comm := by
    change U.1.hom ≫ f.hom ≫ g.hom = _
    rw [← Category.assoc, ha, Category.assoc, hb, CategoryTheory.Functor.map_comp,
      Category.assoc]

/-- The morphism from a chart to the base change along $f ≫ g$ given by a composite of chart
diagrams is the composite of the morphisms given by the two diagrams. -/
theorem chartLift_chartDiagram_comp :
    chartLift B S hS (f ≫ g) (ChartDiagram.comp B S hS f g a b ha hb) =
      chartLift B S hS f ⟨U, V, a, ha⟩ ≫
        chartBaseChangeComp B S hS f g W
          (indexOfChartDiagram B S hS g ⟨V, W, b, hb⟩) := by
  refine (chartLift_unique B S hS (f ≫ g) (ChartDiagram.comp B S hS f g a b ha hb) _ ?_).symm
  have hproj := spacesBaseChange_comp_projection B S hS f g ((comparisonFunctor B S hS Z).obj W)
  have hnat := (spacesBaseChange B S hS f).projection.naturality
    (chartLift B S hS g (⟨V, W, b, hb⟩ : ChartDiagram B S hS Y.1 Z.1 g.hom))
  have h1 := chartLift_projection B S hS f (⟨U, V, a, ha⟩ : ChartDiagram B S hS X.1 Y.1 f.hom)
  have h2 := chartLift_projection B S hS g (⟨V, W, b, hb⟩ : ChartDiagram B S hS Y.1 Z.1 g.hom)
  have key := (congrArg (fun m ↦ (SpacesEtale.toSpaces B S hS X).map
        (chartLift B S hS f (⟨U, V, a, ha⟩ : ChartDiagram B S hS X.1 Y.1 f.hom)) ≫
      (SpacesEtale.toSpaces B S hS X).map ((spacesBaseChange B S hS f).functor.map
        (chartLift B S hS g (⟨V, W, b, hb⟩ : ChartDiagram B S hS Y.1 Z.1 g.hom))) ≫ m)
      hproj).trans
    (congrArg (fun m ↦ (SpacesEtale.toSpaces B S hS X).map
        (chartLift B S hS f (⟨U, V, a, ha⟩ : ChartDiagram B S hS X.1 Y.1 f.hom)) ≫ m ≫
      (spacesBaseChange B S hS g).projection.app ((comparisonFunctor B S hS Z).obj W)) hnat)
  have key2 := congrArg₂ (fun p q ↦ p ≫ q) h1 h2
  have key3 : (SpacesEtale.toSpaces B S hS X).map
        (chartLift B S hS f (⟨U, V, a, ha⟩ : ChartDiagram B S hS X.1 Y.1 f.hom) ≫
          chartBaseChangeComp B S hS f g W
            (indexOfChartDiagram B S hS g ⟨V, W, b, hb⟩)) ≫
      (spacesBaseChange B S hS (f ≫ g)).projection.app
        ((comparisonFunctor B S hS Z).obj W) =
      chartDiagramSpaceMap B S hS f ⟨U, V, a, ha⟩ ≫
        chartDiagramSpaceMap B S hS g ⟨V, W, b, hb⟩ := key.trans key2
  exact (congrArg (fun q ↦ q.hom) key3).trans (yoneda.map_comp a b).symm

/-- The index of the limit given by a composite of chart diagrams is the composite of the two
indices. -/
theorem indexOfChartDiagram_chartDiagram_comp :
    indexOfChartDiagram B S hS (f ≫ g) (ChartDiagram.comp B S hS f g a b ha hb) =
      StructuredArrow.mk ((chartBaseChangeComp B S hS f g W
            (indexOfChartDiagram B S hS g ⟨V, W, b, hb⟩)).op ≫
          (indexOfChartDiagram B S hS f ⟨U, V, a, ha⟩).hom) :=
  congrArg StructuredArrow.mk
    ((congrArg Quiver.Hom.op (chartLift_chartDiagram_comp B S hS f g a b ha hb)).trans
      op_comp)

/-- On a composite of a chart diagram over $f$ and one over $g$, the composite of a $g$-map and an
$f$-map is the composite of their components. -/
theorem FMap.comp_app
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (Q : Sheaf (SmallEtale.topology B S hS Y.1) (Type u))
    (R : Sheaf (SmallEtale.topology B S hS Z.1) (Type u))
    (ξ : FMap B S hS Y.1 Z.1 g.hom Q.obj R.obj)
    (η : FMap B S hS X.1 Y.1 f.hom P.obj Q.obj) (s : R.obj.obj (op W)) :
    (FMap.comp B S hS f g P Q R ξ η).app (ChartDiagram.comp B S hS f g a b ha hb) s =
      η.app ⟨U, V, a, ha⟩ (ξ.app ⟨V, W, b, hb⟩ s) := by
  rw [FMap.comp_eq_ranFmap B S hS f g P Q R ξ η]
  refine Eq.trans (eq_of_heq (ranChartCone_π_congr B S hS X P.obj
    (chartBaseChange B S hS (f ≫ g) W)
    (indexOfChartDiagram_chartDiagram_comp B S hS f g a b ha hb)
    ((fmapRanComp B S hS f g P Q R ξ η).hom.app (op W) s))) ?_
  refine Eq.trans (ranProj_app_apply B S hS X (chartBaseChange B S hS (f ≫ g) W) P
    (StructuredArrow.mk ((chartBaseChangeComp B S hS f g W
        (indexOfChartDiagram B S hS g ⟨V, W, b, hb⟩)).op ≫
      (indexOfChartDiagram B S hS f ⟨U, V, a, ha⟩).hom))
    ((fmapRanComp B S hS f g P Q R ξ η).hom.app (op W) s)).symm ?_
  refine Eq.trans (ranProj_fmapRanComp B S hS f g P Q R ξ η W
    (indexOfChartDiagram B S hS g ⟨V, W, b, hb⟩)
    (indexOfChartDiagram B S hS f ⟨U, V, a, ha⟩) s) ?_
  exact eq_of_heq (FMap.app_heq B S hS η
    (chartDiagramOfIndex_indexOfChartDiagram B S hS f ⟨U, V, a, ha⟩)
    (FMap.app_heq B S hS ξ
      (chartDiagramOfIndex_indexOfChartDiagram B S hS g ⟨V, W, b, hb⟩) HEq.rfl))

end Factor

end AlgebraicGeometry.Space

end
