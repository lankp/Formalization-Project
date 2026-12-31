/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelocalizeSpacesEtaleRan.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RelocalizeSpacesEtale

/-!
# Extension to the spaces-étale site and change of the base scheme

Let $T \to S$ be a morphism of schemes and $X$ an algebraic space over $T$. The right Kan extension
of a presheaf from the small étale site of $\Lambda X$ to its spaces-étale site restricts to that
for $X$.

## Main definitions

* `AlgebraicGeometry.Space.relocalizeRanIso`: this isomorphism.

## References

* [Stacks Project, Tag 03G1](https://stacks.math.columbia.edu/tag/03G1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) {T S : Scheme.{u}} (hT : B.Contains T) (hS : B.Contains S)
  (g : B.obj hT ⟶ B.obj hS) (X : AlgebraicSpaces B T hT)

/-- The right Kan extensions from the small étale site of $\Lambda X$ to its spaces-étale site
exist. -/
instance hasPointwiseRightKanExtension_comparisonFunctor_relocalize
    (G : (SmallEtale B S hS ((relocalizeSpace B hT hS g X).1))ᵒᵖ ⥤ Type u) :
    (comparisonFunctor B S hS (relocalizeSpace B hT hS g X)).op.HasPointwiseRightKanExtension G :=
  hasPointwiseRightKanExtension_comparisonFunctor B S hS _ G

/-- The isomorphism `relocalizeComparisonIso` on opposite categories. -/
abbrev relocalizeComparisonOpIso :
    (comparisonFunctor B T hT X).op ⋙ (relocalizeSpacesEtale B hT hS g X).op ≅
      (SmallEtale.relocalize B hT hS g X.1 X.2).functor.op ⋙
        (comparisonFunctor B S hS (relocalizeSpace B hT hS g X)).op :=
  NatIso.op (relocalizeComparisonIso B hT hS g X)

/-- The étale charts of $X$ over $W$ as étale charts of $\Lambda X$ over $\Lambda W$. -/
abbrev relocalizeRanIndex (W : SpacesEtale B T hT X) :
    StructuredArrow (op W) (comparisonFunctor B T hT X).op ⥤
      StructuredArrow (op ((relocalizeSpacesEtale B hT hS g X).obj W))
        (comparisonFunctor B S hS (relocalizeSpace B hT hS g X)).op :=
  StructuredArrow.post (op W) (comparisonFunctor B T hT X).op
      (relocalizeSpacesEtale B hT hS g X).op ⋙
    (StructuredArrow.mapNatIso (relocalizeComparisonOpIso B hT hS g X)).functor ⋙
    StructuredArrow.pre _ (SmallEtale.relocalize B hT hS g X.1 X.2).functor.op
      (comparisonFunctor B S hS (relocalizeSpace B hT hS g X)).op

/-- The étale charts of $X$ over $W$ are the étale charts of $\Lambda X$ over $\Lambda W$. -/
instance isEquivalence_relocalizeRanIndex (W : SpacesEtale B T hT X) :
    (relocalizeRanIndex B hT hS g X W).IsEquivalence := by
  have : (relocalizeSpacesEtale B hT hS g X).op.Full := inferInstance
  have : (relocalizeSpacesEtale B hT hS g X).op.Faithful := inferInstance
  have : (SmallEtale.relocalize B hT hS g X.1 X.2).functor.op.IsEquivalence := inferInstance
  infer_instance

variable (G : (SmallEtale B S hS ((relocalizeSpace B hT hS g X).1))ᵒᵖ ⥤ Type u)

/-- The restriction of the right Kan extension of $G$ to $X$ maps to the restriction of $G$ on étale
charts. -/
def relocalizeRanCounit :
    (comparisonFunctor B T hT X).op ⋙ ((relocalizeSpacesEtale B hT hS g X).op ⋙
        (comparisonFunctor B S hS (relocalizeSpace B hT hS g X)).op.ran.obj G) ⟶
      (SmallEtale.relocalize B hT hS g X.1 X.2).functor.op ⋙ G :=
  (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (relocalizeComparisonOpIso B hT hS g X).hom
      ((comparisonFunctor B S hS (relocalizeSpace B hT hS g X)).op.ran.obj G) ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (SmallEtale.relocalize B hT hS g X.1 X.2).functor.op
      ((comparisonFunctor B S hS (relocalizeSpace B hT hS g X)).op.ranCounit.app G)

/-- The restriction to $X$ of the right Kan extension of $G$ is a pointwise right Kan extension of
the restriction of $G$. -/
def relocalizeRanIsPointwiseRightKanExtension :
    (Functor.RightExtension.mk _
      (relocalizeRanCounit B hT hS g X G)).IsPointwiseRightKanExtension :=
  fun W ↦ IsLimit.ofIsoLimit
    ((ranChartIsLimit B S hS (relocalizeSpace B hT hS g X) G
      ((relocalizeSpacesEtale B hT hS g X).obj W.unop)).whiskerEquivalence
        (relocalizeRanIndex B hT hS g X W.unop).asEquivalence)
    (Cone.ext (Iso.refl _) (fun j ↦ by
      dsimp [relocalizeRanCounit]
      simp only [Category.id_comp, Functor.map_comp, Category.assoc]))

/-- The restriction to $X$ of the right Kan extension of $G$ is the right Kan extension of the
restriction of $G$. -/
def relocalizeRanIso :
    (relocalizeSpacesEtale B hT hS g X).op ⋙
        (comparisonFunctor B S hS (relocalizeSpace B hT hS g X)).op.ran.obj G ≅
      (comparisonFunctor B T hT X).op.ran.obj
        ((SmallEtale.relocalize B hT hS g X.1 X.2).functor.op ⋙ G) :=
  have : ((relocalizeSpacesEtale B hT hS g X).op ⋙
      (comparisonFunctor B S hS (relocalizeSpace B hT hS g X)).op.ran.obj G).IsRightKanExtension
        (relocalizeRanCounit B hT hS g X G) :=
    (relocalizeRanIsPointwiseRightKanExtension B hT hS g X G).isRightKanExtension
  Functor.rightKanExtensionUnique _ (relocalizeRanCounit B hT hS g X G) _
    ((comparisonFunctor B T hT X).op.ranCounit.app _)

/-- The isomorphism `relocalizeRanIso` commutes with the maps to the restriction of $G$. -/
theorem relocalizeRanIso_hom_fac :
    Functor.whiskerLeft (comparisonFunctor B T hT X).op (relocalizeRanIso B hT hS g X G).hom ≫
        (comparisonFunctor B T hT X).op.ranCounit.app
          ((SmallEtale.relocalize B hT hS g X.1 X.2).functor.op ⋙ G) =
      relocalizeRanCounit B hT hS g X G := by
  have : ((relocalizeSpacesEtale B hT hS g X).op ⋙
      (comparisonFunctor B S hS (relocalizeSpace B hT hS g X)).op.ran.obj G).IsRightKanExtension
        (relocalizeRanCounit B hT hS g X G) :=
    (relocalizeRanIsPointwiseRightKanExtension B hT hS g X G).isRightKanExtension
  simp [relocalizeRanIso]

/-- The isomorphism `relocalizeRanIso` is natural in $G$. -/
theorem relocalizeRanIso_hom_naturality
    {G G' : (SmallEtale B S hS ((relocalizeSpace B hT hS g X).1))ᵒᵖ ⥤ Type u} (φ : G ⟶ G') :
    Functor.whiskerLeft (relocalizeSpacesEtale B hT hS g X).op
        ((comparisonFunctor B S hS (relocalizeSpace B hT hS g X)).op.ran.map φ) ≫
        (relocalizeRanIso B hT hS g X G').hom =
      (relocalizeRanIso B hT hS g X G).hom ≫
        (comparisonFunctor B T hT X).op.ran.map
          (Functor.whiskerLeft (SmallEtale.relocalize B hT hS g X.1 X.2).functor.op φ) := by
  apply Functor.hom_ext_of_isRightKanExtension _
    ((comparisonFunctor B T hT X).op.ranCounit.app
      ((SmallEtale.relocalize B hT hS g X.1 X.2).functor.op ⋙ G'))
  have h₁ := relocalizeRanIso_hom_fac B hT hS g X G
  have h₂ := relocalizeRanIso_hom_fac B hT hS g X G'
  have h₃ := (comparisonFunctor B T hT X).op.ranCounit.naturality
    (Functor.whiskerLeft (SmallEtale.relocalize B hT hS g X.1 X.2).functor.op φ)
  have h₄ := (comparisonFunctor B S hS (relocalizeSpace B hT hS g X)).op.ranCounit.naturality φ
  simp only [Functor.comp_map, Functor.whiskeringLeft_obj_map, Functor.id_map] at h₃ h₄
  rw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp, Category.assoc, Category.assoc, h₂, h₃,
    ← Category.assoc, h₁]
  refine NatTrans.ext (funext fun U ↦ ?_)
  simp only [relocalizeRanCounit, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.assoc, Functor.comp_obj]
  rw [← NatTrans.naturality_assoc]
  exact congrArg (_ ≫ ·) (NatTrans.congr_app h₄ _)

end AlgebraicGeometry.Space
