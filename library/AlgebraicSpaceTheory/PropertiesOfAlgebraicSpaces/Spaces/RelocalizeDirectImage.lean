/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelocalizeDirectImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RelocalizeSpacesEtaleRan

/-!
# Direct images of sheaves and change of the base scheme

Let $T \to S$ be a morphism of schemes and $f \colon X \to Y$ a morphism of algebraic spaces over
$T$, with $\Lambda f$ the same morphism over $S$. Under the equivalences of the small étale sites,
the direct images of sheaves of sets along $f$ and $\Lambda f$ agree.

## Main definitions

* `AlgebraicGeometry.Space.relocalizeSheafRestriction`: the equivalence of the sheaves on $\Lambda
  X$ and on $X$.
* `AlgebraicGeometry.Space.relocalizeDirectImageRanIso`: the isomorphism of the direct images.

## References

* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) {T S : Scheme.{u}} (hT : B.Contains T) (hS : B.Contains S)
  (g : B.obj hT ⟶ B.obj hS)

/-- The restriction of sheaves of sets along the equivalence from the small étale site of $X$ to
that of $\Lambda X$. -/
abbrev relocalizeSheafRestriction (X : AlgebraicSpaces B T hT) :
    Sheaf (SmallEtale.topology B S hS (relocalizeSpace B hT hS g X).1) (Type u) ⥤
      Sheaf (SmallEtale.topology B T hT X.1) (Type u) :=
  (SmallEtale.relocalize B hT hS g X.1 X.2).functor.sheafPushforwardContinuous (Type u)
    (SmallEtale.topology B T hT X.1) (SmallEtale.topology B S hS _)

variable {X Y : AlgebraicSpaces B T hT} (f : X ⟶ Y)

/-- For an étale chart $V$ of $Y$, $\Lambda X \times_{\Lambda Y} V \cong \Lambda(X \times_Y V)$. -/
def relocalizeChartBaseChangeIso :
    (SmallEtale.relocalize B hT hS g Y.1 Y.2).functor ⋙
        comparisonFunctor B S hS (relocalizeSpace B hT hS g Y) ⋙
          (spacesBaseChange B S hS (relocalizeHom B hT hS g f)).functor ≅
      comparisonFunctor B T hT Y ⋙ (spacesBaseChange B T hT f).functor ⋙
        relocalizeSpacesEtale B hT hS g X :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (relocalizeComparisonIso B hT hS g Y) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (relocalizeSpacesEtaleBaseChangeIso B hT hS g f).symm

/-- The direct images of a sheaf $G$ along $f$ and $\Lambda f$ agree, as presheaves. -/
def relocalizeDirectImageRanPresheafIso
    (G : Sheaf (SmallEtale.topology B S hS (relocalizeSpace B hT hS g X).1) (Type u)) :
    ((smallEtaleDirectImageRan B S hS (relocalizeHom B hT hS g f) ⋙
        relocalizeSheafRestriction B hT hS g Y).obj G).obj ≅
      ((relocalizeSheafRestriction B hT hS g X ⋙ smallEtaleDirectImageRan B T hT f).obj G).obj :=
  Functor.isoWhiskerRight (NatIso.op (relocalizeChartBaseChangeIso B hT hS g f)).symm
      ((comparisonFunctor B S hS (relocalizeSpace B hT hS g X)).op.ran.obj G.obj) ≪≫
    Functor.isoWhiskerLeft
      ((comparisonFunctor B T hT Y).op ⋙ (spacesBaseChange B T hT f).functor.op)
      (relocalizeRanIso B hT hS g X G.obj)

/-- The direct images of sheaves of sets along $f$ and $\Lambda f$ agree, for the direct images
defined by right Kan extension. -/
def relocalizeDirectImageRanIso :
    smallEtaleDirectImageRan B S hS (relocalizeHom B hT hS g f) ⋙
        relocalizeSheafRestriction B hT hS g Y ≅
      relocalizeSheafRestriction B hT hS g X ⋙ smallEtaleDirectImageRan B T hT f :=
  NatIso.ofComponents
    (fun G ↦ (fullyFaithfulSheafToPresheaf _ _).preimageIso
      (relocalizeDirectImageRanPresheafIso B hT hS g f G))
    (fun {G G'} φ ↦ (fullyFaithfulSheafToPresheaf _ _).map_injective (by
      refine NatTrans.ext (funext fun V ↦ ?_)
      have h := NatTrans.congr_app (relocalizeRanIso_hom_naturality B hT hS g X φ.hom)
        (op ((spacesBaseChange B T hT f).functor.obj ((comparisonFunctor B T hT Y).obj V.unop)))
      simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at h
      have key : ((comparisonFunctor B S hS (relocalizeSpace B hT hS g X)).op.ran.map φ.hom).app
            (op ((spacesBaseChange B S hS (relocalizeHom B hT hS g f)).functor.obj
              ((comparisonFunctor B S hS (relocalizeSpace B hT hS g Y)).obj
                ((SmallEtale.relocalize B hT hS g Y.1 Y.2).functor.obj V.unop)))) ≫
          ((comparisonFunctor B S hS (relocalizeSpace B hT hS g X)).op.ran.obj G'.obj).map
            ((NatIso.op (relocalizeChartBaseChangeIso B hT hS g f)).symm.hom.app V) ≫
          (relocalizeRanIso B hT hS g X G'.obj).hom.app
            (op ((spacesBaseChange B T hT f).functor.obj
              ((comparisonFunctor B T hT Y).obj V.unop))) =
        (((comparisonFunctor B S hS (relocalizeSpace B hT hS g X)).op.ran.obj G.obj).map
            ((NatIso.op (relocalizeChartBaseChangeIso B hT hS g f)).symm.hom.app V) ≫
          (relocalizeRanIso B hT hS g X G.obj).hom.app
            (op ((spacesBaseChange B T hT f).functor.obj
              ((comparisonFunctor B T hT Y).obj V.unop)))) ≫
          ((comparisonFunctor B T hT X).op.ran.map (Functor.whiskerLeft
            (SmallEtale.relocalize B hT hS g X.1 X.2).functor.op φ.hom)).app
            (op ((spacesBaseChange B T hT f).functor.obj
              ((comparisonFunctor B T hT Y).obj V.unop))) := by
        rw [← NatTrans.naturality_assoc, Category.assoc]
        exact congrArg (_ ≫ ·) h
      exact key))

end AlgebraicGeometry.Space
