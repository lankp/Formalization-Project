/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleBaseChangeComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChange
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# Base change of étale charts along a composite

For representable morphisms $g \colon X \to Y$ and $h \colon Y \to Z$ of algebraic spaces and an
étale chart $W$ of $Z$, the étale charts $X \times_Y (Y \times_Z W)$ and $X \times_Z W$ are
isomorphic.

## Main definitions

* `AlgebraicGeometry.Space.smallBaseChangeComp`: this isomorphism, natural in $W$.

## References

* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The isomorphism $X \times_Y (Y \times_Z W) \cong X \times_Z W$ of étale charts of $X$, natural
in the étale chart $W$ of $Z$. -/
noncomputable def smallBaseChangeComp {X Y Z : AlgebraicSpaces B S hS} (g : X ⟶ Y) (h : Y ⟶ Z)
    (hg : yoneda.relativelyRepresentable g.hom)
    (hh : yoneda.relativelyRepresentable h.hom)
    (hgh : yoneda.relativelyRepresentable (g ≫ h).hom) :
    smallBaseChange B S hS h hh ⋙ smallBaseChange B S hS g hg ≅
      smallBaseChange B S hS (g ≫ h) hgh :=
  letI := comparisonFunctor_full B S hS X
  letI := comparisonFunctor_faithful B S hS X
  Functor.fullyFaithfulCancelRight (comparisonFunctor B S hS X)
    (Functor.isoWhiskerLeft (smallBaseChange B S hS h hh)
        (smallBaseChangeComparison B S hS g hg) ≪≫
      Functor.isoWhiskerRight (smallBaseChangeComparison B S hS h hh)
        (spacesBaseChange B S hS g).functor ≪≫
      Functor.isoWhiskerLeft (comparisonFunctor B S hS Z)
        (spacesBaseChangeComp B S hS g h) ≪≫
      (smallBaseChangeComparison B S hS (g ≫ h) hgh).symm)

/-- The isomorphism `smallBaseChangeComp` corresponds to the one of the spaces-étale sites under the
comparison of the two base changes. -/
theorem smallBaseChangeComp_comparison {X Y Z : AlgebraicSpaces B S hS} (g : X ⟶ Y) (h : Y ⟶ Z)
    (hg : yoneda.relativelyRepresentable g.hom)
    (hh : yoneda.relativelyRepresentable h.hom)
    (hgh : yoneda.relativelyRepresentable (g ≫ h).hom) (W : SmallEtale B S hS Z.1) :
    (comparisonFunctor B S hS X).map
          ((smallBaseChangeComp B S hS g h hg hh hgh).hom.app W) ≫
        (smallBaseChangeComparisonIso B S hS (g ≫ h) hgh W).hom =
      (smallBaseChangeComparisonIso B S hS g hg
            ((smallBaseChange B S hS h hh).obj W)).hom ≫
        (spacesBaseChange B S hS g).functor.map
            ((smallBaseChangeComparisonIso B S hS h hh W).hom) ≫
          (spacesBaseChangeComp B S hS g h).hom.app
            ((comparisonFunctor B S hS Z).obj W) := by
  let := comparisonFunctor_full B S hS X
  let := comparisonFunctor_faithful B S hS X
  rw [smallBaseChangeComp, Functor.fullyFaithfulCancelRight]
  simp [smallBaseChangeComparison]

end AlgebraicGeometry.Space
