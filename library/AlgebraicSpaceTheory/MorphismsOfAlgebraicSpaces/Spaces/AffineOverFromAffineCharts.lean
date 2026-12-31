/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineOverFromAffineCharts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, statements and docstrings
revised.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineEtaleDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineFlatChartDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.AffineHomEtaleDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# Affineness on affine étale charts

## Main results

* `AlgebraicGeometry.Space.isAffineHom_of_affineChart`: a morphism is affine if its base change
  along every affine étale chart of the target is an affine scheme.

## References

* [Stacks Project, Tag 03WG](https://stacks.math.columbia.edu/tag/03WG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A morphism of algebraic spaces is affine if its base change along every affine étale chart of
the target is represented by an affine scheme. -/
theorem isAffineHom_of_affineChart {X : AlgebraicSpaces B S hS}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hFalg : IsAlgebraicSpace B S hS F) (π : F ⟶ X.1)
    (h : ∀ V : SmallEtale B S hS X.1, IsAffineChart B S hS X.1 V →
      ∃ (W : BigAffineFppf B S hS) (p : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj W) ⟶ F)
        (q : (BigAffineFppf.inclusion B S hS).obj W ⟶ V.obj.left),
        IsPullback p (yoneda.map q) π V.obj.hom) :
    IsAffineHom B S hS π := by
  refine ((isAffineHom_tfae_of_isAlgebraicSpace B S hS π hFalg X.2).out 2 3).2 ?_
  intro V g hg
  let V' : SmallEtale B S hS X.1 :=
    ⟨CostructuredArrow.mk g, (isEtale_iff_presheaf_of_yoneda B S hS g).1 hg⟩
  have hV' : IsAffineChart B S hS X.1 V' := V.property
  obtain ⟨W, p, q, hpb⟩ := h V' hV'
  exact ⟨W, p, q, hpb⟩

end AlgebraicGeometry.Space

end
