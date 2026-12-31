/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SectionsWithSupportEtaleLocalHigher.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SectionsWithSupportEtaleLocal

/-!
# Étale charts and the inverse image along an étale morphism

Let `f : X ⟶ Y` be an étale morphism of algebraic spaces.

## Main results

* `AlgebraicGeometry.Space.isEtaleChart_of_comp_etale`: a chart of `X` whose composite with `f` is
  an étale chart of `Y` is an étale chart of `X`.
* `AlgebraicGeometry.Space.abelianEtaleRestriction_additive`: the inverse image of abelian sheaves
  along `f` is additive.

## References

* [Stacks Project, Tag 03FV](https://stacks.math.columbia.edu/tag/03FV)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- Let `f : X ⟶ Y` be étale. A chart of `X` whose composite with `f` is an étale chart of `Y` is an
étale chart of `X`. -/
theorem isEtaleChart_of_comp_etale (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    {L : BigFppfOver B S hS} (ψ : yoneda.obj L ⟶ X.1)
    (h : IsEtaleChart B S hS Y.1 (CostructuredArrow.mk (ψ ≫ f.hom))) :
    IsEtaleChart B S hS X.1 (CostructuredArrow.mk ψ) := by
  have hcomp : IsEtale B S hS (ψ ≫ f.hom) :=
    (isEtale_iff_presheaf_of_yoneda B S hS (ψ ≫ f.hom)).2 h
  exact (isEtale_iff_presheaf_of_yoneda B S hS ψ).1
    (isEtale_of_isEtale_over B S hS (isAlgebraicSpace_yoneda B S hS L) X.2 Y.2
      ψ (ψ ≫ f.hom) f.hom hcomp hf rfl)

/-! ### Additivity -/

/-- The inverse image of abelian sheaves along an étale morphism of algebraic spaces is additive. -/
instance abelianEtaleRestriction_additive (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) :
    (abelianEtaleRestriction.{u + 1} B S hS f hf).Additive where
  map_add := by
    refine Sheaf.hom_ext ?_
    ext U x
    rfl

end AlgebraicGeometry.Space

end
