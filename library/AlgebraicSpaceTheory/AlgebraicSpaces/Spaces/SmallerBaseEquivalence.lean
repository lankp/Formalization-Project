/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallerBaseEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBase
public import AlgebraicSpaceTheory.AlgebraicSpaces.Stacks.PresheafRepresentability

/-!
# Algebraic spaces over a smaller base

Let `g : S ⟶ S'` be a morphism of the site.  The algebraic spaces over `S` are the algebraic
spaces over `S'` with a morphism to `h_S`.

## Main definitions

* `spacesOverSmallerBaseEquivalence`: this equivalence.

## Main results

* `isAlgebraicSpace_viewOver_iff`: a presheaf over `S` is an algebraic space if and only if it is
  one over `S'`.

## References

* [Stacks Project, Tag 04SG](https://stacks.math.columbia.edu/tag/04SG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

variable (B : BigFppfSite.{u}) (S S' : Scheme.{u}) (hS : B.Contains S) (hS' : B.Contains S')
  (g : B.obj hS ⟶ B.obj hS')

/-- If a presheaf over `h_S` is an algebraic space over `S'`, then the corresponding presheaf over
`S` is an algebraic space. -/
theorem isAlgebraicSpace_smallerBasePresheafEquivalence_inverse
    (X : Over (yoneda.obj (Over.mk g) : (BigFppfOver B S' hS')ᵒᵖ ⥤ Type u))
    (hX : IsAlgebraicSpace B S' hS' X.left) :
    IsAlgebraicSpace B S hS
      ((smallerBasePresheafEquivalence B S S' hS hS' g).inverse.obj X) :=
  Space.isAlgebraicSpace_fibreOfSection B S' hS' (Over.mk g) X.hom
    (𝟙 (yoneda.obj (Over.mk g)))
    (isAlgebraicSpace_pullback B S' hS' _ _
      (isAlgebraicSpace_yoneda B S' hS' (Over.mk g)) hX
      (isAlgebraicSpace_yoneda B S' hS' (Over.mk g)))

/-- A presheaf over `S` is an algebraic space if and only if it is one over `S'`. -/
theorem isAlgebraicSpace_viewOver_iff (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :
    IsAlgebraicSpace B S' hS' ((OverShriek.relocalizePresheafFunctor g).obj F) ↔
      IsAlgebraicSpace B S hS F := by
  refine ⟨fun h ↦ ?_, isAlgebraicSpace_viewOver B S S' hS hS' g F⟩
  refine isAlgebraicSpace_of_iso B S hS
    ((smallerBasePresheafEquivalence B S S' hS hS' g).unitIso.app F)
    (isAlgebraicSpace_smallerBasePresheafEquivalence_inverse B S S' hS hS' g _ ?_)
  exact isAlgebraicSpace_of_iso B S' hS'
    ((smallerBasePresheafForgetIso B S S' hS hS' g).app F) h

/-- The algebraic spaces over `S` are the algebraic spaces over `S'` with a morphism to `h_S`. -/
@[stacks 04SG "the equivalence"]
noncomputable def spacesOverSmallerBaseEquivalence :
    AlgebraicSpaces B S hS ≌ SpacesOverSmallerBase B S S' hS hS' g :=
  letI : ObjectProperty.IsClosedUnderIsomorphisms
      (fun X : Over (yoneda.obj (Over.mk g) : (BigFppfOver B S' hS')ᵒᵖ ⥤ Type u) ↦
        IsAlgebraicSpace B S' hS' X.left) :=
    ⟨fun e hX ↦ isAlgebraicSpace_of_iso B S' hS'
      ((Over.forget (yoneda.obj (Over.mk g))).mapIso e).symm hX⟩
  (smallerBasePresheafEquivalence B S S' hS hS' g).congrFullSubcategory (by
    funext F
    refine propext (Iff.trans ?_ (isAlgebraicSpace_viewOver_iff B S S' hS hS' g F))
    exact ⟨isAlgebraicSpace_of_iso B S' hS'
        ((smallerBasePresheafForgetIso B S S' hS hS' g).app F).symm,
      isAlgebraicSpace_of_iso B S' hS'
        ((smallerBasePresheafForgetIso B S S' hS hS' g).app F)⟩)

end AlgebraicGeometry
