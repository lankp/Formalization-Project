/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PointsAndCoverings/LargeFieldSurjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, statements and docstrings
revised.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsAndCoverings.LargeFieldCovering
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsAndCoverings.LargeFieldLift

/-!
# Surjectivity on points over large algebraically closed fields

## Main results

* `AlgebraicGeometry.Space.isSurjective_iff_surjective_app_of_lambdaCard`: a morphism of algebraic
  spaces is surjective if and only if it is surjective on the points over all large algebraically
  closed fields.

## References

* [Stacks Project, Tag 0488](https://stacks.math.columbia.edu/tag/0488)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

/-- A morphism from `X` to `Y` of algebraic spaces with étale atlases `UX` and `UY` is surjective if
and only if it is surjective on `k`-points for every algebraically closed field `k` over `S` whose
cardinality is greater than $\lambda(UX)$ and at least $\lambda(UY)$ [Stacks Project, Tag 0488]. -/
theorem isSurjective_iff_surjective_app_of_lambdaCard
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (a : X ⟶ Y)
    (UX UY : BigFppfOver B S hS)
    (fX : yoneda.obj UX ⟶ X) (fY : yoneda.obj UY ⟶ Y)
    (hfX_surjective : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) fX)
    (hfX_etale : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) fX)
    (hfY_surjective : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) fY)
    (hfY_etale : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) fY) :
    IsSurjective B S hS a ↔
      ∀ (k : Type u) [Field k] [IsAlgClosed k] (hk : B.Contains (Spec (.of k)))
        (b : Spec (.of k) ⟶ S),
        ((BigFppfOver.toScheme B S hS).obj UX).lambdaCard < Cardinal.mk k →
        ((BigFppfOver.toScheme B S hS).obj UY).lambdaCard ≤ Cardinal.mk k →
        Function.Surjective
          (a.app (Opposite.op (Over.mk (⟨b⟩ : B.obj hk ⟶ B.obj hS)))) := by
  constructor
  · intro hsurj k _ _ hk b hlx _ ybar
    obtain ⟨x, hx⟩ := hsurj ((⟨k, hk, b, ybar⟩ : FieldValuedPoint B S hS Y).class B S hS Y)
    obtain ⟨z, hz, -⟩ :=
      exists_lift_of_large_field B S hS hX hY a UX fX hfX_surjective hfX_etale k hk b hlx x
        ybar hx
    exact ⟨z, hz⟩
  · intro h y
    obtain ⟨q, hq, hqY, hqX⟩ :=
      exists_geometricPoint_liesOver_of_lambdaCard B S hS X Y hX hY UX UY fX fY
        hfX_surjective hfX_etale hfY_surjective hfY_etale y
    have : IsAlgClosed q.val.carrier := q.property
    obtain ⟨z, hz⟩ :=
      h q.val.carrier q.val.contained q.val.toBase hqX hqY q.val.value
    refine ⟨(⟨q.val.carrier, q.val.contained, q.val.toBase, z⟩ :
      FieldValuedPoint B S hS X).class B S hS X, ?_⟩
    rw [pointsMap_class]
    exact (congrArg (fun w ↦ FieldValuedPoint.class B S hS Y
      (⟨q.val.carrier, q.val.contained, q.val.toBase, w⟩ : FieldValuedPoint B S hS Y)) hz).trans hq

end AlgebraicGeometry.Space

end
