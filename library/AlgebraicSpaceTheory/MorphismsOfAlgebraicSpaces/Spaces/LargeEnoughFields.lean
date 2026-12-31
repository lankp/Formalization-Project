/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/LargeEnoughFields.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsAndCoverings.LargeFieldFibre
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsAndCoverings.LargeFieldSurjective
public import Preliminaries.Tags.StacksAttribute

/-!
# Geometric points over large fields

Let `X` and `Y` be algebraic spaces over `S`. Every point of `Y` is the image of a geometric point
over an algebraically closed field that may be taken large. Over a large field `k`, every point of
`X` above a `k`-point of `Y` comes from a `k`-point of `X`. Surjectivity of `X ⟶ Y` can be tested on
points over large fields.

## References

* [Stacks Project, Tag 0488](https://stacks.math.columbia.edu/tag/0488)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- Let `X` and `Y` be algebraic spaces over `S`, and let `λ(X)` and `λ(Y)` be the cardinals
`AlgebraicGeometry.Scheme.lambdaCard` of a surjective étale chart of each. In (1), (2) and (5) the
field `k` ranges over the algebraically closed fields over `S`. 1. The geometric points `ȳ ∈ Y(k)`
cover `|Y|`. 2. The geometric points `ȳ ∈ Y(k)` with `|k| ≥ λ(Y)` and `|k| > λ(X)` cover `|Y|`. 3.
For a geometric point `Spec k → S` with image `s` and `|k| > λ(X)`, the map `X(k) → |X_s|` is
surjective. 4. For a morphism `X → Y` and a geometric point `Spec k → S` with `|k| > λ(X)`, the map
`X(k) → |X| ×_{|Y|} Y(k)` is surjective. 5. A morphism `X → Y` is surjective if and only if `X(k) →
Y(k)` is surjective for all `k` with `|k| > λ(X)` and `|k| ≥ λ(Y)`. -/
@[stacks 0488]
theorem geometricPoints_large_enough
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) :
    -- (1) geometric points cover the point set
    (∀ y : points B S hS Y, ∃ p : GeometricPoint B S hS Y, p.image = y) ∧
    -- (2) geometric points over large enough fields cover the point set
    (∀ (UX UY : BigFppfOver B S hS) (fX : yoneda.obj UX ⟶ X) (fY : yoneda.obj UY ⟶ Y),
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) fX →
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) fX →
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) fY →
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) fY →
      ∀ y : points B S hS Y, ∃ p : GeometricPoint B S hS Y, p.LiesOver y ∧
        ((BigFppfOver.toScheme B S hS).obj UY).lambdaCard ≤ Cardinal.mk p.val.carrier ∧
        ((BigFppfOver.toScheme B S hS).obj UX).lambdaCard < Cardinal.mk p.val.carrier) ∧
    -- (3) `X(k) → |X_s|` is surjective
    (∀ (U : BigFppfOver B S hS) (f : yoneda.obj U ⟶ X),
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) f →
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) f →
      ∀ (k : Type u) [Field k] [IsAlgClosed k] (hk : B.Contains (Spec (.of k)))
        (b : Spec (.of k) ⟶ S),
        ((BigFppfOver.toScheme B S hS).obj U).lambdaCard < Cardinal.mk k →
      ∀ (s : S) (hs : ∀ t, b t = s) (Xs : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
        (pr : Xs ⟶ X) (pr' : Xs ⟶ yoneda.obj (residueSiteObject B S hS s))
        (hpb : IsPullback pr pr' (toBaseSiteMap B S hS X)
          (yoneda.map (toBaseSiteObject B S hS (residueSiteObject B S hS s)))),
        Function.Surjective (fibrePointOfFieldPoint B S hS hk b s hs pr pr' hpb)) ∧
    -- (4) `X(k) → |X| ×_{|Y|} Y(k)` is surjective
    (∀ (a : X ⟶ Y) (U : BigFppfOver B S hS) (f : yoneda.obj U ⟶ X),
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) f →
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) f →
      ∀ (k : Type u) [Field k] [IsAlgClosed k] (hk : B.Contains (Spec (.of k)))
        (b : Spec (.of k) ⟶ S),
        ((BigFppfOver.toScheme B S hS).obj U).lambdaCard < Cardinal.mk k →
      ∀ (x : points B S hS X)
        (y : Y.obj (Opposite.op (Over.mk (⟨b⟩ : B.obj hk ⟶ B.obj hS)))),
        pointsMap B S hS X a x =
            (⟨k, hk, b, y⟩ : FieldValuedPoint B S hS Y).class B S hS Y →
        ∃ z : X.obj (Opposite.op (Over.mk (⟨b⟩ : B.obj hk ⟶ B.obj hS))),
          a.app (Opposite.op (Over.mk (⟨b⟩ : B.obj hk ⟶ B.obj hS))) z = y ∧
          (⟨k, hk, b, z⟩ : FieldValuedPoint B S hS X).class B S hS X = x) ∧
    -- (5) surjectivity is tested on the field-valued points over large enough fields
    (∀ (a : X ⟶ Y) (UX UY : BigFppfOver B S hS)
        (fX : yoneda.obj UX ⟶ X) (fY : yoneda.obj UY ⟶ Y),
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) fX →
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) fX →
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) fY →
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) fY →
      (IsSurjective B S hS a ↔
        ∀ (k : Type u) [Field k] [IsAlgClosed k] (hk : B.Contains (Spec (.of k)))
          (b : Spec (.of k) ⟶ S),
          ((BigFppfOver.toScheme B S hS).obj UX).lambdaCard < Cardinal.mk k →
          ((BigFppfOver.toScheme B S hS).obj UY).lambdaCard ≤ Cardinal.mk k →
          Function.Surjective
            (a.app (Opposite.op (Over.mk (⟨b⟩ : B.obj hk ⟶ B.obj hS)))))) :=
  ⟨fun y ↦ exists_geometricRepresentative B S hS Y y,
   fun UX UY fX fY hXs hXe hYs hYe y ↦
     exists_geometricPoint_liesOver_of_lambdaCard B S hS X Y hX hY UX UY fX fY
       hXs hXe hYs hYe y,
   fun U f hfs hfe k _ _ hk b hlarge s hs _Xs pr pr' hpb ↦
     surjective_fibrePointOfFieldPoint B S hS hX U f hfs hfe k hk b hlarge s hs pr pr' hpb,
   fun a U f hfs hfe k _ _ hk b hlarge x y hxy ↦
     exists_lift_of_large_field B S hS hX hY a U f hfs hfe k hk b hlarge x y hxy,
   fun a UX UY fX fY hXs hXe hYs hYe ↦
     isSurjective_iff_surjective_app_of_lambdaCard B S hS hX hY a UX UY fX fY
       hXs hXe hYs hYe⟩

end AlgebraicGeometry.Space

end
