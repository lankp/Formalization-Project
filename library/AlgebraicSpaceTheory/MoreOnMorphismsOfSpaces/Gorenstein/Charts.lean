/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeSpaceMapComp
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ElementaryEtaleNeighborhood
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelationFibers
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Gorenstein.EtaleCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IsoInvariance
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.LocalProperties.EtaleLocalList
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.MonomorphismPoints
public import Preliminaries.SitesAndSheaves.Density
public import SchemeTheory.Descent.Germs.FiberDimension
public import SchemeTheory.EtaleCohomology.PullbackStalk.SitePoint
public import SchemeTheory.EtaleCohomology.StalkEquivalence.FieldFiber
public import SchemeTheory.MoreOnMorphisms.Fibres
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBoundedBaseChange
public import SchemeTheory.MorphismsOfSchemes.Limits.DescendingMorphisms.EtaleUnramified

/-!
# Gorenstein morphisms of algebraic spaces on étale charts

## Main results

* `AlgebraicGeometry.Space.isGorenstein_iff_forall_isGorensteinAt_of_charts`: a morphism of
  algebraic spaces is Gorenstein if and only if the morphism of schemes it induces on étale charts,
  that of the source surjective, is Gorenstein.

## References

* [Stacks Project, Tag 04NC](https://stacks.math.columbia.edu/tag/04NC)
* [Stacks Project, Tag 0E14](https://stacks.math.columbia.edu/tag/0E14)
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `f : X ⟶ Y` be a morphism and `h : U ⟶ V` a morphism of schemes with locally Noetherian
fibres over it, for an étale surjective chart `U ⟶ X` and an étale chart `V ⟶ Y`.  Then `f` is
Gorenstein if and only if `h` is Gorenstein at every point of `U`
([Stacks, Tags 0E14 and 04NC]). -/
theorem isGorenstein_iff_forall_isGorensteinAt_of_charts {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : X ⟶ Y) (U V : BigFppfOver B S hS)
    (a : yoneda.obj U ⟶ X) (b : yoneda.obj V ⟶ Y) (h : U ⟶ V)
    (ha : IsEtale B S hS a) (hsurj : IsSurjective B S hS a) (hb : IsEtale B S hS b)
    (comm : a ≫ f = yoneda.map h ≫ b)
    (hc : ∀ y : (BigFppfOver.toScheme B S hS).obj V,
      IsLocallyNoetherian (((BigFppfOver.toScheme B S hS).map h).fiber y)) :
    IsGorenstein B S hS f ↔ ∀ x : (BigFppfOver.toScheme B S hS).obj U,
      Scheme.Hom.IsGorensteinAt ((BigFppfOver.toScheme B S hS).map h) hc x := by
  have key (x : (BigFppfOver.toScheme B S hS).obj U) :
      Scheme.Hom.IsGorensteinAt ((BigFppfOver.toScheme B S hS).map h) hc x ↔
        IsGorensteinAt B S hS f (pointsMap B S hS (yoneda.obj U) a
          ((schemePointRepresentative B S hS U x).class B S hS (yoneda.obj U))) := by
    have h₁ := isGorensteinAt_yoneda_iff B S hS U V h hc (schemePointRepresentative B S hS U x)
    rw [schemePointRepresentative_point B S hS U x] at h₁
    exact h₁.symm.trans (isGorensteinAt_chart_iff B S hS f U V a b h
      (presheaf_etale_of_isEtale B S hS ha) (presheaf_etale_of_isEtale B S hS hb) comm hc _
      (IsLocalRing.closedPoint _))
  refine ⟨fun hf x ↦ (key x).2 (hf _), fun hf y ↦ ?_⟩
  obtain ⟨z, rfl⟩ := hsurj y
  induction z using Quot.inductionOn with | _ p =>
  have h₁ := (key ((BigFppfOver.toScheme B S hS).map p.value
    (IsLocalRing.closedPoint p.carrier))).1 (hf _)
  rwa [schemePointRepresentative_class B S hS U p] at h₁

end AlgebraicGeometry.Space
