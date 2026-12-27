/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.AlgebraicGeometry.Variety.Curve.ContractedDegree
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.FiniteDominant

/-!
# The degree of a pullback on a curve and the degree on the image curve

Let `F` be a proper scheme over a field `k` and `g : C ⟶ F` a morphism from an integral proper curve
over `k`.  If the image of `g` is a point, the pullback of an invertible module has degree zero on
`C`.  If not, its degree is the degree of `C` over its image times the degree on the image, which is
an integral closed curve in `F`.

## Main results

* `AlgebraicGeometry.invertibleCurveDegree_pullback_nonneg`: an invertible module whose degree is
  nonnegative on all integral closed curves in `F` pulls back to one of nonnegative degree on `C`.

## References

* [Stacks Project, Tag 0BET](https://stacks.math.columbia.edu/tag/0BET)
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- **Nonnegative degrees on the curves in `F` give nonnegative degrees of the pullbacks to curves**
([Stacks, Tag 0BET]). -/
theorem invertibleCurveDegree_pullback_nonneg (k : Type u) [Field k] {C F : Scheme.{u}}
    (p : F ⟶ Spec (.of k)) [IsProper p] (g : C ⟶ F) (q : C ⟶ Spec (.of k)) [IsProper q]
    (hq : g ≫ p = q) [IsIntegral C] (hC : topologicalKrullDim C = 1) (L : F.Modules)
    [SheafOfModules.IsInvertible F.presheaf F.ringCatSheaf.2 L]
    (hL : ∀ (D : Scheme.{u}) (i : D ⟶ F) (_ : IsClosedImmersion i) (_ : IsIntegral D)
      (hD : topologicalKrullDim D = 1),
      0 ≤ invertibleCurveDegree k (i ≫ p) hD.le ((Scheme.Modules.pullback i).obj L)) :
    0 ≤ invertibleCurveDegree k q hC.le ((Scheme.Modules.pullback g).obj L) := by
  subst hq
  by_cases hc : ∃ y : F, ∀ x : C, g.base x = y
  · obtain ⟨y, hy⟩ := hc
    exact (invertibleCurveDegree_pullback_eq_zero_of_forall_eq k (g ≫ p) hC.le g L y hy).ge
  have : IsProper g := IsProper.of_comp g p
  have : IsIntegral g.image := Stacks.Chow.isIntegral_image g
  have hc' : ¬ ∃ y : g.image, ∀ x : C, g.toImage.base x = y := fun ⟨y, hy⟩ ↦
    hc ⟨g.imageι y, fun x ↦ by rw [← hy x, ← Scheme.Hom.comp_apply, g.toImage_imageι]⟩
  have hw : g.toImage ≫ g.imageι ≫ p = g ≫ p := by rw [g.toImage_imageι_assoc]
  have : IsProper g.toImage := by
    have : IsProper (g.toImage ≫ g.imageι) := by rwa [g.toImage_imageι]
    exact IsProper.of_comp g.toImage g.imageι
  have : CompactSpace C := (quasiCompact_iff_compactSpace (f := g ≫ p)).1 inferInstance
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (g ≫ p)
  have : IsNoetherian C := { }
  have : IsFinite g.toImage := g.toImage.isFinite_of_not_subsingleton_range hC.le fun hs ↦
    hc' ⟨g.toImage (genericPoint C), fun x ↦ hs ⟨x, rfl⟩ ⟨_, rfl⟩⟩
  have hD : topologicalKrullDim g.image = 1 :=
    (topologicalKrullDim_eq_of_isFinite_of_isDominant g.toImage).symm.trans hC
  have : IsCurve k (g ≫ p) := { topologicalKrullDim_eq_one := hC }
  have : IsCurve k (g.imageι ≫ p) := { topologicalKrullDim_eq_one := hD }
  have e : (Scheme.Modules.pullback g).obj L ≅
      (Scheme.Modules.pullback g.toImage).obj ((Scheme.Modules.pullback g.imageι).obj L) :=
    (Scheme.Modules.pullbackCongr g.toImage_imageι.symm).app L ≪≫
      ((Scheme.Modules.pullbackComp g.toImage g.imageι).app L).symm
  rw [invertibleCurveDegree_eq_of_iso k (g ≫ p) hC.le e,
    invertibleCurveDegree_pullback_eq_degreeOver_mul k (g ≫ p) (g.imageι ≫ p) g.toImage hw hc']
  exact mul_nonneg (Int.natCast_nonneg _) (hL _ g.imageι inferInstance inferInstance hD)

end AlgebraicGeometry
