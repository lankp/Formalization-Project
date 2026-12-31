/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineChartAtFinitePoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineHomTfae
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitClosedImmersion
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SheafCoproduct
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineBaseChangeLocal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange

/-!
# An affine étale chart through finitely many points

Finitely many points of an algebraic space over `S` lie in the image of one étale morphism from an
affine scheme.  This is a step in the proof of Stacks 082H.

## Main results

* `AlgebraicGeometry.Space.exists_affine_etale_chart_at_finite_points`: the chart.

## References

* [Stacks Project, Tag 03EC](https://stacks.math.columbia.edu/tag/03EC)
* [Stacks Project, Tag 03FX](https://stacks.math.columbia.edu/tag/03FX)
* [Stacks Project, Tag 082H](https://stacks.math.columbia.edu/tag/082H)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A morphism from a coproduct of schemes is étale if its restriction to each summand is. -/
private theorem etale_of_iso_sigma {ι : Type u} {X : ι → Scheme.{u}} {T Y : Scheme.{u}}
    (e : ∐ X ≅ T) (d : T ⟶ Y) (h : ∀ a, Etale (Sigma.ι X a ≫ e.hom ≫ d)) : Etale d := by
  have hd : d = e.inv ≫ Sigma.desc fun a ↦ Sigma.ι X a ≫ e.hom ≫ d := by
    rw [Iso.eq_inv_comp]
    exact Sigma.hom_ext _ _ fun a ↦ by simp
  have : IsZariskiLocalAtSource @Etale :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale) (Q := RingHom.Etale)
  have : Etale (Sigma.desc fun a ↦ Sigma.ι X a ≫ e.hom ≫ d) :=
    IsZariskiLocalAtSource.sigmaDesc h
  rw [hd]
  infer_instance

/-- Every finite family of points of an algebraic space over `S` lies in the image of an étale
morphism from an object of the big fppf site whose scheme is affine.  This is the step "choose an
affine scheme `Z` and an étale morphism `Z ⟶ X` such that the `xᵢ` are in the image" in the proof
of Stacks 082H. -/
theorem exists_affine_etale_chart_at_finite_points
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
    {n : ℕ} (x : Fin n → points B S hS F) :
    ∃ (Z : BigFppfOver B S hS) (b : yoneda.obj Z ⟶ F),
      IsAffine ((BigFppfOver.toScheme B S hS).obj Z) ∧
      (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf b ∧
      ∀ i, ∃ z : points B S hS (yoneda.obj Z),
        pointsMap B S hS (yoneda.obj Z) b z = x i := by
  classical
  obtain ⟨U, f, I, W, j, e, hfSurj, hfE, hWaffine, hιe, hjOI, -, -⟩ :=
    IsAlgebraicSpace.exists_affine_coproduct_atlas B S hS F hF
  choose y hy using fun i : Fin n ↦ isSurjective_of_presheafSurjective B S hS f hfSurj (x i)
  choose k w hw using fun i : Fin n ↦
    (isOpenImmersion_cover_disjoint_of_iso_sigma e hιe).2.1 (pointsToScheme B S hS U (y i))
  -- `T` is the disjoint union of the summands that contain one of the points.
  obtain ⟨T, c, e', hce, huniv⟩ :=
    BigFppfOver.exists_coproduct_of_mk_le_aleph0 (B := B) (S := S) (hS := hS)
      (σ := ULift.{u} (Fin n)) Cardinal.mk_le_aleph0 fun a ↦ W (k a.down)
  obtain ⟨d, hd⟩ := huniv fun a : ULift.{u} (Fin n) ↦ j (k a.down)
  have hWa : ∀ a : ULift.{u} (Fin n),
      IsAffine ((BigFppfOver.toScheme B S hS).obj (W (k a.down))) := fun a ↦ hWaffine _
  have hdE : Etale ((BigFppfOver.toScheme B S hS).map d) :=
    etale_of_iso_sigma e' _ fun a ↦ by
      have := hjOI (k a.down)
      rw [← Category.assoc, hce a, ← Functor.map_comp, hd a]
      infer_instance
  refine ⟨T, yoneda.map d ≫ f, IsAffine.of_isIso e'.inv,
    etale_comp_of_scheme B S hS d f hdE hfE, fun i ↦ ?_⟩
  obtain ⟨z, hz⟩ := surjective_pointsToScheme B S hS T
    ((BigFppfOver.toScheme B S hS).map (c ⟨i⟩) (w i))
  have hdz : pointsMap B S hS (yoneda.obj T) (yoneda.map d) z = y i := by
    refine injective_pointsToScheme B S hS U ?_
    rw [pointsToScheme_pointsMap_yoneda, hz, ← Scheme.Hom.comp_apply, ← Functor.map_comp,
      hd ⟨i⟩, hw i]
  exact ⟨z, by rw [pointsMap_comp_apply, hdz, hy i]⟩

end AlgebraicGeometry.Space
