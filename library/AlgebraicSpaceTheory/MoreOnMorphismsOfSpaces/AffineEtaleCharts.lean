/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/BottomRankStratumExistence.lean,
RelativelyPerfectClosedFibre.lean, ResolutionPropertyDescentSituation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ChartBasicOpenLocalization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.Dimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseOpenChartSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartPointLifts
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffineChartModel
public import Preliminaries.Categories.SubfunctorFactor
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Comparison

/-!
# Affine étale charts of algebraic spaces

## Main results

* `exists_affine_isSurjective_isEtale_of_isQuasiCompactSpace`,
  `exists_specFppfOver_surjective_etale_chart`: a quasi-compact algebraic space has a surjective
  étale chart by an affine scheme, and by the spectrum of a ring.
* `exists_affine_smallEtale_chart_lift`: a morphism to an algebraic space with an étale chart lifts
  to affine étale charts of its source.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03H5, 03H6, 0GUY
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance] pointTopology

/-- A quasi-compact algebraic space has a surjective étale chart by an affine scheme. -/
@[stacks 0GUY "the existence of the affine surjective étale chart of the situation"]
theorem exists_affine_isSurjective_isEtale_of_isQuasiCompactSpace (X : AlgebraicSpaces B S hS)
    (hX : IsQuasiCompactSpace B S hS X.1) :
    ∃ (V : BigFppfOver B S hS) (φ : yoneda.obj V ⟶ X.1),
      IsAffine ((BigFppfOver.toScheme B S hS).obj V) ∧
        IsSurjective B S hS φ ∧ IsEtale B S hS φ := by
  obtain ⟨V, φ, haffine, hsurjective, hetale⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS X.1 X.2).1 hX
  exact ⟨V, φ, haffine,
    (presheafSurjective_iff_isSurjective_yoneda B S hS X.1 X.2 V φ).1 hsurjective, hetale⟩

/-- A quasi-compact algebraic space has a surjective étale chart by the spectrum of a ring. -/
theorem exists_specFppfOver_surjective_etale_chart (X : AlgebraicSpaces B S hS)
    (hqc : IsQuasiCompactSpace B S hS X.1) :
    ∃ (A : Type u) (_ : CommRing A) (hA : B.Contains (Spec (CommRingCat.of A)))
      (gA : B.obj hA ⟶ B.obj hS)
      (φ : (⟨yoneda.obj (specFppfOver B S hS hA gA), isAlgebraicSpace_yoneda B S hS _⟩ :
        AlgebraicSpaces B S hS) ⟶ X),
      IsEtale B S hS φ.hom ∧ Function.Surjective (pointsMap B S hS _ φ.hom) := by
  obtain ⟨U, a, hU, hsurj, het⟩ :=
    exists_affine_isSurjective_isEtale_of_isQuasiCompactSpace B S hS X hqc
  let e := ((BigFppfOver.toScheme B S hS).obj U).isoSpec
  have hA : B.Contains (Spec (CommRingCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))) :=
    lt_of_le_of_lt (Scheme.size_le_of_mono_quasiCompact e.inv) U.left.2
  let gA : B.obj hA ⟶ B.obj hS := ObjectProperty.homMk e.inv ≫ U.hom
  let eV : specFppfOver B S hS hA gA ≅ U :=
    Over.isoMk (B.inclusion.preimageIso e.symm) (B.inclusion.map_injective (by
      rw [Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage]
      rfl))
  refine ⟨_, inferInstance, hA, gA, ObjectProperty.homMk (yoneda.map eV.hom ≫ a),
    isEtale_comp B S hS (isEtale_of_iso B S hS (yoneda.mapIso eV)) het, fun x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := hsurj x
  refine ⟨pointsMap B S hS _ (yoneda.map eV.inv) y,
    (pointsMap_comp_apply B S hS (yoneda.map eV.inv) (yoneda.map eV.hom ≫ a) y).symm.trans ?_⟩
  rw [← Functor.map_comp_assoc, eV.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

variable {B S hS}

/-- Let `f : Y ⟶ X` be a morphism of algebraic spaces, `V` an étale chart of `X` and `y` a point of
`Y` whose image lies in the image of `V`.  Then there is an affine étale chart `W` of `Y` with `y`
in its image and a morphism `W ⟶ V` over `f`. -/
theorem exists_affine_smallEtale_chart_lift {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (V : SmallEtale B S hS X.1) (y : points B S hS Y.1)
    (hy : pointsMap B S hS Y.1 f.hom y ∈
      Set.range (pointsMap B S hS (yoneda.obj V.1.left) V.1.hom)) :
    ∃ (W : SmallEtale B S hS Y.1) (k : W.1.left ⟶ V.1.left),
      y ∈ Set.range (pointsMap B S hS (yoneda.obj W.1.left) W.1.hom) ∧
        IsAffine (chartScheme W) ∧
        chartToSpace B S hS Y W ≫ f = representedSpaceMap B S hS k ≫ chartToSpace B S hS X V := by
  obtain ⟨W, k, ⟨w, rfl⟩, hk⟩ := exists_smallEtale_chart_lift B S hS Y.2 f.hom V y hy
  obtain ⟨_, ⟨O, hO, rfl⟩, hwO, -⟩ :=
    (chartScheme W).isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (pointsToScheme B S hS W.1.left w)) isOpen_univ
  refine ⟨openChart B S hS Y.1 W O, openSubHom _ O ≫ k, ?_, hO, InducedCategory.hom_ext ?_⟩
  · rw [range_pointsMap_openChart]
    exact ⟨w, hwO, rfl⟩
  · change (yoneda.map (openSubHom _ O) ≫ W.1.hom) ≫ f.hom =
      yoneda.map (openSubHom _ O ≫ k) ≫ V.1.hom
    rw [Functor.map_comp, Category.assoc, Category.assoc, hk]

end AlgebraicGeometry.Space
