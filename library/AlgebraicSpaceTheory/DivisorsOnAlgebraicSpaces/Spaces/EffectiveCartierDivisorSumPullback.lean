/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EffectiveCartierDivisorSumPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

import SchemeTheory.PropertiesOfSchemes.FreeSections
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierDivisorSumEffective
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleCharts
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.LocallyPrincipalPullback
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
import SchemeTheory.GroupoidSchemes.InvariantSubobject
import SchemeTheory.Schemes.IdealSheafComapMul

/-!
# The inverse image of a sum of closed subspaces

Let `f : Y ⟶ X` be a morphism of algebraic spaces and `D₁`, `D₂` closed subspaces of `X`. Then
`f⁻¹(D₁ + D₂) = f⁻¹(D₁) + f⁻¹(D₂)`. So the pullback of `D₁ + D₂` is defined if those of `D₁` and
`D₂` are.

## Main results

* `AlgebraicGeometry.Space.chartKer_sumClosedSubspaces`: on the chart on which the sum is formed,
  the ideal sheaf of the sum is the product of the ideal sheaves.
* `AlgebraicGeometry.Space.chartKer_preimage`: on a chart of the source over a chart of the target,
  the ideal sheaf of an inverse image is the inverse image of the ideal sheaf.
* `AlgebraicGeometry.Space.preimage_sumClosedSubspaces` and
  `AlgebraicGeometry.Space.isPullbackDefined_sumClosedSubspaces`: the two statements above.

## References

* [Stacks Project, Tag 0840](https://stacks.math.columbia.edu/tag/0840)
* [Stacks Project, Tag 083V](https://stacks.math.columbia.edu/tag/083V)
* [Stacks Project, Tag 083Y](https://stacks.math.columbia.edu/tag/083Y)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The chart ideal sheaf of a sum -/

/-- On the chart on which the sum is formed, the ideal sheaf of `D₁ + D₂` is the product of the
ideal sheaves of `D₁` and `D₂`. -/
theorem chartKer_sumClosedSubspaces (X : AlgebraicSpaces B S hS)
    (D₁ D₂ : ClosedSubspaces B S hS X.1) :
    chartKer B S hS X (sumClosedSubspaces B S hS X D₁ D₂) (atlasHom B S hS X) =
      chartKer B S hS X D₁ (atlasHom B S hS X) * chartKer B S hS X D₂ (atlasHom B S hS X) := by
  have hinv := isInvariantSubscheme_mul_chartKer B S hS X (atlasHom_surjective B S hS X) D₁ D₂
  set J := chartKer B S hS X D₁ (atlasHom B S hS X) *
    chartKer B S hS X D₂ (atlasHom B S hS X)
  set Zs := sumClosedSubspaces B S hS X D₁ D₂
  have hZ1 : Zs.1 = invariantSubspace B S hS (atlasHom B S hS X)
      (Subobject.mk J.subschemeι) := rfl
  have himm1 : AlgebraicGeometry.IsImmersion (Subobject.mk ((BigFppfOver.toScheme B S hS).map
      (Zs.2.2.rep.snd (atlasHom B S hS X)))).arrow := by
    rw [← Subobject.underlyingIso_hom_comp_eq_mk]
    infer_instance
  have himm2 : AlgebraicGeometry.IsImmersion (Subobject.mk J.subschemeι).arrow := by
    rw [← Subobject.underlyingIso_hom_comp_eq_mk]
    infer_instance
  have hpres : (Subobject.underlyingIso ((BigFppfOver.toScheme B S hS).map
        (Zs.2.2.rep.snd (atlasHom B S hS X)))).symm.hom ≫
      (Subobject.mk ((BigFppfOver.toScheme B S hS).map
        (Zs.2.2.rep.snd (atlasHom B S hS X)))).arrow =
      (BigFppfOver.toScheme B S hS).map (Zs.2.2.rep.snd (atlasHom B S hS X)) :=
    Subobject.underlyingIso_arrow _
  have hsp : subschemePoints B S hS (Subobject.mk ((BigFppfOver.toScheme B S hS).map
        (Zs.2.2.rep.snd (atlasHom B S hS X)))) =
      subschemePoints B S hS (Subobject.mk J.subschemeι) := by
    rw [subschemePoints_eq_range B S hS _ _ hpres,
      range_yoneda_snd_eq_preimage B S hS (atlasHom B S hS X) Zs.2.2.rep, hZ1,
      preimage_invariantSubspace B S hS (atlasHom_surjective B S hS X) _ hinv]
  refine Scheme.IdealSheafData.subobject_mk_subschemeι_inj.1 ?_
  rw [subobject_mk_chartKer B S hS X Zs (atlasHom B S hS X)]
  exact subschemePoints_injective B S hS himm1 himm2 hsp

/-! ### The chart ideal sheaf of an inverse image -/

variable {X Y : AlgebraicSpaces B S hS}

/-- Let `f : Y ⟶ X` be a morphism of algebraic spaces, `Z ⊆ X` a closed subspace and `r : A ⟶ W` a
morphism over `f` from an étale chart of `Y` to a chart of `X`. The ideal sheaf of `f⁻¹(Z)` at `A`
is the inverse image along `r` of the ideal sheaf of `Z` at `W`. -/
theorem chartKer_preimage (f : Y ⟶ X) (Z : ClosedSubspaces B S hS X.1)
    (A : SmallEtale B S hS Y.1) {W : BigFppfOver B S hS} (p : yoneda.obj W ⟶ X.1)
    (r : A.1.left ⟶ W) (hr : yoneda.map r ≫ p = A.1.hom ≫ f.hom) :
    chartKer B S hS Y ⟨Z.1.preimage f.hom,
        isClosedSubspace_preimage B S hS f.hom Z.1 X.2 Y.2 Z.2⟩ A.1.hom =
      (chartKer B S hS X Z p).comap ((BigFppfOver.toScheme B S hS).map r) := by
  rw [chartKer_eq, chartKer_eq, schemeKer_snd_preimage B S hS f Z A, ← hr,
    schemeKer_snd_comp B S hS Z p r]

/-! ### A chart of the source lying over both charts carrying the sums -/

/-- The base change to `Y` of the chart of `X` on which the sum is formed, over the chart of `Y` on
which the sum is formed. -/
noncomputable def sumChartOver (f : Y ⟶ X) : SmallEtale B S hS Y.1 :=
  ⟨CostructuredArrow.mk (yoneda.map ((sumAtlasChart B S hS X).2.rep.snd
        ((sumAtlasChart B S hS Y).1.hom ≫ f.hom)) ≫ (sumAtlasChart B S hS Y).1.hom),
    etale_comp_of_scheme B S hS _ (sumAtlasChart B S hS Y).1.hom
      ((sumAtlasChart B S hS X).2.property_snd _) (sumAtlasChart B S hS Y).2⟩

/-- The projection of `sumChartOver` to the chart of `Y` on which the sum is formed. -/
noncomputable def sumChartOverToTarget (f : Y ⟶ X) :
    sumChartOver B S hS f ⟶ sumAtlasChart B S hS Y :=
  ObjectProperty.homMk (CostructuredArrow.homMk ((sumAtlasChart B S hS X).2.rep.snd
    ((sumAtlasChart B S hS Y).1.hom ≫ f.hom)) rfl)

/-- The projection of `sumChartOver` to the chart of `X` on which the sum is formed. -/
noncomputable def sumChartOverToSource (f : Y ⟶ X) :
    (sumChartOver B S hS f).1.left ⟶ (sumAtlasChart B S hS X).1.left :=
  (sumAtlasChart B S hS X).2.rep.fst' ((sumAtlasChart B S hS Y).1.hom ≫ f.hom)

/-- The projection of `sumChartOver` to the chart of `X` lies over `f`. -/
theorem sumChartOverToSource_w (f : Y ⟶ X) :
    yoneda.map (sumChartOverToSource B S hS f) ≫ atlasHom B S hS X =
      (sumChartOver B S hS f).1.hom ≫ f.hom := by
  change yoneda.map ((sumAtlasChart B S hS X).2.rep.fst'
      ((sumAtlasChart B S hS Y).1.hom ≫ f.hom)) ≫ (sumAtlasChart B S hS X).1.hom =
    (sumChartOver B S hS f).1.hom ≫ f.hom
  rw [(sumAtlasChart B S hS X).2.rep.map_fst' ((sumAtlasChart B S hS Y).1.hom ≫ f.hom),
    (sumAtlasChart B S hS X).2.rep.w ((sumAtlasChart B S hS Y).1.hom ≫ f.hom),
    ← Category.assoc]
  rfl

/-- The chart `sumChartOver` is surjective. -/
theorem sumChartOver_isSurjective (f : Y ⟶ X) :
    IsSurjective B S hS (sumChartOver B S hS f).1.hom :=
  isSurjective_comp B S hS
    (isSurjective_of_presheafSurjective B S hS _
      (presheaf_yoneda_map_of_inverseImage B S hS inferInstance _
        ((atlasHom_surjective B S hS X).property_snd
          ((sumAtlasChart B S hS Y).1.hom ≫ f.hom))))
    (sumAtlasChart_isSurjective B S hS Y)

/-! ### The inverse image of the sum -/

/-- The inverse image of a sum of closed subspaces is the sum of the inverse images. -/
@[stacks 0840 "the inverse image commutes with the sum"]
theorem preimage_sumClosedSubspaces (f : Y ⟶ X) (D₁ D₂ : ClosedSubspaces B S hS X.1) :
    (⟨(sumClosedSubspaces B S hS X D₁ D₂).1.preimage f.hom,
        isClosedSubspace_preimage B S hS f.hom (sumClosedSubspaces B S hS X D₁ D₂).1 X.2 Y.2
          (sumClosedSubspaces B S hS X D₁ D₂).2⟩ : ClosedSubspaces B S hS Y.1) =
      sumClosedSubspaces B S hS Y
        ⟨D₁.1.preimage f.hom, isClosedSubspace_preimage B S hS f.hom D₁.1 X.2 Y.2 D₁.2⟩
        ⟨D₂.1.preimage f.hom, isClosedSubspace_preimage B S hS f.hom D₂.1 X.2 Y.2 D₂.2⟩ := by
  refine definingIdealSheaf_injective B S hS Y ?_
  refine structureSubmodule_ext_of_forall_isAffine_hom B S hS Y (sumChartOver B S hS f)
    (sumChartOver_isSurjective B S hS f) _ _ fun A hA m ↦ ?_
  have hAff : IsAffine ((BigFppfOver.toScheme B S hS).obj A.1.left) := hA
  have hw : yoneda.map ((SmallEtale.toOver B S hS Y.1).map m) ≫
      (sumChartOver B S hS f).1.hom = A.1.hom := CostructuredArrow.w m.1
  have hr : yoneda.map ((SmallEtale.toOver B S hS Y.1).map m ≫
      sumChartOverToSource B S hS f) ≫ atlasHom B S hS X =
      A.1.hom ≫ f.hom := by
    rw [Functor.map_comp, Category.assoc, sumChartOverToSource_w B S hS f, ← Category.assoc, hw]
  have e : ∀ Z : ClosedSubspaces B S hS Y.1, chartKer B S hS Y Z A.1.hom =
      Scheme.IdealSheafData.ofIdealTop (definingIdealAt B S hS Y Z (op A)) :=
    fun Z ↦ ker_rep_snd_eq_ofIdealTop_definingIdealAt B S hS Y Z A
  have h : Scheme.IdealSheafData.ofIdealTop (X := (BigFppfOver.toScheme B S hS).obj A.1.left)
      (definingIdealAt B S hS Y (preimageClosedSubspace f (sumClosedSubspaces B S hS X D₁ D₂))
        (op A)) =
      Scheme.IdealSheafData.ofIdealTop
        (definingIdealAt B S hS Y (preimageClosedSubspace f D₁) (op A) *
          definingIdealAt B S hS Y (preimageClosedSubspace f D₂) (op A)) := by
    have k (D : ClosedSubspaces B S hS X.1) := chartKer_preimage B S hS f D A
      (atlasHom B S hS X) _ hr
    refine Eq.trans ?_ (Scheme.IdealSheafData.ofIdealTop_mul _ _)
    rw [← e, ← e, ← e]
    refine (k _).trans (Eq.trans ?_ (congrArg₂ (· * ·) (k D₁) (k D₂)).symm)
    rw [chartKer_sumClosedSubspaces, DCAG.IdealSheaf.comap_mul]
  exact (Scheme.IdealSheafData.ofIdealTop_injective h).trans
    (definingIdealAt_sumClosedSubspaces_of_isAffine B S hS Y _ _ A
      (m ≫ sumChartOverToTarget B S hS f)).symm

/-- If the pullbacks of two closed subspaces along `f : Y ⟶ X` are defined, so is the pullback of
their sum. -/
@[stacks 0840 "the pullback of the sum is defined"]
theorem isPullbackDefined_sumClosedSubspaces (f : Y ⟶ X) (D₁ D₂ : ClosedSubspaces B S hS X.1)
    (h₁ : IsPullbackDefined B S hS f D₁) (h₂ : IsPullbackDefined B S hS f D₂) :
    IsPullbackDefined B S hS f (sumClosedSubspaces B S hS X D₁ D₂) := by
  rw [show IsPullbackDefined B S hS f (sumClosedSubspaces B S hS X D₁ D₂) =
      IsEffectiveCartierDivisor B S hS Y
        ⟨(sumClosedSubspaces B S hS X D₁ D₂).1.preimage f.hom,
          isClosedSubspace_preimage B S hS f.hom (sumClosedSubspaces B S hS X D₁ D₂).1 X.2 Y.2
            (sumClosedSubspaces B S hS X D₁ D₂).2⟩ from rfl,
    preimage_sumClosedSubspaces B S hS f D₁ D₂]
  exact isEffectiveCartierDivisor_sumClosedSubspaces B S hS Y _ _ h₁ h₂

end AlgebraicGeometry.Space

end
