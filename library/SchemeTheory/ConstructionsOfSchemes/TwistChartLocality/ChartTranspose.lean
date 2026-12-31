/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistChartLocality/ChartTranspose.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.ModulesOnSites.Localization.InverseImageComparison
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import Preliminaries.CohomologyOnSites.Monoidal.ComplexesOfModules
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Twist.Comparison
public import SchemeTheory.ConstructionsOfSchemes.TwistChartLocality.AdjointSections
public import SchemeTheory.ConstructionsOfSchemes.TwistChartLocality.TransposePullback
public import SchemeTheory.PropertiesOfSchemes.TransposeFactorization

/-!
# The inverse image of the comparison map of twists on a chart

The inverse image of the comparison map `DCAG.ProjTwistComparison.twistMap ψ hψ n` along the chart
`AlgebraicGeometry.Proj.awayι ℬ (ψ f)` is the transpose, along the morphism of spectra given by
`HomogeneousLocalization.Away.map ψ f`, of a morphism between quasi-coherent modules.

## Main definitions

* `DCAG.AlgebraicGeometry.TwistChartLocality.chartPushforwardTwistMap`: The morphism out of `𝒪_{Proj
  𝒜}(n)` whose transpose, along the chart of `Proj 𝒜` and the morphism of chart spectra, is the
  inverse image on the chart of the comparison map of twists: the map
  `DCAG.ProjTwistComparison.pushforwardTwistMap` followed by the unit of the adjunction of the chart
  of `Proj ℬ` and the comparisons of direct images.
* `DCAG.AlgebraicGeometry.TwistChartLocality.chartAdjointTwistMap`: The transpose of
  `DCAG.AlgebraicGeometry.TwistChartLocality.chartPushforwardTwistMap` along the chart
  `AlgebraicGeometry.Proj.awayι 𝒜 f`: a morphism on `Spec (𝒜₍f₎)` from the inverse image of `𝒪_{Proj
  𝒜}(n)` to the direct image of the inverse image of `𝒪_{Proj ℬ}(n)`.

## Main results

* `DCAG.AlgebraicGeometry.TwistChartLocality.pullback_awayι_map_twistMap_eq`: The inverse image on a
  chart of the comparison map of twists is the transpose of
  `DCAG.AlgebraicGeometry.TwistChartLocality.chartAdjointTwistMap`, preceded by the comparison of
  the inverse images along the two factorizations of the diagonal of the chart square.
* `DCAG.AlgebraicGeometry.TwistChartLocality.isIso_pullback_awayι_map_twistMap_iff`: The inverse
  image of `θ n` on the chart of `ψ f` is an isomorphism if and only if the transpose of
  `DCAG.AlgebraicGeometry.TwistChartLocality.chartAdjointTwistMap` is.

## References

* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01N2](https://stacks.math.columbia.edu/tag/01N2)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousIdeal HomogeneousLocalization
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open AlgebraicGeometry.Scheme.Modules

namespace DCAG.AlgebraicGeometry.TwistChartLocality

universe u

variable {A B : Type u} {σ τ : Type u}
  [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]
  (ψ : 𝒜 →+*ᵍ ℬ) (hψ : ℬ₊ ≤ 𝒜₊.map ψ) {d : ℕ} (hd : 0 < d) {f : A} (hf : f ∈ 𝒜 d) (n : ℤ)

/-- The morphism out of `𝒪_{Proj 𝒜}(n)` whose transpose, along the chart of `Proj 𝒜` and the
morphism of chart spectra, is the inverse image on the chart of the comparison map of twists: the
map `DCAG.ProjTwistComparison.pushforwardTwistMap` followed by the unit of the adjunction of the
chart of `Proj ℬ` and the comparisons of direct images. -/
def chartPushforwardTwistMap :
    twistingSheaf 𝒜 n ⟶
      (pushforward (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd)).obj
        ((pushforward (Spec.map (CommRingCat.ofHom (Away.map ψ f)))).obj
          ((pullback (AlgebraicGeometry.Proj.awayι ℬ (ψ f) (ψ.map_mem hf) hd)).obj
            (twistingSheaf ℬ n))) :=
  (DCAG.ProjTwistComparison.pushforwardTwistMap ψ hψ n ≫
      (pushforward (AlgebraicGeometry.Proj.map ψ hψ)).map
        ((pullbackPushforwardAdjunction
          (AlgebraicGeometry.Proj.awayι ℬ (ψ f) (ψ.map_mem hf) hd)).unit.app
            (twistingSheaf ℬ n))) ≫
    (pushforwardComp (AlgebraicGeometry.Proj.awayι ℬ (ψ f) (ψ.map_mem hf) hd)
        (AlgebraicGeometry.Proj.map ψ hψ)).hom.app _ ≫
      (pushforwardCongr (AlgebraicGeometry.Proj.awayι_comp_map ψ hψ hd f hf)).hom.app _ ≫
        (pushforwardComp (Spec.map (CommRingCat.ofHom (Away.map ψ f)))
            (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd)).inv.app _

/-- The transpose of `DCAG.AlgebraicGeometry.TwistChartLocality.chartPushforwardTwistMap` along the
chart `AlgebraicGeometry.Proj.awayι 𝒜 f`: a morphism on `Spec (𝒜₍f₎)` from the inverse image of
`𝒪_{Proj 𝒜}(n)` to the direct image of the inverse image of `𝒪_{Proj ℬ}(n)`. -/
def chartAdjointTwistMap :
    (pullback (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd)).obj (twistingSheaf 𝒜 n) ⟶
      (pushforward (Spec.map (CommRingCat.ofHom (Away.map ψ f)))).obj
        ((pullback (AlgebraicGeometry.Proj.awayι ℬ (ψ f) (ψ.map_mem hf) hd)).obj
          (twistingSheaf ℬ n)) :=
  ((pullbackPushforwardAdjunction (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd)).homEquiv _ _).symm
    (chartPushforwardTwistMap 𝒜 ℬ ψ hψ hd hf n)

/-- The inverse image on a chart of the comparison map of twists is the transpose of
`DCAG.AlgebraicGeometry.TwistChartLocality.chartAdjointTwistMap`, preceded by the comparison of the
inverse images along the two factorizations of the diagonal of the chart square. -/
theorem pullback_awayι_map_twistMap_eq :
    (pullback (AlgebraicGeometry.Proj.awayι ℬ (ψ f) (ψ.map_mem hf) hd)).map
        (DCAG.ProjTwistComparison.twistMap ψ hψ n) =
      (pullbackComp (AlgebraicGeometry.Proj.awayι ℬ (ψ f) (ψ.map_mem hf) hd)
            (AlgebraicGeometry.Proj.map ψ hψ)).hom.app (twistingSheaf 𝒜 n) ≫
        (pullbackCongr
              (AlgebraicGeometry.Proj.awayι_comp_map ψ hψ hd f hf)).hom.app
            (twistingSheaf 𝒜 n) ≫
          (pullbackComp (Spec.map (CommRingCat.ofHom (Away.map ψ f)))
                (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd)).inv.app (twistingSheaf 𝒜 n) ≫
            transpose (CommRingCat.ofHom (Away.map ψ f))
              ((pullback (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd)).obj (twistingSheaf 𝒜 n))
              ((pullback (AlgebraicGeometry.Proj.awayι ℬ (ψ f) (ψ.map_mem hf) hd)).obj
                (twistingSheaf ℬ n))
              (chartAdjointTwistMap 𝒜 ℬ ψ hψ hd hf n) := by
  have h1 : DCAG.ProjTwistComparison.twistMap ψ hψ n =
      ((pullbackPushforwardAdjunction (AlgebraicGeometry.Proj.map ψ hψ)).homEquiv
        (twistingSheaf 𝒜 n) (twistingSheaf ℬ n)).symm
          (DCAG.ProjTwistComparison.pushforwardTwistMap ψ hψ n) :=
    (Equiv.eq_symm_apply _).mpr (DCAG.ProjTwistComparison.homEquiv_twistMap ψ hψ n)
  refine Eq.trans (congrArg (pullback
    (AlgebraicGeometry.Proj.awayι ℬ (ψ f) (ψ.map_mem hf) hd)).map h1) ?_
  refine Eq.trans (map_homEquiv_symm
    (pullbackPushforwardAdjunction (AlgebraicGeometry.Proj.map ψ hψ))
    (pullbackPushforwardAdjunction (AlgebraicGeometry.Proj.awayι ℬ (ψ f) (ψ.map_mem hf) hd))
    (DCAG.ProjTwistComparison.pushforwardTwistMap ψ hψ n)) ?_
  refine Eq.trans (DCAG.TransposeFactorization.homEquiv_symm_comp_eq
    (AlgebraicGeometry.Proj.awayι ℬ (ψ f) (ψ.map_mem hf) hd) (AlgebraicGeometry.Proj.map ψ hψ)
    (Spec.map (CommRingCat.ofHom (Away.map ψ f))) (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd)
    (AlgebraicGeometry.Proj.awayι_comp_map ψ hψ hd f hf) (twistingSheaf 𝒜 n) _ _) ?_
  refine congrArg _ ?_
  refine congrArg _ ?_
  refine congrArg _ ?_
  exact CategoryTheory.Adjunction.comp_homEquiv_symm_apply
    (pullbackPushforwardAdjunction (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd))
    (pullbackPushforwardAdjunction (Spec.map (CommRingCat.ofHom (Away.map ψ f)))) _ _ _

/-- The inverse image of `θ n` on the chart of `ψ f` is an isomorphism if and only if the transpose
of `DCAG.AlgebraicGeometry.TwistChartLocality.chartAdjointTwistMap` is. -/
theorem isIso_pullback_awayι_map_twistMap_iff :
    IsIso ((pullback (AlgebraicGeometry.Proj.awayι ℬ (ψ f) (ψ.map_mem hf) hd)).map
        (DCAG.ProjTwistComparison.twistMap ψ hψ n)) ↔
      IsIso (transpose (CommRingCat.ofHom (Away.map ψ f))
        ((pullback (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd)).obj (twistingSheaf 𝒜 n))
        ((pullback (AlgebraicGeometry.Proj.awayι ℬ (ψ f) (ψ.map_mem hf) hd)).obj
          (twistingSheaf ℬ n))
        (chartAdjointTwistMap 𝒜 ℬ ψ hψ hd hf n)) := by
  have := NatIso.isIso_app_of_isIso (pullbackComp
    (AlgebraicGeometry.Proj.awayι ℬ (ψ f) (ψ.map_mem hf) hd)
    (AlgebraicGeometry.Proj.map ψ hψ)).hom (twistingSheaf 𝒜 n)
  have := NatIso.isIso_app_of_isIso (pullbackCongr
    (AlgebraicGeometry.Proj.awayι_comp_map ψ hψ hd f hf)).hom (twistingSheaf 𝒜 n)
  have := NatIso.isIso_app_of_isIso (pullbackComp
    (Spec.map (CommRingCat.ofHom (Away.map ψ f)))
    (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd)).inv (twistingSheaf 𝒜 n)
  rw [pullback_awayι_map_twistMap_eq 𝒜 ℬ ψ hψ hd hf n]
  simp only [isIso_comp_left_iff]

end DCAG.AlgebraicGeometry.TwistChartLocality
