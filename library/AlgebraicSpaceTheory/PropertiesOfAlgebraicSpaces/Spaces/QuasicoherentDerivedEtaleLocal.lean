/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentDerivedEtaleLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentEtaleMorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartEquivalenceClosure
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory

/-!
# Quasi-coherent cohomology and étale morphisms

## Main definitions

* `AlgebraicGeometry.Space.DerivedQuasicoherentPullback`: the restriction of `E` along an étale
  morphism `Y ⟶ X` lies in `D_QCoh(𝒪_Y)`.

## Main results

* `AlgebraicGeometry.Space.isQuasicoherentOnSite_etaleModulePullback`: the restriction of a
  quasi-coherent module along an étale morphism is quasi-coherent.
* `AlgebraicGeometry.Space.isQuasicoherentOnSite_of_forall_affine_chart`: a module is quasi-coherent
  if its restrictions to the affine étale charts are.
* `AlgebraicGeometry.Space.derivedQuasicoherentPullback_iff`: the restriction of `E` lies in
  `D_QCoh(𝒪_Y)` if and only if those of its cohomology sheaves are quasi-coherent.

## References

* [Stacks Project, Tag 03M0](https://stacks.math.columbia.edu/tag/03M0)
* [Stacks Project, Tag 071X](https://stacks.math.columbia.edu/tag/071X)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {X Y : AlgebraicSpaces B S hS}

/-! ### Quasi-coherence and étale pullback of modules -/

/-- The restriction of a quasi-coherent module along an étale morphism is quasi-coherent. -/
theorem isQuasicoherentOnSite_etaleModulePullback (f : Y ⟶ X) (hf : IsEtale B S hS f.hom)
    (M : Modules.{u, u} B S hS X.1 X.2) (hM : M.IsQuasicoherentOnSite) :
    ((etaleModulePullback B S hS f hf).obj M).IsQuasicoherentOnSite := by
  refine ⟨fun V ↦ ?_⟩
  obtain ⟨I, Z, h, hcov, hpres⟩ :=
    hM.locally_hasGlobalPresentation ((ringedSitePostcomp B S hS f hf).obj V)
  have hlift : (Sieve.ofArrows Z h).functorPullback (ringedSitePostcomp B S hS f hf) ∈
      (smallEtaleRingedSite B S hS Y.1 Y.2).J V :=
    SmallEtale.smallEtalePostcomp_cover_lift B S hS f hf V _ hcov
  let Ar := {A : Over V //
    ((Sieve.ofArrows Z h).functorPullback (ringedSitePostcomp B S hS f hf)).arrows A.hom}
  have hEq : Sieve.ofArrows (fun A : Ar ↦ A.1.left) (fun A : Ar ↦ A.1.hom) =
      (Sieve.ofArrows Z h).functorPullback (ringedSitePostcomp B S hS f hf) := by
    refine le_antisymm ?_ ?_
    · intro T g hg
      obtain ⟨A, b, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hg
      exact ((Sieve.ofArrows Z h).functorPullback
        (ringedSitePostcomp B S hS f hf)).downward_closed A.2 b
    · intro T g hg
      exact (Sieve.mem_ofArrows_iff _ _ _).2 ⟨⟨Over.mk g, hg⟩, 𝟙 T, by simp⟩
  refine ⟨Ar, fun A ↦ A.1.left, fun A ↦ A.1.hom, ?_, fun A ↦ ?_⟩
  · rw [hEq]
    exact hlift
  · obtain ⟨j, b, -⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp A.2
    rw [hasGlobalPresentation_over_postcomp_iff B S hS f hf M A.1.left]
    exact DCAG.SheafOfModules.hasGlobalPresentation_overMap M b (hpres j)

/-- A module is quasi-coherent if its restrictions to the affine étale charts are. -/
theorem isQuasicoherentOnSite_of_forall_affine_chart (M : Modules.{u, u} B S hS X.1 X.2)
    (h : ∀ A : SmallEtale B S hS X.1,
        IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj A)) →
        ((etaleModulePullback B S hS (chartToSpace B S hS X A)
          (isEtale_chartToSpace B S hS X A)).obj M).IsQuasicoherentOnSite) :
    M.IsQuasicoherentOnSite := by
  refine (DCAG.SheafOfModules.isQuasicoherentOnSite_iff_exists_cover_hasGlobalPresentation
    M).2 ⟨{Z : (smallEtaleRingedSite B S hS X.1 X.2).C // (M.over Z).HasGlobalPresentation},
      fun z ↦ z.1, fun W ↦ ?_, fun z ↦ z.2⟩
  refine (smallEtaleRingedSite B S hS X.1 X.2).J.transitive
    (SmallEtale.coversTop_affineCharts B S hS X.1 W) _ ?_
  intro W' p hp
  obtain ⟨A, ⟨a⟩⟩ := (Sieve.mem_ofObjects_iff _ p).mp hp
  set f := chartToSpace B S hS X A.1
  set hf := isEtale_chartToSpace B S hS X A.1
  set Va := (SmallEtale.chartLocalizationInverse B S hS X.1 A.1).obj (Over.mk a)
  obtain ⟨I₁, V₁, q₁, hcov₁, hpres₁⟩ := (h A.1 A.2).locally_hasGlobalPresentation Va
  have hpush := (SmallEtale.coverPreserving_smallEtalePostcomp B S hS f hf).cover_preserve hcov₁
  have hle : Sieve.functorPushforward (ringedSitePostcomp B S hS f hf)
      (Sieve.ofArrows V₁ q₁) ≤
      Sieve.ofObjects (fun z : {Z : (smallEtaleRingedSite B S hS X.1 X.2).C //
        (M.over Z).HasGlobalPresentation} => z.1)
        ((ringedSitePostcomp B S hS f hf).obj Va) := by
    rintro T r ⟨Z₀, r₀, q, hr₀, rfl⟩
    obtain ⟨i, b, -⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hr₀
    exact ⟨⟨_, (hasGlobalPresentation_over_postcomp_iff B S hS f hf M (V₁ i)).1 (hpres₁ i)⟩,
      ⟨q ≫ (ringedSitePostcomp B S hS f hf).map b⟩⟩
  have hobj := (smallEtaleRingedSite B S hS X.1 X.2).J.superset_covering hle hpush
  have hα := (smallEtaleRingedSite B S hS X.1 X.2).J.pullback_stable
    ((Over.forget A.1).mapIso
      ((SmallEtale.chartLocalizationCounitIso B S hS X.1 A.1).app (Over.mk a))).inv hobj
  exact (smallEtaleRingedSite B S hS X.1 X.2).J.superset_covering (fun _ _ hb ↦ hb) hα

/-! ### The derived category -/

attribute [local instance] etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

/-- The restriction of `E` along an étale morphism `Y ⟶ X` lies in `D_QCoh(𝒪_Y)`. -/
def DerivedQuasicoherentPullback (f : Y ⟶ X) (hf : IsEtale B S hS f.hom)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) : Prop :=
  DerivedCategoryB.derivedCategoryB
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)))
    ((etaleModulePullback B S hS f hf).mapDerivedCategory.obj E)

/-- The restriction of `E` lies in `D_QCoh(𝒪_Y)` if and only if those of its cohomology sheaves are
quasi-coherent. -/
theorem derivedQuasicoherentPullback_iff (f : Y ⟶ X) (hf : IsEtale B S hS f.hom)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) :
    DerivedQuasicoherentPullback B S hS f hf E ↔
      ∀ n : ℤ, ((etaleModulePullback B S hS f hf).obj
        ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) n).obj
          E)).IsQuasicoherentOnSite :=
  ⟨fun h n ↦ SheafOfModules.IsQuasicoherentOnSite.of_iso
      ((Functor.mapDerivedCategoryHomologyIso (etaleModulePullback B S hS f hf) n).app E) (h n),
    fun h n ↦ SheafOfModules.IsQuasicoherentOnSite.of_iso
      ((Functor.mapDerivedCategoryHomologyIso (etaleModulePullback B S hS f hf) n).app E).symm
      (h n)⟩

end AlgebraicGeometry.Space

end
