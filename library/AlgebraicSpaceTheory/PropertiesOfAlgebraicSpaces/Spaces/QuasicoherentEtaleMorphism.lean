/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentEtaleMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentEtaleChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtalePostcompSlice
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.MorphismsOfSchemes.Unramified.Fibers
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentSiteEquivalence

/-!
# Quasi-coherence and étale morphisms

## Main definitions

* `AlgebraicGeometry.Space.ringedSitePostcomp`: Composition with an étale morphism `f : Y ⟶ X`, on
  the small étale ringed sites.

## Main results

* `AlgebraicGeometry.Space.hasGlobalPresentation_over_postcomp_iff`: the restriction of `f^*M` to a
  chart of `Y` has a global presentation if and only if that of `M` to the chart of `X` has.
* `AlgebraicGeometry.Space.exists_surjective_smallEtale_chart`: every algebraic space has a
  surjective étale chart.
* `AlgebraicGeometry.Space.isQuasicoherentOnSite_etaleModulePullback_iff`: a module is
  quasi-coherent if and only if its restriction along a surjective étale morphism is.

## References

* [Stacks Project, Tag 03M0](https://stacks.math.columbia.edu/tag/03M0)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- Composition with an étale morphism `f : Y ⟶ X`, on the small étale ringed sites. -/
abbrev ringedSitePostcomp (f : Y ⟶ X) (hf : IsEtale B S hS f.hom) :
    (smallEtaleRingedSite B S hS Y.1 Y.2).C ⥤ (smallEtaleRingedSite B S hS X.1 X.2).C :=
  smallEtalePostcomp B S hS f hf

/-- The restriction of `f^*M` to a chart of `Y` has a global presentation if and only if that of `M`
to the chart of `X` has. -/
theorem hasGlobalPresentation_over_postcomp_iff (f : Y ⟶ X) (hf : IsEtale B S hS f.hom)
    (M : Modules.{u, u} B S hS X.1 X.2)
    (V : (smallEtaleRingedSite B S hS Y.1 Y.2).C) :
    (((etaleModulePullback B S hS f hf).obj M).over V).HasGlobalPresentation ↔
      (M.over ((ringedSitePostcomp B S hS f hf).obj V)).HasGlobalPresentation := by
  let E : Over V ≌ Over ((ringedSitePostcomp B S hS f hf).obj V) :=
    SmallEtale.postcompOverEquivalence B S hS f hf V
  have : E.functor.IsContinuous ((smallEtaleRingedSite B S hS Y.1 Y.2).J.over V)
      ((smallEtaleRingedSite B S hS X.1 X.2).J.over ((ringedSitePostcomp B S hS f hf).obj V)) :=
    SmallEtale.isContinuous_overPostcomp B S hS f hf V
  have : E.inverse.IsContinuous
      ((smallEtaleRingedSite B S hS X.1 X.2).J.over ((ringedSitePostcomp B S hS f hf).obj V))
      ((smallEtaleRingedSite B S hS Y.1 Y.2).J.over V) :=
    SmallEtale.isContinuous_postcompOverInverse B S hS f hf V
  let φ : (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O).over V ⟶
      DCAG.SheafOfModules.reindexRing ((smallEtaleRingedSite B S hS Y.1 Y.2).J.over V) E
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).over
          ((ringedSitePostcomp B S hS f hf).obj V)) := 𝟙 _
  have e : (SheafOfModules.pushforward.{u} φ).obj
        (M.over ((ringedSitePostcomp B S hS f hf).obj V)) ≅
      ((etaleModulePullback B S hS f hf).obj M).over V :=
    (SheafOfModules.fullyFaithfulForget _).preimageIso
      (PresheafOfModules.isoMk (fun _ ↦ Iso.refl _) (by intro A A' a; ext x; rfl))
  exact ⟨fun h ↦ DCAG.SheafOfModules.hasGlobalPresentation_of_reindex E _ _ (.of_iso e.symm h),
    fun h ↦ .of_iso e (DCAG.SheafOfModules.hasGlobalPresentation_reindex E _ _ h)⟩

/-- A surjective chart of `Y` is a surjective chart of `X` if `Y ⟶ X` is surjective. -/
theorem isSurjective_smallEtalePostcomp_obj_hom (f : Y ⟶ X) (hf : IsEtale B S hS f.hom)
    (hsurj : IsSurjective B S hS f.hom) (V : SmallEtale B S hS Y.1)
    (hV : IsSurjective B S hS V.1.hom) :
    IsSurjective B S hS ((smallEtalePostcomp B S hS f hf).obj V).1.hom := by
  have h := hsurj.comp hV
  rwa [← pointsMap_comp] at h

/-- Every algebraic space has a surjective étale chart. -/
theorem exists_surjective_smallEtale_chart (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F) :
    ∃ V : SmallEtale B S hS F, IsSurjective B S hS V.1.hom := by
  obtain ⟨U, a, haS, haE⟩ := hF.exists_atlas
  exact ⟨⟨CostructuredArrow.mk a, haE⟩,
    (presheafSurjective_iff_isSurjective_yoneda B S hS F hF U a).1 haS⟩

/-- A module is quasi-coherent if its restriction along a surjective étale morphism is. -/
private theorem isQuasicoherentOnSite_of_etaleModulePullback (f : Y ⟶ X)
    (hf : IsEtale B S hS f.hom) (hsurj : IsSurjective B S hS f.hom)
    (M : Modules.{u, u} B S hS X.1 X.2)
    (hN : ((etaleModulePullback B S hS f hf).obj M).IsQuasicoherentOnSite) :
    M.IsQuasicoherentOnSite := by
  obtain ⟨V₀, hV₀⟩ := exists_surjective_smallEtale_chart B S hS Y.1 Y.2
  have hcovU₀ : (smallEtaleRingedSite B S hS X.1 X.2).J.CoversTop
      (fun _ : PUnit.{u + 2} ↦ (ringedSitePostcomp B S hS f hf).obj V₀) :=
    SmallEtale.coversTop_of_isSurjective B S hS X.1 X.2
      ((smallEtalePostcomp B S hS f hf).obj V₀)
      (isSurjective_smallEtalePostcomp_obj_hom B S hS f hf hsurj V₀ hV₀)
  refine (DCAG.SheafOfModules.isQuasicoherentOnSite_iff_exists_cover_hasGlobalPresentation
    M).2 ⟨{Z : (smallEtaleRingedSite B S hS X.1 X.2).C // (M.over Z).HasGlobalPresentation},
      fun z ↦ z.1, fun W ↦ ?_, fun z ↦ z.2⟩
  refine (smallEtaleRingedSite B S hS X.1 X.2).J.transitive (hcovU₀ W) _ fun W' g hg ↦ ?_
  obtain ⟨-, ⟨a⟩⟩ := (Sieve.mem_ofObjects_iff _ g).mp hg
  obtain ⟨I₁, W₁, g₁, hcov₁, hpres₁⟩ :=
    hN.locally_hasGlobalPresentation
      ((SmallEtale.postcompOverInverse B S hS f hf V₀).obj (Over.mk a)).left
  have hpush := (SmallEtale.coverPreserving_smallEtalePostcomp B S hS f hf).cover_preserve hcov₁
  have hle : Sieve.functorPushforward (ringedSitePostcomp B S hS f hf)
      (Sieve.ofArrows W₁ g₁) ≤
      Sieve.ofObjects (fun z : {Z : (smallEtaleRingedSite B S hS X.1 X.2).C //
        (M.over Z).HasGlobalPresentation} => z.1)
        ((ringedSitePostcomp B S hS f hf).obj
          ((SmallEtale.postcompOverInverse B S hS f hf V₀).obj (Over.mk a)).left) := by
    rintro T p ⟨Z₀, p₀, q, hp₀, rfl⟩
    obtain ⟨i, b, -⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hp₀
    exact ⟨⟨_, (hasGlobalPresentation_over_postcomp_iff B S hS f hf M (W₁ i)).1 (hpres₁ i)⟩,
      ⟨q ≫ (ringedSitePostcomp B S hS f hf).map b⟩⟩
  have hα := (smallEtaleRingedSite B S hS X.1 X.2).J.pullback_stable
    ((Over.forget ((smallEtalePostcomp B S hS f hf).obj V₀)).mapIso
      ((SmallEtale.postcompOverCounitIso B S hS f hf V₀).app (Over.mk a))).inv
    ((smallEtaleRingedSite B S hS X.1 X.2).J.superset_covering hle hpush)
  exact (smallEtaleRingedSite B S hS X.1 X.2).J.superset_covering (fun _ _ hb ↦ hb) hα

/-- A module is quasi-coherent if and only if its restriction along a surjective étale morphism is.
-/
@[stacks 03M0 "(1) iff (2)"]
theorem isQuasicoherentOnSite_etaleModulePullback_iff (f : Y ⟶ X) (hf : IsEtale B S hS f.hom)
    (hsurj : IsSurjective B S hS f.hom) (M : Modules.{u, u} B S hS X.1 X.2) :
    M.IsQuasicoherentOnSite ↔
      ((etaleModulePullback B S hS f hf).obj M).IsQuasicoherentOnSite := by
  refine ⟨fun hM ↦ ?_, isQuasicoherentOnSite_of_etaleModulePullback B S hS f hf hsurj M⟩
  refine ⟨fun V ↦ ?_⟩
  obtain ⟨I, Z, h, hcov, hpres⟩ :=
    hM.locally_hasGlobalPresentation ((ringedSitePostcomp B S hS f hf).obj V)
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
    exact SmallEtale.smallEtalePostcomp_cover_lift B S hS f hf V _ hcov
  · obtain ⟨j, b, -⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp A.2
    rw [hasGlobalPresentation_over_postcomp_iff B S hS f hf M A.1.left]
    exact DCAG.SheafOfModules.hasGlobalPresentation_overMap M b (hpres j)

end AlgebraicGeometry.Space

end
