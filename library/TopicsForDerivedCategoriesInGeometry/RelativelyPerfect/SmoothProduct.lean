/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Smooth
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Regular
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.QuasicoherentBound

/-!
# Smooth spaces over a field, and perfect complexes relative to a flat morphism

An algebraic space smooth over a scheme that is smooth over a field is regular, and so is a fibre
product of two such spaces.  A perfect complex on the quasi-compact source of a flat morphism is
relatively perfect over the target.

## Main results

* `DCAG.RelativelyPerfect.isRegularSpace_of_isSmoothHom_schemeSpace`: an algebraic space
  smooth over a scheme that is smooth over a field is regular.
* `DCAG.RelativelyPerfect.isRegularSpace_pullback_schemeSpace`: so is a fibre product of two
  such spaces.
* `DCAG.RelativelyPerfect.isRelativelyPerfect_of_isFlatHom_of_perf`: perfect complexes are
  perfect relative to a flat morphism.

## References

* [GL26] Remark 4.2 (`rmk:relative_perfects`), Example-Claim C.4 (`cmp:ex:unit`).
* [Stacks Project](https://stacks.math.columbia.edu), Tags 056S, 06M1, 0FDC.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.RelativelyPerfect

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **An algebraic space smooth over a scheme `P` that is smooth over a field is regular**
(AxiomMath's `AlgebraicGeometry.isRegular_of_smooth_over_field`, [Stacks, Tag 056S], on the charts
of a scheme atlas). -/
theorem isRegularSpace_of_isSmoothHom_schemeSpace {k : Type u} [Field k] {P : BigFppfOver B S hS}
    (p : (BigFppfOver.toScheme B S hS).obj P ⟶ Spec (.of k)) [Smooth p] {X : AlgebraicSpaces B S hS}
    (f : X ⟶ schemeSpace P) (hf : IsSmoothHom f) : IsRegularSpace X := by
  obtain ⟨U, a, hsurj, het⟩ := X.2.exists_atlas
  have : IsSmooth B S hS (yoneda.map (yoneda.preimage (a ≫ f.hom))) := by
    rw [yoneda.map_preimage]
    exact isSmooth_comp B S hS (isAlgebraicSpace_yoneda B S hS U) X.2
      (isAlgebraicSpace_yoneda B S hS P) a f.hom
      (isSmooth_of_isEtale B S hS X.2 ((isEtale_iff_presheaf_of_yoneda B S hS a).2 het)) hf
  have := (isSmooth_yoneda_map_iff B S hS _).1 this
  exact ⟨U, a, hsurj, het, isRegular_of_smooth_over_field
    ((BigFppfOver.toScheme B S hS).map (yoneda.preimage (a ≫ f.hom)) ≫ p)⟩

/-- **A fibre product `X ×_P Y` of algebraic spaces smooth over a scheme `P` that is smooth over a
field is regular.** -/
theorem isRegularSpace_pullback_schemeSpace {k : Type u} [Field k] {P : BigFppfOver B S hS}
    (p : (BigFppfOver.toScheme B S hS).obj P ⟶ Spec (.of k)) [Smooth p]
    {X Y : AlgebraicSpaces B S hS}
    {f : X ⟶ schemeSpace P} {g : Y ⟶ schemeSpace P} (hf : IsSmoothHom f) (hg : IsSmoothHom g) :
    IsRegularSpace (pullback f g) :=
  isRegularSpace_of_isSmoothHom_schemeSpace p (pullback.snd f g ≫ g)
    (isSmooth_comp B S hS (pullback f g).2 Y.2 (schemeSpace P).2 _ _
      (AlgebraicSpace.isSmoothHom_pullback_snd f g hf) hg)

/-- For a flat morphism `f : Y ⟶ X` and a quasi-coherent module `M` on `X`, the complex `Lf^*M` is a
quasi-coherent module placed in degree `0`. -/
theorem exists_iso_single_pull_of_isFlatHom {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsFlatHom f) {M : Space.Modules.{u, u} B S hS X.1 X.2} (hM : qcoh X M) :
    ∃ N : Space.Modules.{u, u} B S hS Y.1 Y.2, qcoh Y N ∧
      Nonempty ((pull f).obj ((DerivedCategory.singleFunctor _ 0).obj M) ≅
        (DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) 0).obj N) := by
  let S₀ := (DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) 0).obj M
  let E := (pull f).obj S₀
  have := modulePullback_additive f
  have hz (i : ℤ) (hi : IsZero ((DerivedCategory.homologyFunctor _ i).obj S₀)) :
      IsZero ((DerivedCategory.homologyFunctor _ i).obj E) :=
    ((modulePullback B S hS f).map_isZero hi).of_iso
      (AlgebraicSpace.homologyPullIsoOfIsFlat f hf i _)
  have h₁ : E.IsGE 0 := (E.isGE_iff 0).2 fun i hi ↦ hz i (S₀.isZero_of_isGE 0 i hi)
  have h₂ : E.IsLE 0 := (E.isLE_iff 0).2 fun i hi ↦ hz i (S₀.isZero_of_isLE 0 i hi)
  obtain ⟨N, ⟨i⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE E 0
  refine ⟨N, ?_, ⟨i⟩⟩
  have hE := (dbqc_pull_of_isFlat f hf (dbqc_singleFunctor_obj hM 0)).2 0
  exact SheafOfModules.IsQuasicoherentOnSite.of_iso
    ((DerivedCategory.homologyFunctor _ 0).mapIso i ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app N) hE

/-- **A perfect complex on `Y` is relatively perfect over `X`** for a flat morphism `f : Y ⟶ X` with
`Y` quasi-compact, by Remark 4.2 (3) of [GL26]: `K` has finite flat dimension, so the cohomology of
`K ⊗^L N` is bounded independently of the quasi-coherent module `N`, and `Lf^*M` is a quasi-coherent
module for a quasi-coherent module `M`, as `f` is flat. -/
theorem isRelativelyPerfect_of_isFlatHom_of_perf {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsFlatHom f) (hY : IsQuasiCompactSpace B S hS Y.1) {K : D B S hS Y} (hK : Perf Y K) :
    IsRelativelyPerfect f K := by
  have hKf := Perfectness.hasFiniteFlatDimension_of_perf hY hK
  let e := smallEtaleDerivedModulePullbackIdIso B S hS Y
  obtain ⟨a, b, h⟩ := (isRelativelyPerfect_iff_exists_bounds (𝟙 Y) hKf.dqc).1 <|
    isRelativelyPerfect_iff.2 ⟨hKf.dqc, fun A hA ↦
      Perfectness.dbqc_of_iso (((tensor Y).obj K).mapIso (e.app A).symm)
        (hKf.dbqc_tensorObj hA)⟩
  refine (isRelativelyPerfect_iff_exists_bounds f hKf.dqc).2 ⟨a, b, fun M hM j hj ↦ ?_⟩
  obtain ⟨N, hN, ⟨i⟩⟩ := exists_iso_single_pull_of_isFlatHom f hf hM
  exact (h N hN j hj).of_iso ((DerivedCategory.homologyFunctor _ j).mapIso
    (((tensor Y).obj K).mapIso (i ≪≫ (e.app _).symm)))

end DCAG.RelativelyPerfect
