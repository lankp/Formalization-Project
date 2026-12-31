/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.ThetaMultiplicativity
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Conservative.Flat
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCounit
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Functors
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperFlatSingleDegreeRankLocus
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedTorIndependentBaseChange
public import Preliminaries.DerivedCategories.DerivedCategory.SerreNatTransDevissage
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherence.EtaleLocal
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Bounded
import TriangulatedCategories.EquivalenceOn

/-!
# The counit `Lg^*Rg_* ⟶ 1` of a flat affine morphism

Let `g : Y' ⟶ Y` be a flat affine morphism of algebraic spaces.  Since `Lg^*` and, on `D_qc(Y')`,
`Rg_*` are exact for the standard `t`-structures, the counit `Lg^*Rg_*E ⟶ E` is an isomorphism for
every `E ∈ D_qc(Y')` as soon as `g^*g_*M ⟶ M` is one for every quasi-coherent `𝒪_{Y'}`-module `M`,
for instance when `g` is a localization of affine schemes.

## Main results

* `DCAG.AlgebraicSpace.isIso_pullPushAdj_counit_app_of_forall_isQuasicoherentOnSite`: the
  reduction to one quasi-coherent module.
* `DCAG.AlgebraicSpace.isIso_pullPushAdj_counit_app_of_isPullback`: that the counit is an
  isomorphism can be checked after a flat surjective base change.

## References

* [Lan26g], proof of Lemma 4.8
* [Stacks Project, Tag 08IR](https://stacks.math.columbia.edu/tag/08IR)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {Y' Y : AlgebraicSpaces B S hS} (g : Y' ⟶ Y)

/-- For a flat affine morphism `g` and a quasi-coherent module `M` at which the counit
`g^*g_*M ⟶ M` is an isomorphism, the counit `Lg^*Rg_*(M[-n]) ⟶ M[-n]` is an isomorphism for
every `n`. -/
theorem isIso_pullPushAdj_counit_app_singleFunctor (hfl : IsFlat B S hS g.hom)
    (haff : IsAffineHom B S hS g.hom) (M : Space.Modules.{u, u} B S hS Y'.1 Y'.2)
    (hM : M.IsQuasicoherentOnSite) (h : IsIso ((modulePullbackAdjunction B S hS g).counit.app M))
    (n : ℤ) :
    IsIso ((pullPushAdj g).counit.app ((DerivedCategory.singleFunctor _ n).obj M)) := by
  have h₀ := Equivalence.isIso_counit_app_shift (pullPushAdj g)
    (Y := (DerivedCategory.singleFunctor _ 0).obj M)
    (isIso_smallEtaleDerivedModuleAdjunction_counit_app_single g hfl haff M hM h) (-n)
  exact (NatTrans.isIso_app_iff_of_iso (pullPushAdj g).counit
    (((DerivedCategory.singleFunctors _).shiftIso (-n) n 0 (by lia)).app M)).1 h₀

/-- For a flat morphism `g`, the functor `Lg^*` carries a morphism of `D(𝒪_Y)` inducing an
isomorphism on `H^q` to one inducing an isomorphism on `H^q`. -/
theorem isIso_homologyFunctor_map_pull_map_of_isFlat (hfl : IsFlat B S hS g.hom)
    {K L : D B S hS Y} (φ : K ⟶ L) (q : ℤ)
    (hφ : IsIso ((DerivedCategory.homologyFunctor _ q).map φ)) :
    IsIso ((DerivedCategory.homologyFunctor _ q).map ((pull g).map φ)) := by
  let F := DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
    (X := smallEtaleRingedTopos B S hS Y') (Y := smallEtaleRingedTopos B S hS Y)
    (smallEtaleRingedToposHom B S hS g).toModulesHom
  let G : type_of% F := modulePullback B S hS g
  have : G.Additive := modulePullback_additive g
  have : PreservesFiniteLimits G :=
    preservesFiniteLimits_modulePullback_of_isFlat_hom B S hS g hfl
  have : G.IsLeftAdjoint := (modulePullbackAdjunction B S hS g).isLeftAdjoint
  have : PreservesFiniteColimits G := inferInstance
  let e : pull g ≅ G.mapDerivedCategory :=
    DCAG.Homology.leftDerivedIsoMapDerivedCategoryOfIso F G
      (smallEtaleDerivedModulePullback B S hS g)
      (smallEtaleDerivedModulePullbackComparison B S hS g)
      (pullbackModulesIsoModulePullback B S hS g)
  let e' : pull g ⋙ DerivedCategory.homologyFunctor _ q ≅
      DerivedCategory.homologyFunctor _ q ⋙ G :=
    Functor.isoWhiskerRight e _ ≪≫ G.mapDerivedCategoryHomologyIso q
  exact (NatIso.isIso_map_iff e' φ).2 (Functor.map_isIso G _)

/-- Let `g : Y' ⟶ Y` be a flat affine morphism of algebraic spaces such that `g^*g_*M ⟶ M` is an
isomorphism for every quasi-coherent `𝒪_{Y'}`-module `M`.  Then the counit `Lg^*Rg_*E ⟶ E` is an
isomorphism for every `E ∈ D_qc(Y')`, bounded or not.  The passage from modules to complexes is
AxiomMath's `DerivedCategory.isIso_app_of_derivedCategoryB`. -/
theorem isIso_pullPushAdj_counit_app_of_forall_isQuasicoherentOnSite
    (hfl : IsFlat B S hS g.hom) (haff : IsAffineHom B S hS g.hom)
    (hM : ∀ M : Space.Modules.{u, u} B S hS Y'.1 Y'.2, M.IsQuasicoherentOnSite →
      IsIso ((modulePullbackAdjunction B S hS g).counit.app M))
    (E : D B S hS Y') (hE : Dqc Y' E) : IsIso ((pullPushAdj g).counit.app E) := by
  have : ObjectProperty.IsClosedUnderIsomorphisms
      (C := SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y')) (qcoh Y') :=
    ⟨fun e h ↦ SheafOfModules.IsQuasicoherentOnSite.of_iso e h⟩
  have : (pull g).IsTriangulated := isTriangulated_smallEtaleDerivedModulePullback B S hS g
  have : ObjectProperty.ContainsZero
      (C := SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y')) (qcoh Y') :=
    inferInstanceAs (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (ringedToposStructureRingSheaf B S hS Y')).ContainsZero
  refine DerivedCategory.isIso_app_of_derivedCategoryB
    (A := SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y')) (qcoh Y')
    (pullPushAdj g).counit
    (fun Z hZ c hc ↦ ?_) (fun Z hZ c hc ↦ ?_) (fun _ _ _ h ↦ h) (fun _ _ _ h ↦ h)
    (fun M n h ↦ isIso_pullPushAdj_counit_app_singleFunctor g hfl haff M h (hM M h) n) E hE
  · have h := Perfectness.isLE_push_of_isAffineHom g haff hZ c hc
    rw [DerivedCategory.isLE_iff] at h ⊢
    exact fun i hi ↦ isZero_homology_pull_of_isFlat g hfl _ i (h i hi)
  · have h := Perfectness.isGE_push g Z c hc
    rw [DerivedCategory.isGE_iff] at h ⊢
    exact fun i hi ↦ isZero_homology_pull_of_isFlat g hfl _ i (h i hi)

/-- Let `g : Y' ⟶ Y` be a flat, quasi-compact and quasi-separated morphism of algebraic spaces and
`h : U' ⟶ U` its base change along `s : U ⟶ Y`, such that `s' : U' ⟶ Y'` is flat and surjective.  If
the counit `Lh^*Rh_* ⟶ 1` is an isomorphism on `D_qc(U')`, so is `Lg^*Rg_* ⟶ 1` on `D_qc(Y')`.

The pullback along `s'` of the counit of `g` is identified with the counit of `h` by the base change
morphism `Ls^*Rg_* ⟶ Rh_*Ls'^*` (AxiomMath's `DCAG.CategoryTheory.BaseChange.homEquiv_symm_map`,
the square of [GL26, Lemma 7.4 (2)]), which is an isomorphism by [Stacks, Tag 08IR]: the flat
morphism `g` is Tor independent of `s` (AxiomMath's `torIndependent_of_isFlat_left`). -/
theorem isIso_pullPushAdj_counit_app_of_isPullback {U U' Y Y' : AlgebraicSpaces B S hS}
    {g : Y' ⟶ Y} {s : U ⟶ Y} {h : U' ⟶ U} {s' : U' ⟶ Y'} (sq : IsPullback s' h g s)
    (hgqc : IsQuasiCompact B S hS g.hom) (hgqs : IsQuasiSeparated B S hS g.hom)
    (hgfl : IsFlat B S hS g.hom) (hsfl : IsFlat B S hS s'.hom) (hs : IsSurjective B S hS s'.hom)
    (hh : ∀ F : D B S hS U', Dqc U' F → IsIso ((pullPushAdj h).counit.app F))
    (E : D B S hS Y') (hE : Dqc Y' E) : IsIso ((pullPushAdj g).counit.app E) := by
  have hE' : Dqc U' ((pull s').obj E) :=
    derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS s' E hE
  let c₁ : pull s ⋙ pull h ≅ pull (h ≫ s) := smallEtaleDerivedModulePullbackCompIso B S hS h s
  let c₂ : pull g ⋙ pull s' ≅ pull (h ≫ s) := smallEtaleDerivedModulePullbackCompIso B S hS s' g ≪≫
    eqToIso (congrArg (fun f ↦ pull f) sq.w)
  have hβ : IsIso (DCAG.CategoryTheory.BaseChange.map (pullPushAdj g) (pullPushAdj h) c₁ c₂ E) :=
    isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent B S hS _ _ _ _ sq hgqc hgqs
      (torIndependent_of_isFlat_left g s hgfl) E hE
  have hε := hh _ hE'
  have key := DCAG.CategoryTheory.BaseChange.homEquiv_symm_map (pullPushAdj g) (pullPushAdj h)
    c₁ c₂ E
  rw [Adjunction.homEquiv_counit] at key
  have h₁ := IsIso.comp_isIso' (@Functor.map_isIso _ _ _ _ _ _ (pull h) _ hβ) hε
  rw [key, ← Category.assoc] at h₁
  have h₀ := IsIso.comp_isIso' (NatIso.hom_app_isIso c₁ ((push g).obj E))
    (NatIso.inv_app_isIso c₂ ((push g).obj E))
  have h₂ : IsIso ((pull s').map ((pullPushAdj g).counit.app E)) :=
    @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ h₀ h₁
  exact isIso_of_isIso_pull_map_of_isFlat_of_isSurjective s' hsfl hs _
    (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS g _
      (qcohDerived_derivedModulePushforward_obj B S hS g hgqc hgqs E hE)) hE h₂

end DCAG.AlgebraicSpace
