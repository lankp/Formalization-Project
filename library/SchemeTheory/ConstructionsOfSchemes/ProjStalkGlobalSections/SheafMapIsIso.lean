/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjStalkGlobalSections/SheafMapIsIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
public import SchemeTheory.ConstructionsOfSchemes.ProjStalkGlobalSections.EventuallyBijectiveStalk

/-!
# Maps of graded modules bijective in large degrees induce isomorphisms of sheaves

Let `S` be a nonnegatively graded ring and `φ : M →ₗ[S] N` a degree-preserving map of `ℤ`-graded
modules which is bijective in all sufficiently large degrees. The morphism `M̃ ⟶ Ñ` on `Proj(S)` is
an isomorphism.

## Main results

* `stalkMap_associatedModuleSheafMap_eval`: the value of the image of a germ under the stalk map of
  `M̃ ⟶ Ñ` is the image of its value under the localization of `φ`.
* `isIso_associatedModuleSheafMap_of_eventually_bijective`: if `φ` is bijective in all sufficiently
  large degrees, the morphism `M̃ ⟶ Ñ` is an isomorphism.

## References

* [Stacks Project, Tag 0BXK](https://stacks.math.columbia.edu/tag/0BXK)
* [Stacks Project, Tag 01M7](https://stacks.math.columbia.edu/tag/01M7)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite TopCat DirectSum
open AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.GradedLocalization
open DCAG.AlgebraicGeometry.ProjSheafFunctoriality

namespace DCAG.AlgebraicGeometry.ProjStalkGlobalSections

universe u w

attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top

variable {S M N : Type u} {σ : Type w}
  [CommRing S] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  [SetLike σ S] [AddSubgroupClass σ S] (𝒮 : ℕ → σ) [GradedRing 𝒮]
  {τ : Type*} [SetLike τ M] [AddSubgroupClass τ M] (𝒨 : ℤ → τ) [Decomposition 𝒨]
  [SetLike.GradedSMul 𝒮 𝒨]
  {υ : Type*} [SetLike υ N] [AddSubgroupClass υ N] (𝒩 : ℤ → υ) [Decomposition 𝒩]
  [SetLike.GradedSMul 𝒮 𝒩]

omit [Decomposition 𝒨] [Decomposition 𝒩] in
/-- The value of the image of a germ under the stalk map of `M̃ ⟶ Ñ` is the image of its value under
the localization of `φ`. -/
theorem stalkMap_associatedModuleSheafMap_eval (φ : M →ₗ[S] N)
    (hφ : ∀ i (m : M), m ∈ 𝒨 i → φ m ∈ 𝒩 i) (x : ProjectiveSpectrum.top 𝒮)
    (z : associatedModuleSheafStalk 𝒮 𝒨 x) :
    (associatedModuleSheafStalkEval 𝒮 𝒩 x
        ((AlgebraicGeometry.SheafOfModules.stalkMap _ x
          (associatedModuleSheafMap 𝒮 𝒨 𝒩 φ hφ)).hom z) :
        ProjectiveSpectrum.Proj.ModuleFiber (M := N) 𝒮 x) =
      LocalizedModule.map x.asHomogeneousIdeal.toIdeal.primeCompl φ
        (associatedModuleSheafStalkEval 𝒮 𝒨 x z :
          ProjectiveSpectrum.Proj.ModuleFiber (M := M) 𝒮 x) := by
  obtain ⟨U, hx, s, rfl⟩ := associatedModuleSheafStalk_exists_germ 𝒮 𝒨 x z
  have hstalk :
      (AlgebraicGeometry.SheafOfModules.stalkMap _ x
          (associatedModuleSheafMap 𝒮 𝒨 𝒩 φ hφ)).hom
        (associatedModuleSheafGerm 𝒮 𝒨 x U hx s) =
      associatedModuleSheafGerm 𝒮 𝒩 x U hx
        ((associatedModuleSheafMap 𝒮 𝒨 𝒩 φ hφ).val.app (op U) s) :=
    AlgebraicGeometry.SheafOfModules.stalkMap_germ _ x _ U hx s
  rw [hstalk, associatedModuleSheafStalkEval_germ, associatedModuleSheafStalkEval_germ]
  exact associatedModuleSheafMap_val_app_apply 𝒮 𝒨 𝒩 φ hφ U s ⟨x, hx⟩

/-- If `φ` is bijective in all sufficiently large degrees, the morphism `M̃ ⟶ Ñ` is an isomorphism.
-/
theorem isIso_associatedModuleSheafMap_of_eventually_bijective
    (φ : M →ₗ[S] N) (hφ : ∀ i (m : M), m ∈ 𝒨 i → φ m ∈ 𝒩 i) {N₀ : ℤ}
    (hinj : ∀ j : ℤ, N₀ ≤ j → ∀ m : M, m ∈ 𝒨 j → φ m = 0 → m = 0)
    (hsurj : ∀ j : ℤ, N₀ ≤ j → ∀ n : N, n ∈ 𝒩 j → ∃ m : M, m ∈ 𝒨 j ∧ φ m = n) :
    CategoryTheory.IsIso (associatedModuleSheafMap 𝒮 𝒨 𝒩 φ hφ) := by
  classical
  rw [AlgebraicGeometry.SheafOfModules.isIso_iff_bijective_stalkMap]
  intro x
  have hbij := bijOn_degreeZeroModuleAt_of_eventually_bijective 𝒮 𝒨 𝒩 φ hφ hinj hsurj x
  constructor
  · intro z₁ z₂ hz
    apply (associatedModuleSheafStalkEquiv 𝒮 𝒨 x).injective
    apply Subtype.ext
    have h1 := stalkMap_associatedModuleSheafMap_eval 𝒮 𝒨 𝒩 φ hφ x z₁
    have h2 := stalkMap_associatedModuleSheafMap_eval 𝒮 𝒨 𝒩 φ hφ x z₂
    rw [hz] at h1
    exact hbij.injOn (Subtype.mem _) (Subtype.mem _) (h1.symm.trans h2)
  · intro w
    obtain ⟨wM, hwM, hgw⟩ := hbij.surjOn (associatedModuleSheafStalkEval 𝒮 𝒩 x w).2
    obtain ⟨zM, hzM⟩ := (associatedModuleSheafStalkEquiv 𝒮 𝒨 x).surjective ⟨wM, hwM⟩
    refine ⟨zM, ?_⟩
    apply (associatedModuleSheafStalkEquiv 𝒮 𝒩 x).injective
    apply Subtype.ext
    change (associatedModuleSheafStalkEval 𝒮 𝒩 x
        ((AlgebraicGeometry.SheafOfModules.stalkMap _ x
          (associatedModuleSheafMap 𝒮 𝒨 𝒩 φ hφ)).hom zM) :
        ProjectiveSpectrum.Proj.ModuleFiber (M := N) 𝒮 x) =
      (associatedModuleSheafStalkEval 𝒮 𝒩 x w :
        ProjectiveSpectrum.Proj.ModuleFiber (M := N) 𝒮 x)
    rw [stalkMap_associatedModuleSheafMap_eval 𝒮 𝒨 𝒩 φ hφ x zM]
    have hzM' : (associatedModuleSheafStalkEval 𝒮 𝒨 x zM :
        ProjectiveSpectrum.Proj.ModuleFiber (M := M) 𝒮 x) = wM :=
      congrArg Subtype.val hzM
    rwa [hzM']

end DCAG.AlgebraicGeometry.ProjStalkGlobalSections

end
