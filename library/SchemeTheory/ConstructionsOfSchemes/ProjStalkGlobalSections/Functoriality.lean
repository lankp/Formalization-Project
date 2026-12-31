/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjStalkGlobalSections/Functoriality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjSheafFunctoriality.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjStalkGlobalSections.GlobalSections

/-!
# Stalks and global sections of a map of associated sheaves

Let `S` be a nonnegatively graded ring and `φ : M →ₗ[S] N` a degree-preserving map of `ℤ`-graded
modules. On the stalk at a homogeneous prime the morphism `M̃ ⟶ Ñ` is the localization of `φ`, and
the map from elements of degree zero to global sections is natural in the module.

## Main results

* `associatedModuleSheafMap_stalk`: on stalks, identified with the degree-zero localizations, the
  morphism `M̃ ⟶ Ñ` is the localization of `φ`.
* `degreeZeroToGlobalSections_naturality`: the map from elements of degree zero to global sections
  is natural in the graded module.

## References

* [Stacks Project, Tag 01M7](https://stacks.math.columbia.edu/tag/01M7)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite TopCat DirectSum
open AlgebraicGeometry
open DCAG.GradedLocalization

namespace DCAG.AlgebraicGeometry.ProjStalkGlobalSections

universe u v w t t'

attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance_reducible] ProjectiveSpectrum.top
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose

variable {S : Type u} {M N : Type v} {σ : Type w} {τ : Type t} {υ : Type t'}
  [CommRing S] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  [SetLike σ S] [AddSubgroupClass σ S] (𝒮 : ℕ → σ) [GradedRing 𝒮]
  [SetLike τ M] [AddSubgroupClass τ M] (𝒨 : ℤ → τ) [Decomposition 𝒨]
  [SetLike.GradedSMul 𝒮 𝒨]
  [SetLike υ N] [AddSubgroupClass υ N] (𝒩 : ℤ → υ) [Decomposition 𝒩]
  [SetLike.GradedSMul 𝒮 𝒩]

omit [Decomposition 𝒨] [Decomposition 𝒩] in
/-- The value at a point of the image of a section under `M̃ ⟶ Ñ` is the image of its value under
the localization of `φ`. -/
theorem associatedModuleSheafMap_app_apply (φ : M →ₗ[S] N)
    (hφ : ∀ i (m : M), m ∈ 𝒨 i → φ m ∈ 𝒩 i) (U : Opens (ProjectiveSpectrum.top 𝒮))
    (s : (ProjectiveSpectrum.Proj.associatedModuleSheaf 𝒮 𝒨).val.obj (op U)) (x : U) :
    ((ProjSheafFunctoriality.associatedModuleSheafMap 𝒮 𝒨 𝒩 φ hφ).val.app (op U) s).1 x =
      LocalizedModule.map x.1.asHomogeneousIdeal.toIdeal.primeCompl φ (s.1 x) := rfl

omit [Decomposition 𝒨] [Decomposition 𝒩] in
/-- On stalks, identified with the degree-zero localizations, the morphism `M̃ ⟶ Ñ` is the
localization of `φ`. -/
theorem associatedModuleSheafMap_stalk (φ : M →ₗ[S] N)
    (hφ : ∀ i (m : M), m ∈ 𝒨 i → φ m ∈ 𝒩 i)
    (x : ProjectiveSpectrum.top 𝒮)
    (s : associatedModuleSheafStalk 𝒮 𝒨 x) :
    ((associatedModuleSheafStalkEquiv 𝒮 𝒩 x
      (CategoryTheory.Limits.colim.map
        (Functor.whiskerLeft (OpenNhds.inclusion x).op
          ((PresheafOfModules.toPresheaf _).map
            (ProjSheafFunctoriality.associatedModuleSheafMap 𝒮 𝒨 𝒩 φ hφ).val)) s) :
        degreeZeroModuleAt 𝒮 𝒩 x) : ProjectiveSpectrum.Proj.ModuleFiber (M := N) 𝒮 x) =
      LocalizedModule.map x.asHomogeneousIdeal.toIdeal.primeCompl φ
        (associatedModuleSheafStalkEquiv 𝒮 𝒨 x s : degreeZeroModuleAt 𝒮 𝒨 x) := by
  obtain ⟨U, hx, t, rfl⟩ := associatedModuleSheafStalk_exists_germ 𝒮 𝒨 x s
  refine Eq.trans (congrArg (fun z ↦ ((associatedModuleSheafStalkEquiv 𝒮 𝒩 x z :
    degreeZeroModuleAt 𝒮 𝒩 x) : ProjectiveSpectrum.Proj.ModuleFiber (M := N) 𝒮 x))
      (Limits.colimit.ι_map_apply (Functor.whiskerLeft (OpenNhds.inclusion x).op
        ((PresheafOfModules.toPresheaf _).map
          (ProjSheafFunctoriality.associatedModuleSheafMap 𝒮 𝒨 𝒩 φ hφ).val))
        (op (⟨U, hx⟩ : OpenNhds x)) t)) ?_
  exact (associatedModuleSheafStalkEquiv_germ 𝒮 𝒩 x U hx _).trans
    ((associatedModuleSheafMap_app_apply 𝒮 𝒨 𝒩 φ hφ U t ⟨x, hx⟩).trans
      (congrArg _ (associatedModuleSheafStalkEquiv_germ 𝒮 𝒨 x U hx t).symm))

omit [Decomposition 𝒨] [Decomposition 𝒩] in
/-- The map from elements of degree zero to global sections is natural in the graded module. -/
theorem degreeZeroToGlobalSections_naturality (φ : M →ₗ[S] N)
    (hφ : ∀ i (m : M), m ∈ 𝒨 i → φ m ∈ 𝒩 i) (m : 𝒨 0) :
    (ProjSheafFunctoriality.associatedModuleSheafMap 𝒮 𝒨 𝒩 φ hφ).val.app (op ⊤)
      (degreeZeroToGlobalSections 𝒮 𝒨 m) =
    degreeZeroToGlobalSections 𝒮 𝒩 ⟨φ m.1, hφ 0 m.1 m.2⟩ := by
  apply Subtype.ext
  funext x
  rw [associatedModuleSheafMap_app_apply, degreeZeroToGlobalSections_apply,
    degreeZeroToGlobalSections_apply, LocalizedModule.map_mk]

end DCAG.AlgebraicGeometry.ProjStalkGlobalSections
