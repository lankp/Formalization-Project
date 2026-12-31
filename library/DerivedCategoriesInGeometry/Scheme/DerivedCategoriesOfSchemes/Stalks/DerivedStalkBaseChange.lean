/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.DerivedStalkSpecialization
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.ProductWithGenerator.Defs
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.DerivedStalkExtension
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.ExtendClassComp
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.ProductWithGenerator

/-!
# Derived base change of the stalks at a generalization

Let `x` be a generalization of a point `v` of a scheme `W`, and let `ρ : 𝒪_{W,v} → R`,
`ρ' : 𝒪_{W,x} → K` and `R → K` be homomorphisms such that the square with the specialization
`𝒪_{W,v} → 𝒪_{W,x}` commutes.  For `F` in `D(𝒪_W)` with quasi-coherent cohomology,
`(F_v ⊗ᴸ R) ⊗ᴸ_R K` is `F_x ⊗ᴸ K`, since the stalk at `x` is a localization of the stalk at `v`.

## Main definitions

* `AlgebraicGeometry.Scheme.derivedStalkBaseChange`: the natural morphism.

## Main results

* `AlgebraicGeometry.Scheme.homologyMap_derivedStalkBaseChange_extendClass`: on cohomology it sends
  `(e ⊗ 1) ⊗ 1` to `e' ⊗ 1`, where `e'` is the specialization of `e`.
* `AlgebraicGeometry.Scheme.isIso_derivedStalkBaseChange_app`: it is an isomorphism for
  quasi-coherent cohomology.

## References

* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)

## Tags

derived category, stalk, specialization, base change
-/

public section

open CategoryTheory DerivedCategory RingTheory.TorProducts CochainComplex.DerivedExtensionScalars

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry.Scheme

variable {W : Scheme.{u}} {x v : W} (h : x ⤳ v) {R K : Type u} [CommRing R] [CommRing K]
  [Algebra R K] {ρ : W.presheaf.stalk v →+* R} {ρ' : W.presheaf.stalk x →+* K}
  (hρ : ρ'.comp (W.presheaf.stalkSpecializes h).hom = (algebraMap R K).comp ρ)

/-- The natural morphism `(F_v ⊗ᴸ R) ⊗ᴸ_R K → F_x ⊗ᴸ K`. -/
noncomputable def derivedStalkBaseChange :
    derivedStalkFunctor v ⋙ (totalDerivedExtensionScalars.{u, u, u} ρ).functor ⋙
        (totalDerivedExtensionScalars.{u, u, u} (algebraMap R K)).functor ⟶
      derivedStalkFunctor x ⋙ (totalDerivedExtensionScalars.{u, u, u} ρ').functor :=
  Functor.whiskerLeft (derivedStalkFunctor v) ((derivedExtensionScalarsCompIso rfl).inv ≫
      (derivedExtensionScalarsCompIso hρ.symm).hom) ≫
    Functor.whiskerRight (derivedStalkExtension h)
      (totalDerivedExtensionScalars.{u, u, u} ρ').functor

/-- The morphism sends `(e ⊗ 1) ⊗ 1` to `e' ⊗ 1`, where `e'` is the specialization of `e`. -/
theorem homologyMap_derivedStalkBaseChange_extendClass (F : DerivedCategory W.Modules) (n : ℤ)
    (e : (homologyFunctor (ModuleCat.{u} (W.presheaf.stalk v)) n).obj
      ((derivedStalkFunctor v).obj F)) :
    (homologyFunctor (ModuleCat.{u} K) n).map ((derivedStalkBaseChange h hρ).app F)
        (extendClass (algebraMap R K) _ n (extendClass ρ _ n e)) =
      extendClass ρ' _ n (derivedStalkSpecialization h F n e) := by
  let H := homologyFunctor (ModuleCat.{u} K) n
  let X := (derivedStalkFunctor v).obj F
  let ι := (derivedExtensionScalarsCompIso (rfl : (algebraMap R K).comp ρ = _)).app X
  let ι' := (derivedExtensionScalarsCompIso hρ.symm).app X
  have h₁ : H.map ι.inv (extendClass (algebraMap R K) _ n (extendClass ρ _ n e)) =
      extendClass ((algebraMap R K).comp ρ) X n e :=
    ((H.mapIso ι).toLinearEquiv.symm_apply_eq).mpr
      (homologyMap_derivedExtensionScalarsCompIso_extendClass rfl X n e).symm
  have h₂ : H.map ((derivedStalkBaseChange h hρ).app F) = H.map ι.inv ≫ H.map ι'.hom ≫
      H.map ((totalDerivedExtensionScalars.{u, u, u} ρ').functor.map
        ((derivedStalkExtension h).app F)) := by
    rw [← H.map_comp, ← H.map_comp]
    simp [derivedStalkBaseChange, ι, ι', X]
  refine congr($h₂ _).trans ((congrArg (fun z ↦ H.map _ (H.map ι'.hom z)) h₁).trans ?_)
  refine (congrArg (H.map _)
    (homologyMap_derivedExtensionScalarsCompIso_extendClass hρ.symm X n e)).trans ?_
  exact (extendClass_naturality ρ' _ n _).trans
    (congrArg _ (homologyMap_derivedStalkExtension_extendClass h F n e))

/-- **Derived base change of the stalks at a generalization** ([Stacks, Tag 06Z0]): if `F` has
quasi-coherent cohomology, then `(F_v ⊗ᴸ R) ⊗ᴸ_R K → F_x ⊗ᴸ K` is an isomorphism. -/
theorem isIso_derivedStalkBaseChange_app (F : DerivedCategory W.Modules)
    (hF : ∀ i, ((homologyFunctor W.Modules i).obj F).IsQuasicoherent) :
    IsIso ((derivedStalkBaseChange h hρ).app F) := by
  have := isIso_derivedStalkExtension_app h F hF
  exact inferInstanceAs (IsIso ((_ ≫ _) ≫ (totalDerivedExtensionScalars.{u, u, u} ρ').functor.map
    ((derivedStalkExtension h).app F)))

end AlgebraicGeometry.Scheme
