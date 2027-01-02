/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.ProjectiveCorepresents
public import SchemeTheory.CohomologyOfSchemes.Duality.IdentityKernelBoxVanishing
public import SchemeTheory.CohomologyOfSchemes.ResolutionsAndBounds.ExternalTensorResolution
public import SchemeTheory.LimitsOfSchemes.VanishingLocal

/-!
# Morphisms from the structure sheaf over a field

Let `k` be a field. The structure sheaf is a projective object of the category of
`𝒪_{Spec k}`-modules, because `Spec k` has one point. Hence, for
`f : X ⟶ Spec k` and `K` in `D(𝒪_X)` with `H^i(Rf_* K)` quasi-coherent, `Hom(𝒪_X, K[i]) = 0`
implies `H^i(Rf_* K) = 0`.

## Main results

* `AlgebraicGeometry.projective_unit_of_subsingleton`: the structure sheaf of a scheme with exactly
  one point is projective.
* `AlgebraicGeometry.isZero_homology_derivedPushforward_of_subsingleton_hom`: the vanishing.
-/

public section

open AlgebraicGeometry.Scheme.Modules (derivedPushforward)
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

attribute [local instance 100000] HasDerivedCategory.standard

namespace AlgebraicGeometry

/-- The structure sheaf of a scheme with exactly one point is a projective module. -/
theorem projective_unit_of_subsingleton (X : Scheme.{u}) [Subsingleton X] [Nonempty X] :
    Projective (C := X.Modules) (SheafOfModules.unit X.ringCatSheaf) where
  factors {E Z} f e he := by
    let sec (M : X.Modules) : (SheafOfModules.unit X.ringCatSheaf ⟶ M) ≃ Γ(M, ⊤) :=
      (SheafOfModules.unitHomEquiv M).trans
        (DCAG.SheafOfModules.FiniteTypeKernel.sectionsEquivOfTerminal M isTerminalTop)
    obtain ⟨y, hy⟩ : ∃ y : Γ(E, ⊤), Scheme.Modules.Hom.app e ⊤ y = sec Z f := by
      obtain ⟨W, hW, hpW, y, hy⟩ := exists_app_eq_of_epi e he ⊤ (sec Z f)
        (Classical.arbitrary X) trivial
      obtain rfl : W = ⊤ := top_le_iff.1 fun x _ ↦ Subsingleton.elim (Classical.arbitrary X) x ▸ hpW
      refine ⟨y, hy.trans ?_⟩
      have : (homOfLE hW).op = 𝟙 (op (⊤ : X.Opens)) := Subsingleton.elim _ _
      rw [this]
      exact ConcreteCategory.congr_hom (CategoryTheory.Functor.map_id _ _) _
    refine ⟨(sec E).symm y, (sec Z).injective (Eq.trans ?_ hy)⟩
    exact congrArg (Scheme.Modules.Hom.app e ⊤) ((sec E).apply_symm_apply y)

variable {k : Type u} [Field k]

/-- Let `V` be in `D(𝒪_{Spec k})` with `H^i(V)` quasi-coherent. If `Hom(𝒪, V[i]) = 0`, then
`H^i(V) = 0`. -/
theorem isZero_homology_of_subsingleton_hom_spec_field
    (V : DerivedCategory (Spec (.of k)).Modules) (i : ℤ)
    (hV : ((DerivedCategory.homologyFunctor (Spec (.of k)).Modules i).obj V).IsQuasicoherent)
    (h : Subsingleton ((DerivedCategory.singleFunctor (Spec (.of k)).Modules 0).obj
      (SheafOfModules.unit (Spec (.of k)).ringCatSheaf) ⟶ V⟦i⟧)) :
    IsZero ((DerivedCategory.homologyFunctor (Spec (.of k)).Modules i).obj V) := by
  have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have : Nonempty (Spec (.of k)) := inferInstanceAs (Nonempty (PrimeSpectrum k))
  have := projective_unit_of_subsingleton (Spec (.of k))
  let e := ((DerivedCategory.homologyFunctor (Spec (.of k)).Modules 0).shiftIso i 0 i
    (by lia)).app V
  have h' := ((Equiv.ofBijective _ (DerivedCategory.bijective_homologyFromSingle_of_projective
    (C := (Spec (.of k)).Modules) (SheafOfModules.unit (Spec (.of k)).ringCatSheaf) (V⟦i⟧) 0)
    ).trans e.homToEquiv).subsingleton_congr.1 h
  refine DCAG.AlgebraicGeometry.TopDegreeBaseChange.isZero_of_isZero_sections_of_isAffine _ ?_
  rw [ModuleCat.isZero_iff_subsingleton]
  exact ((SheafOfModules.unitHomEquiv _).trans
    (DCAG.SheafOfModules.FiniteTypeKernel.sectionsEquivOfTerminal _
      isTerminalTop)).subsingleton_congr.1 h'

/-- Let `f : X ⟶ Spec k` be a morphism and `K` in `D(𝒪_X)` with `H^i(Rf_* K)` quasi-coherent. If
`Hom(𝒪_X, K[i]) = 0`, then `H^i(Rf_* K) = 0`. -/
theorem isZero_homology_derivedPushforward_of_subsingleton_hom {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (K : DerivedCategory X.Modules) (i : ℤ)
    (hK : ((DerivedCategory.homologyFunctor (Spec (.of k)).Modules i).obj
      ((derivedPushforward f).obj K)).IsQuasicoherent)
    (h : Subsingleton ((DerivedCategory.singleFunctor X.Modules 0).obj
      (SheafOfModules.unit X.ringCatSheaf) ⟶ K⟦i⟧)) :
    IsZero ((DerivedCategory.homologyFunctor (Spec (.of k)).Modules i).obj
      ((derivedPushforward f).obj K)) :=
  isZero_homology_of_subsingleton_hom_spec_field _ i hK
    ((DCAG.Duality.homSingleUnitPushforwardEquiv f K i).subsingleton_congr.1 h)

end AlgebraicGeometry
