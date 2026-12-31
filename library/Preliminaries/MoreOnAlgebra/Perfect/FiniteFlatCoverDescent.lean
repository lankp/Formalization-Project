/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Perfect/FiniteFlatCoverDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChange
public import Preliminaries.MoreOnAlgebra.Perfect.LargeUniverse
public import Preliminaries.MoreOnAlgebra.Perfect.Local

/-!
# Descent of perfectness along finite flat coverings

Let `f_i : A → A_i`, for `i` in a finite set, be ring maps such that `A → ∏ A_i` is faithfully flat.
A complex `K` of `A`-modules is perfect if every `K ⊗_A A_i` is: this descends from `B = ∏ A_i` to
`A`, and `A_i` is the localization of `B` away from the `i`-th idempotent.

## Main results

* `DCAG.Perfect.isPerfect_of_extendScalars_of_faithfullyFlat_pi`: the descent.

## References

* [Stacks Project, Tag 068T](https://stacks.math.columbia.edu/tag/068T)
* [Stacks Project, Tag 066Y](https://stacks.math.columbia.edu/tag/066Y)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Perfect

attribute [local instance] HasDerivedCategory.standard

/-- Extension of scalars along a flat ring map preserves complexes that represent perfect objects.
-/
private lemma isPerfect_Q_extendScalars_of_flat {S T : Type u} [CommRing S] [CommRing T]
    (σ : S →+* T) (hσ : σ.Flat) (Y : CochainComplex (ModuleCat.{u} S) ℤ)
    (hY : IsPerfect (DerivedCategory.Q.obj Y)) :
    IsPerfect (DerivedCategory.Q.obj (((ModuleCat.extendScalars.{u, u, u} σ).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj Y)) :=
  have := ModuleCat.extendScalars_preservesFiniteLimits_of_flat'.{u, u} σ hσ
  let F := ModuleCat.extendScalars.{u, u, u} σ
  isPerfect_of_iso (F.mapDerivedCategoryFactors.app Y).symm
    (isPerfect_derivedExtensionScalars_of_comparison.{u, u, u} σ F.mapDerivedCategory
      F.mapDerivedCategoryFactors.hom (fun _ _ _ _ ↦ inferInstance) _ hY)

/-- Termwise extension of scalars along two ring maps is extension of scalars along the composite.
-/
private def extendScalarsCompQIso {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    DerivedCategory.Q.obj (((ModuleCat.extendScalars.{u, u, u} (g.comp f)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K) ≅
      DerivedCategory.Q.obj (((ModuleCat.extendScalars.{u, u, u} g).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K)) :=
  DerivedCategory.Q.mapIso ((NatIso.mapHomologicalComplex
    (ModuleCat.extendScalarsComp.{u, u} f g) (ComplexShape.up ℤ)).app K)

private theorem isPerfect_of_extendScalars_of_faithfullyFlat_pi_aux {A : Type u} [CommRing A]
    {ι : Type u} {S : ι → Type u} [(i : ι) → CommRing (S i)] {f : ∀ i, A →+* S i}
    {e : ι → (j : ι) → S j} {i : ι} :
    let φ : A →+* ∀ i, S i := RingHom.pi f
    let _ : Algebra ((i : ι) → S i) (S i) := (Pi.evalRingHom S i).toAlgebra
    ∀ [IsLocalization.Away (e i) (S i)],
    let σ : Localization.Away (e i) ≃+* S i :=
      (IsLocalization.algEquiv (Submonoid.powers (e i)) _ (S i)).toRingEquiv
    (algebraMap (∀ j, S j) (Localization.Away (e i))).comp φ =
      σ.symm.toRingHom.comp (f i) := by
  intro φ _ _ σ
  classical
  ext r
  apply σ.injective
  change σ (algebraMap _ _ (φ r)) = σ (σ.symm (f i r))
  rw [RingEquiv.apply_symm_apply]
  exact (IsLocalization.algEquiv (Submonoid.powers (e i)) _ (S i)).commutes (φ r)

/-- Let `f_i : A → A_i`, for `i` in a finite set, be ring maps with `A → ∏ A_i` faithfully flat. If
`K ⊗_A A_i` is perfect for every `i`, then `K` is perfect. -/
theorem isPerfect_of_extendScalars_of_faithfullyFlat_pi {A : Type u} [CommRing A]
    {ι : Type u} [Finite ι] {S : ι → Type u} [∀ i, CommRing (S i)] (f : ∀ i, A →+* S i)
    (hφ : (RingHom.pi f).FaithfullyFlat)
    (K : CochainComplex (ModuleCat.{u} A) ℤ)
    (hK : ∀ i, IsPerfect (DerivedCategory.Q.obj
      (((ModuleCat.extendScalars.{u, u, u} (f i)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K))) :
    IsPerfect (DerivedCategory.Q.obj K) := by
  classical
  let φ : A →+* ∀ i, S i := RingHom.pi f
  refine isPerfect_of_faithfullyFlat_baseChange.{u, u, u} φ hφ K ?_
  let e (i : ι) : ∀ j, S j := Pi.single i 1
  refine isPerfect_of_localizationSpan.{u, u} e (Ideal.span_single_eq_top _) _ fun i ↦ ?_
  let := (Pi.evalRingHom S i).toAlgebra
  have : IsLocalization.Away (e i) (S i) := by
    refine IsLocalization.away_of_isIdempotentElem ?_ (RingHom.ker_evalRingHom _ _)
      (Function.surjective_eval _)
    simp [e, IsIdempotentElem, ← Pi.single_mul_left]
  let σ : Localization.Away (e i) ≃+* S i :=
    (IsLocalization.algEquiv (Submonoid.powers (e i)) _ (S i)).toRingEquiv
  have hσ : (algebraMap (∀ j, S j) (Localization.Away (e i))).comp φ =
      σ.symm.toRingHom.comp (f i) := isPerfect_of_extendScalars_of_faithfullyFlat_pi_aux
  have h2 := isPerfect_of_iso (extendScalarsCompQIso (f i) σ.symm.toRingHom K)
    (isPerfect_Q_extendScalars_of_flat σ.symm.toRingHom
      (RingHom.Flat.of_bijective σ.symm.bijective) _ (hK i))
  rw [← hσ] at h2
  have h3 := isPerfect_of_iso (extendScalarsCompQIso φ
    (algebraMap (∀ j, S j) (Localization.Away (e i))) K).symm h2
  let F := ModuleCat.extendScalars.{u, u, u}
    (algebraMap (∀ j, S j) (Localization.Away (e i)))
  have : PreservesFiniteLimits F :=
    ModuleCat.extendScalars_preservesFiniteLimits_of_flat'.{u, u} _
      (RingHom.flat_algebraMap_iff.mpr
        (IsLocalization.flat (Localization.Away (e i))
          (Submonoid.powers (e i))))
  exact isPerfect_of_iso (F.mapDerivedCategoryFactors.app _) h3

end DCAG.Perfect
