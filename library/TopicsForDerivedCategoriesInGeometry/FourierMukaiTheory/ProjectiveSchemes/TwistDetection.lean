/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.QuasicoherentCohomology
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePushforwardQuasiCoherence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Coherator.QuasiCoherentDerivedPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePullbackComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.DeducingFullyFaithfulness.ResidueFieldSkyscraperPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Composition
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.DiagonalKernel
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingProjectionFormulaDerived
public import Preliminaries.CommutativeAlgebra.Etale.Basic.FirstProperties
public import Preliminaries.MoreOnAlgebra.KFlat.BaseChange
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Composition
public import Preliminaries.MoreOnAlgebra.ZariskiPair
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeAmple.TwistedPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.SingleKernel
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.DerivedTensorSymmetry
public import SchemeTheory.CohomologyOfSchemes.Duality.ExtensionZeroCoherent.DeligneSystemHom
public import SchemeTheory.MorphismsOfSchemes.RelativeAmpleAffineBase.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeAmpleBaseChange.Basic

/-!
# Fourier–Mukai transforms of high twists

Let `X` be proper and `Y` of finite type over a field `k`, let `ℒ` be an ample invertible
`𝒪_X`-module and `D` in `D^b_coh(X ×_k Y)`. For all large `l`, the transform `Φ_D(ℒ^l)` has
cohomology in exactly the degrees in which `D` has.

## Main results

* `AlgebraicGeometry.nonempty_fourierMukai_tensorPowModule_iso`: `Φ_D(ℒ^l)` is
  `Rpr_{2,*}(D ⊗^L (pr_1^*ℒ)^l)`.
* `AlgebraicGeometry.exists_isZero_homology_fourierMukai_tensorPowModule_iff`: for all large `l`
  and all `i`, `H^i(Φ_D(ℒ^l)) = 0` if and only if `H^i(D) = 0`.

## References

* [Bal09, Lemma 6.5]
-/

public section

open CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction
open DCAG.DerivedTensor.RingedSite
open DCAG.Ample

universe u

attribute [local instance 100000] HasDerivedCategory.standard

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
  (L : X.Modules) [IsInvertibleModule X L]

/-- `Φ_D(ℒ^l) ≅ Rpr_{2,*}(D ⊗^L (pr_1^*ℒ)^l)` for `X` and `Y` over a field. -/
theorem nonempty_fourierMukai_tensorPowModule_iso (D : DerivedCategory (pullback f g).Modules)
    (l : ℕ) :
    Nonempty ((fourierMukai f g D).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj (tensorPowModule X L l)) ≅
      twistedPushforward (pullback.snd f g)
        ((modulePullback (pullback.fst f g).toLRSHom.toShHom).obj L) l D) := by
  have : Flat (pullback.fst f g) := inferInstance
  have hflat : AlgebraicGeometry.IsFlat (fourierMukaiFst f g) := fun x ↦ Flat.stalkMap _ x
  let e₁ : (fourierMukaiPullback f g).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj (tensorPowModule X L l)) ≅
      (DerivedCategory.singleFunctor (pullback f g).Modules 0).obj (tensorPowModule (pullback f g)
        ((modulePullback (pullback.fst f g).toLRSHom.toShHom).obj L) l) :=
    (fourierMukaiPullbackSingleIso f g hflat).app (tensorPowModule X L l) ≪≫
      (DerivedCategory.singleFunctor (pullback f g).Modules 0).mapIso
        (DCAG.RelativeVeryAmple.pullbackTensorPowModuleIso (pullback.fst f g) L l)
  exact ⟨(fourierMukaiPushforward f g).mapIso ((fourierMukaiTensor f g D).mapIso e₁ ≪≫
    derivedTensorSymmIso (pullback f g).toRingedSpace.sheaf _ D) ≪≫
      (twistedPushforwardIso (pullback.snd f g) _ l D).symm⟩

/-- **[Bal09, Lemma 6.5] for the second projection of a product.** Let `X` be proper and `Y` of
finite type over a field `k`, `ℒ` an ample invertible `𝒪_X`-module and `D` in `D^b_coh(X ×_k Y)`.
There is an `N` such that, for all `l ≥ N` and all `i`, `H^i(Φ_D(ℒ^l)) = 0` if and only if
`H^i(D) = 0`. -/
theorem exists_isZero_homology_fourierMukai_tensorPowModule_iff [IsProper f]
    [LocallyOfFiniteType g] [QuasiCompact g] (hL : IsAmple X L)
    (D : DerivedCategory (pullback f g).Modules) (hD : boundedCoherentDerived (pullback f g) D) :
    ∃ N : ℕ, ∀ l : ℕ, N ≤ l → ∀ i : ℤ,
      (IsZero ((DerivedCategory.homologyFunctor Y.Modules i).obj ((fourierMukai f g D).obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj (tensorPowModule X L l)))) ↔
        IsZero ((DerivedCategory.homologyFunctor (pullback f g).Modules i).obj D)) := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian g
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace g
  have : IsNoetherian Y := ⟨⟩
  have hL' := DCAG.RelativeAmpleBaseChange.isRelativelyAmple_modulePullback_of_isAffine f g L
    ((DCAG.RelativeAmpleAffineBase.isRelativelyAmple_iff_isAmple f L).2 hL)
  obtain ⟨⟨⟨a, ha⟩, hb⟩, hc⟩ := hD
  obtain ⟨N, hN⟩ := exists_isZero_homology_twistedPushforward_iff (pullback.snd f g)
    ((modulePullback (pullback.fst f g).toLRSHom.toShHom).obj L) hL' D ⟨hb, hc⟩ a
  refine ⟨N, fun l hl i ↦ ?_⟩
  obtain ⟨e⟩ := nonempty_fourierMukai_tensorPowModule_iso f g L D l
  have e' := (DerivedCategory.homologyFunctor Y.Modules i).mapIso e
  rw [e'.isZero_iff]
  rcases le_or_gt a i with hi | hi
  · exact hN l hl i hi
  · have h := isGE_twistedPushforward (pullback.snd f g)
      ((modulePullback (pullback.fst f g).toLRSHom.toShHom).obj L) l D a
      ((DerivedCategory.isGE_iff D a).2 ha)
    exact iff_of_true (DerivedCategory.isZero_of_isGE _ a i hi) (ha i hi)

end AlgebraicGeometry
