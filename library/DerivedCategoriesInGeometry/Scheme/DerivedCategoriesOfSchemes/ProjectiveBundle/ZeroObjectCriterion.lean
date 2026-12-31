/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.InvertibleComplexes
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveBundle.LocalImmersion
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveBundle.TwistGeneration
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveBundle.RankTwoDirectImage
import Preliminaries.Categories.Monoidal.InversePairs
import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic

/-!
# Zero objects on the projective bundle of a quotient of a module of rank two

On the projective bundle of a quotient of a finite locally free module of rank two, the direct
images of $K$ and $K(1)$ detect whether a complex $K$ is zero.

## Main results

* `DCAG.Duality.isZero_of_pushforward_twist`
-/

public noncomputable section

open DCAG CategoryTheory Limits AlgebraicGeometry MonoidalCategory

universe u

namespace DCAG.Duality

open DCAG.RelativeProj DCAG.SymGraded DerivedPushforward
open DCAG.AlgebraicGeometry.ReflexiveModules DCAG.AlgebraicGeometry.ProjPolyChart

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
attribute [local instance] schemeModulesMonoidal schemeModulesSymmetric MvPolynomial.gradedAlgebra

local notation "Rp" => DerivedPushforward.qcqsRestrictedDerivedPushforward

variable {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]

/-- The pullbacks of $\mathcal{O}(1)$ and $\mathcal{O}(-1)$ along a morphism to a projective space
are inverse to each other. -/
private def pullbackTwistTensorIso {Y : Scheme.{u}} {A : Type u} [CommRing A]
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading A 1)) :
    (Scheme.Modules.pullback i).obj
      (AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf (polyGrading A 1) 1) ⊗
        DerivedPushforward.restrictedTwistFamily i 1 ≅ 𝟙_ _ :=
  β_ _ _ ≪≫ (AlgebraicGeometry.pullbackTensorIso i _ _).symm ≪≫ (Scheme.Modules.pullback i).mapIso
    (twistingSheafNegOneTensorIso A 1) ≪≫ AlgebraicGeometry.pullbackTensorUnitIso i

/-- Let $Q$ be a quotient of a finite locally free module of rank two and
$\rho \colon \mathbf{P}(Q) \to X$ its projective bundle.  A complex $K$ with quasi-coherent
cohomology is zero, if $\mathbf{R}\rho_*K$ and $\mathbf{R}\rho_*(K \otimes \mathcal{O}(1))$ are. -/
theorem isZero_of_pushforward_twist {G Q : X.Modules} [G.IsQuasicoherent] [Q.IsQuasicoherent]
    (hG : Scheme.Modules.IsFiniteLocallyFreeOfRank G 2) (u : G ⟶ Q) [Epi u]
    [QuasiCompact (projectiveBundleToBase X Q)] [QuasiSeparated (projectiveBundleToBase X Q)]
    (K : quasiCoherentDerivedCategory (projectiveBundle X Q))
    (h : IsZero ((Rp (projectiveBundleToBase X Q)).obj K))
    (h' : IsZero ((Rp (projectiveBundleToBase X Q)).obj
      (K ⊗ lineSingle _ (isInvertible_tautologicalDatumTwist Q)))) : IsZero K := by
  have hG' : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} G (1 + 1) :=
    (Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ _).mp hG
  have hL := isInvertible_tautologicalDatumTwist Q
  obtain ⟨e⟩ := nonempty_dual_tensor _ hL
  obtain ⟨e'⟩ := nonempty_dual_lineSingle_tensor _ hL
  obtain ⟨P, -, -⟩ := exists_exactPairing_isIso e'
  refine isZero_of_isZero_pushforward_of_isImmersion (projectiveBundleToBase X Q)
    (N := lineSingle _ (DCAG.Chow.isInvertible_dualSheaf _ (hL := hL))) (N' := lineSingle _ hL)
      (fun x ↦ ?_) K h h'
  obtain ⟨U, hx, hU, A, _, i, hi, ⟨k⟩⟩ := exists_isImmersion_restrict 1 u x
  refine ⟨U, hx, hU, A, inferInstance, i, hi, ?_⟩
  have hT := isInvertible_pullback_obj (projectiveBundleToBase X Q ⁻¹ᵁ U).ι _
    (DCAG.Chow.isInvertible_dualSheaf _ (hL := hL))
  obtain ⟨a⟩ := nonempty_lineSingle_pullback (projectiveBundleToBase X Q ⁻¹ᵁ U).ι
    (DCAG.Chow.isInvertible_dualSheaf _ (hL := hL)) hT (Iso.refl _)
  have : SheafOfModules.IsInvertible (projectiveBundleToBase X Q ⁻¹ᵁ U).toScheme.sheaf.obj
    (projectiveBundleToBase X Q ⁻¹ᵁ U).toScheme.ringCatSheaf.property
    ((Scheme.Modules.pullback (projectiveBundleToBase X Q ⁻¹ᵁ U).ι).obj
      (dualSheaf (tautologicalDatumTwist Q))) := hT
  have := isQuasicoherent_of_isInvertible ((Scheme.Modules.pullback
    (projectiveBundleToBase X Q ⁻¹ᵁ U).ι).obj (dualSheaf (tautologicalDatumTwist Q)))
  have k₂ : (Scheme.Modules.pullback i).obj
      (AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf (polyGrading A 1) 1) ⊗
      (Scheme.Modules.pullback (projectiveBundleToBase X Q ⁻¹ᵁ U).ι).obj
        (dualSheaf (tautologicalDatumTwist Q)) ≅ 𝟙_ _ := whiskerRightIso k _ ≪≫
    (AlgebraicGeometry.pullbackTensorIso _ _ _).symm ≪≫ (Scheme.Modules.pullback _).mapIso
      (β_ _ _ ≪≫ e) ≪≫ AlgebraicGeometry.pullbackTensorUnitIso _
  obtain ⟨b⟩ := nonempty_iso_of_tensor_iso (pullbackTwistTensorIso i) k₂
  exact ⟨quasiCoherentSingleIso b ≪≫ a.symm⟩

end DCAG.Duality
