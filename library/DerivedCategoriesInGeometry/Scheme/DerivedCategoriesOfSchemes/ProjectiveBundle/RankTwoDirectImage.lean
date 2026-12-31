/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ModuleDirectImage
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentModules
public import Preliminaries.SheavesOnSpaces.PullbackTensor.StalkFormula
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.TautologicalDatumExists
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleTwists.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistUnit.Basic
public import SchemeTheory.Divisors.InvertibleMorphismDivisor
public import SchemeTheory.Divisors.ProjectiveBundle.TautologicalRankTwo

/-!
# The direct images of the twists on a projective bundle of rank two

Let $G$ be a finite locally free module of rank two on a scheme $S$ and
$\pi \colon \mathbf{P}(G) \to S$ its projective bundle.  By the cohomology of projective bundles
([Stacks, Tag 01XX]) $\mathbf{R}\pi_*\mathcal{O} = \mathcal{O}_S$,
$\mathbf{R}\pi_*\mathcal{O}(-1) = 0$ and
$\mathbf{R}\pi_*\mathcal{O}(-2) = (\det G)^\vee[-1]$.

## Main definitions

* `AlgebraicGeometry.tautologicalTwist`: the twist $\mathcal{O}(n)$ of the projective bundle of a
  quasi-coherent module.

## Main results

* `DCAG.Duality.nonempty_pushforward_tautologicalTwist_zero_iso`,
  `DCAG.Duality.isZero_pushforward_tautologicalTwist_neg_one`,
  `DCAG.Duality.nonempty_pushforward_tautologicalTwist_neg_two_iso`: the three direct images.

## Implementation notes

AxiomMath's `DCAG.SymGraded.bundleTwist` is the same twist, carried over by an isomorphism of the
two constructions of the projective bundle that is chosen from an existence statement. Here the
isomorphism is the one of `DCAG.RelativeProj.tautologicalDatumTwist`, so that the twist in degree
one is that module. By
`AlgebraicGeometry.exists_iso_nonempty_tautologicalTwist_iso_pullback_bundleTwist` the two differ by
an automorphism of the projective bundle over the base.

## References

* [Stacks Project, Tag 01XX](https://stacks.math.columbia.edu/tag/01XX)
-/

@[expose] public noncomputable section

open DCAG CategoryTheory Limits AlgebraicGeometry MonoidalCategory

universe u

namespace AlgebraicGeometry

attribute [local instance] schemeModulesMonoidal schemeModulesSymmetric

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- The pullback of a tensor product of modules is the tensor product of the pullbacks:
`DCAG.RingedSpace.pullbackTensorIsoApp` for the monoidal structure on the modules of a scheme. -/
def pullbackTensorIso (A B : X.Modules) : (Scheme.Modules.pullback f).obj (A ⊗ B) ≅
    (Scheme.Modules.pullback f).obj A ⊗ (Scheme.Modules.pullback f).obj B :=
  DCAG.RingedSpace.pullbackTensorIsoApp f.toLRSHom.toShHom A B

/-- The pullback of the structure sheaf is the structure sheaf. -/
def pullbackTensorUnitIso : (Scheme.Modules.pullback f).obj (𝟙_ X.Modules) ≅ 𝟙_ Y.Modules :=
  DCAG.PullbackAlgebra.pullbackUnitIso f.toLRSHom.toShHom

open DCAG.RelativeProj DCAG.ProjectiveBundleSplitting DCAG.SymGraded
open DCAG.AlgebraicGeometry.ProjectiveBundleCohomology (twistMul isIso_twistMul)

variable (G : X.Modules) [G.IsQuasicoherent]

/-- The twist $\mathcal{O}(n)$ of the projective bundle of a quasi-coherent module, as a module on
`DCAG.RelativeProj.projectiveBundle`. -/
def tautologicalTwist (n : ℤ) : (projectiveBundle X G).Modules :=
  (Scheme.Modules.pullback (bundlePresentationIso G).inv).obj
    ((projectiveBundleTwistData G (isQuasicoherentPieces_of_isQuasicoherent G)).algebra.piece n)

/-- The twists of AxiomMath's `DCAG.SymGraded.bundleTwist` are these ones up to an automorphism of
the projective bundle over the base, the same for all degrees. -/
theorem exists_iso_nonempty_tautologicalTwist_iso_pullback_bundleTwist :
    ∃ c : projectiveBundle X G ≅ projectiveBundle X G,
      c.hom ≫ projectiveBundleToBase X G = projectiveBundleToBase X G ∧
      ∀ n : ℤ, Nonempty (tautologicalTwist G n ≅ (Scheme.Modules.pullback c.hom).obj
        (DCAG.SymGraded.bundleTwist G (isQuasicoherentPieces_of_isQuasicoherent G) n)) := by
  let b : (symGradedBundle G).scheme ≅ projectiveBundle X G :=
    DCAG.SymGraded.bundleComparison G (isQuasicoherentPieces_of_isQuasicoherent G)
  have hb : b.hom ≫ projectiveBundleToBase X G = (symGradedBundle G).toBase :=
    DCAG.SymGraded.bundleComparison_hom_comp_toBase G _
  refine ⟨(bundlePresentationIso G).symm ≪≫ b, ?_, fun n ↦ ⟨?_⟩⟩
  · rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, hb, bundlePresentationIso_inv_comp_toBase]
  · exact (Scheme.Modules.pullbackCongr (by simp)).app _ ≪≫
      ((Scheme.Modules.pullbackComp ((bundlePresentationIso G).symm ≪≫ b).hom b.inv).app _).symm

/-- The twist $\mathcal{O}(1)$ is the universal quotient. -/
theorem tautologicalTwist_one : tautologicalTwist G 1 = tautologicalDatumTwist G := rfl

/-- The twist $\mathcal{O}(0)$ is the structure sheaf. -/
def tautologicalTwistZeroIso : tautologicalTwist G 0 ≅ 𝟙_ _ :=
  (Scheme.Modules.pullback (bundlePresentationIso G).inv).mapIso
    (DCAG.AlgebraicGeometry.RelativeProjTwistUnit.pieceZeroIsoUnit _) ≪≫ pullbackTensorUnitIso _

/-- The product of two twists is the twist by the sum. -/
def tautologicalTwistMulIso (m n k : ℤ) (h : m + n = k) :
    tautologicalTwist G m ⊗ tautologicalTwist G n ≅ tautologicalTwist G k :=
  (pullbackTensorIso _ _ _).symm ≪≫
    (Scheme.Modules.pullback (bundlePresentationIso G).inv).mapIso
      (@asIso _ _ _ _ (twistMul
        (projectiveBundleTwistData G (isQuasicoherentPieces_of_isQuasicoherent G)) m n)
        (isIso_twistMul _ (isGeneratedInDegreeOne_schemeSheafGradedAlgebra G) m n)) ≪≫
    eqToIso (by rw [h]; rfl)

/-- The twists are invertible. -/
instance isInvertible_tautologicalTwist (n : ℤ) :
    SheafOfModules.IsInvertible (projectiveBundle X G).sheaf.obj
      (projectiveBundle X G).ringCatSheaf.property (tautologicalTwist G n) :=
  isInvertible_pullback_obj _ _
    (DCAG.AlgebraicGeometry.ProjectiveBundleCohomology.isInvertible_piece G _ _ n)

/-- The twists are quasi-coherent. -/
instance isQuasicoherent_tautologicalTwist (n : ℤ) : (tautologicalTwist G n).IsQuasicoherent :=
  isQuasicoherent_of_isInvertible _

end AlgebraicGeometry

namespace DCAG.Duality

open DCAG.RelativeProj DCAG.SymGraded
open DCAG.AlgebraicGeometry.ProjectiveBundleCohomology (bundle bundlePushforward zeroIso
  isZero_rightDerivedPlus_zero_of_neg isZero_topRow_of_le
  isZero_rightDerivedPlus_pushforward_twist_of_ne)
open DCAG.AlgebraicGeometry.RelativeProjTwists

section DirectImages

variable {S : Scheme.{u}} (E : S.Modules) [E.IsQuasicoherent]
  (hqc : DCAG.SymGraded.IsQuasicoherentPieces E)
  (D : TwistData (DCAG.SymGraded.schemeSheafGradedAlgebra E hqc))
  (hfree : Scheme.Modules.IsFiniteLocallyFreeOfRank E 2)
include hfree

attribute [local instance 10000] HasDerivedCategory.standard in
/-- All direct images of $\mathcal{O}(-1)$ vanish, for a bundle of rank two. -/
private theorem isZero_rightDerived_negTwist_one (k : ℕ) :
    IsZero (((bundlePushforward E hqc).rightDerived k).obj (D.algebra.piece (-1))) := by
  refine IsZero.of_iso ?_
    ((DCAG.DerivedIndexing.rightDerivedIso (bundlePushforward E hqc) k).app _)
  by_cases h₀ : k = 0
  · subst h₀
    exact isZero_rightDerivedPlus_zero_of_neg E hqc D one_pos hfree (by lia)
  · by_cases h₁ : k = 1
    · subst h₁
      exact (isZero_topRow_of_le E hqc D le_rfl hfree (d := -1) (by lia)).1
    · exact isZero_rightDerivedPlus_pushforward_twist_of_ne E hqc 1 hfree D _ k (by lia) (by lia)

attribute [local instance 10000] HasDerivedCategory.standard in
/-- Only the first direct image of $\mathcal{O}(-2)$ is not zero, for a bundle of rank two. -/
private theorem isZero_rightDerived_negTwist_two (k : ℕ) (hk : k ≠ 1) :
    IsZero (((bundlePushforward E hqc).rightDerived k).obj (D.algebra.piece (-2))) := by
  refine IsZero.of_iso ?_
    ((DCAG.DerivedIndexing.rightDerivedIso (bundlePushforward E hqc) k).app _)
  by_cases h₀ : k = 0
  · subst h₀
    exact isZero_rightDerivedPlus_zero_of_neg E hqc D one_pos hfree (by lia)
  · exact isZero_rightDerivedPlus_pushforward_twist_of_ne E hqc 1 hfree D _ k (by lia) (by lia)

attribute [local instance 10000] HasDerivedCategory.standard in
/-- The higher direct images of the structure sheaf vanish, for a bundle of rank two. -/
private theorem isZero_rightDerived_piece_zero (k : ℕ) (hk : k ≠ 0) :
    IsZero (((bundlePushforward E hqc).rightDerived k).obj (D.algebra.piece 0)) := by
  refine IsZero.of_iso ?_
    ((DCAG.DerivedIndexing.rightDerivedIso (bundlePushforward E hqc) k).app _)
  by_cases h₁ : k = 1
  · subst h₁
    exact (isZero_topRow_of_le E hqc D le_rfl hfree (d := 0) (by lia)).1
  · exact isZero_rightDerivedPlus_pushforward_twist_of_ne E hqc 1 hfree D _ k (by lia) (by lia)

attribute [local instance 10000] HasDerivedCategory.standard in
/-- The direct image of the structure sheaf is the structure sheaf, for a bundle of rank two. -/
private def rightDerivedPieceZeroIso :
    ((bundlePushforward E hqc).rightDerived 0).obj (D.algebra.piece 0) ≅
      SheafOfModules.unit S.ringCatSheaf :=
  (DCAG.DerivedIndexing.rightDerivedIso (bundlePushforward E hqc) 0).app _ ≪≫
    zeroIso E hqc D (n := 1) (by lia) hfree 0 ≪≫ DCAG.SymGraded.pieceZeroIso E

end DirectImages

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

local notation "Rp" => DerivedPushforward.qcqsRestrictedDerivedPushforward

section Bundle

variable {S : Scheme.{u}} [CompactSpace S] (G : S.Modules) [G.IsQuasicoherent]
  (hG : Scheme.Modules.IsFiniteLocallyFreeOfRank G 2)
  [QuasiCompact (projectiveBundleToBase S G)] [QuasiSeparated (projectiveBundleToBase S G)]

include hG

/-- For a bundle of rank two the derived direct image of $\mathcal{O}(-1)$ vanishes. -/
theorem isZero_pushforward_tautologicalTwist_neg_one :
    IsZero ((Rp (projectiveBundleToBase S G)).obj
      (singleQuasiCoherentDegreeZero (tautologicalTwist G (-1)))) := by
  obtain ⟨e⟩ := nonempty_derivedPushforward_pullback_iso (bundlePresentationIso G).inv
    (projectiveBundleToBase S G) (symGradedBundle G).toBase
    (bundlePresentationIso_inv_comp_toBase G)
    ((projectiveBundleTwistData G
      (isQuasicoherentPieces_of_isQuasicoherent G)).algebra.piece (-1))
  refine IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) _ (IsZero.of_iso ?_ e)
  exact isZero_derivedPushforward_single _ _
    (isZero_rightDerived_negTwist_one G _ _ hG)

/-- For a bundle of rank two the derived direct image of the structure sheaf is the structure
sheaf. -/
theorem nonempty_pushforward_tautologicalTwist_zero_iso :
    Nonempty ((Rp (projectiveBundleToBase S G)).obj
      (singleQuasiCoherentDegreeZero (tautologicalTwist G 0)) ≅
      𝟙_ _) := by
  obtain ⟨e⟩ := nonempty_derivedPushforward_pullback_iso (bundlePresentationIso G).inv
    (projectiveBundleToBase S G) (symGradedBundle G).toBase
    (bundlePresentationIso_inv_comp_toBase G)
    ((projectiveBundleTwistData G (isQuasicoherentPieces_of_isQuasicoherent G)).algebra.piece 0)
  obtain ⟨e'⟩ := nonempty_derivedPushforward_single_iso (symGradedBundle G).toBase _ 0
    (isZero_rightDerived_piece_zero G _ _ hG)
    (rightDerivedPieceZeroIso G _ _ hG)
  exact ⟨ObjectProperty.isoMk _ (e ≪≫ e') ≪≫
    eqToIso (tensorUnit_quasiCoherentDerivedCategory S).symm⟩

/-- For a bundle $G$ of rank two the derived direct image of $\mathcal{O}(-2)$ is
$(\det G)^\vee[-1]$. -/
theorem nonempty_pushforward_tautologicalTwist_neg_two_iso
    [(show S.Modules from DCAG.SheafOfModules.dualSheaf S.presheaf S.ringCatSheaf.2
        (Scheme.Modules.exteriorPower G 2)).IsQuasicoherent] :
    Nonempty (((Rp (projectiveBundleToBase S G)).obj
      (singleQuasiCoherentDegreeZero (tautologicalTwist G (-2))))⟦(1 : ℤ)⟧ ≅
      singleQuasiCoherentDegreeZero (DCAG.SheafOfModules.dualSheaf S.presheaf S.ringCatSheaf.2
        (Scheme.Modules.exteriorPower G 2))) := by
  obtain ⟨e⟩ := nonempty_derivedPushforward_pullback_iso (bundlePresentationIso G).inv
    (projectiveBundleToBase S G) (symGradedBundle G).toBase
    (bundlePresentationIso_inv_comp_toBase G)
    ((projectiveBundleTwistData G
      (isQuasicoherentPieces_of_isQuasicoherent G)).algebra.piece (-2))
  obtain ⟨e'⟩ := nonempty_derivedPushforward_single_iso (symGradedBundle G).toBase _ 1
    (isZero_rightDerived_negTwist_two G _ _ hG)
    (DCAG.AlgebraicGeometry.ProjectiveBundleCohomology.topTwistIsoDualDet G _
      (projectiveBundleTwistData G
        (isQuasicoherentPieces_of_isQuasicoherent G)) (n := 1) le_rfl hG)
  let P := DerivedCategoryB.derivedCategoryB (A := S.Modules)
    (SheafOfModules.isQuasicoherent S.ringCatSheaf)
  exact ⟨ObjectProperty.isoMk _ ((P.ι.commShiftIso (1 : ℤ)).app _ ≪≫
    (shiftFunctor (DerivedCategory S.Modules) (1 : ℤ)).mapIso (e ≪≫ e') ≪≫
    ((DerivedCategory.singleFunctors S.Modules).shiftIso (1 : ℤ) 0 1 (by lia)).app _)⟩

end Bundle

end DCAG.Duality
