/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/OpenLift/AffineSupportedLiftHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Sheaves.ClosedImmersion.StalkRingMapSurjective
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkSpellingFunctorBridge
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalkCompositionAssembly
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.OpenLift.AffineSupportedLift
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedPullback
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.QuasiCompactInduction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.RestrictToSmaller
public import Preliminaries.Categories.Adjunction.MateOfUnitSquare
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.OpenImmersionRestriction
public import Preliminaries.CohomologyOfSheaves.DerivedPullbackAlongOpenImmersion
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangeMap
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbedding
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ExactEquivalence
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Limits.PseudoCoherent.FiniteFreeLift
public import Preliminaries.MoreOnAlgebra.LiftAcyclicComplex
public import Preliminaries.MoreOnAlgebra.Projective.StablyFreeLift
public import SchemeTheory.MoreOnFlatness.StalkIdealSheaf

/-!
# Lifting perfect objects with support and morphisms from an open of an affine scheme

Let `X` be an affine scheme, `T ⊆ X` a closed subset with quasi-compact complement and `U ⊆ X` a
quasi-compact open.

## Main results

* `DCAG.DerivedQCoh.OpenLift.exists_supported_lift_biprod_shift_hom_of_isAffine`: for a perfect
  object `F` of `D(𝒪_U)` supported on `T ∩ U`, an object `G` of `D(𝒪_X)` with quasi-coherent
  cohomology and a morphism `α : F ⟶ G|_U` there are a perfect object `Q` supported on `T` with
  `Q|_U ≅ F ⊕ F[1]` and a morphism `Q ⟶ G` that restricts to `α` on `F` and to zero on `F[1]`.

## References

* [Stacks, Tag 08HN](https://stacks.math.columbia.edu/tag/08HN)
* [Stacks, Tag 08EK](https://stacks.math.columbia.edu/tag/08EK)
* [Stacks, Tag 08EH](https://stacks.math.columbia.edu/tag/08EH)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace CategoryTheory.MonoidalCategory

universe u

namespace DCAG.DerivedQCoh.OpenLift

open DCAG.Cohomology.SiteModules DCAG.Cohomology.PerfectComplexes
open _root_.DCAG.StrictlyPerfect DCAG.DerivedQCoh
open DCAG.Duality.OpenImmersion (derivedRestrict)
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

attribute [local instance 10000] HasDerivedCategory.standard

/-- If `m` is an isomorphism and `m ≫ eR⁻¹ ≫ e⁻¹ ≫ α = g`, then `e ≫ eR ≫ m⁻¹ ≫ g = α`. -/
theorem iso_trans_trans_symm_comp_eq {C : Type*} [Category C] {A B C' D Y : C} (e : A ≅ B)
    (eR : B ≅ C') (m : D ⟶ C') [IsIso m] (g : D ⟶ Y) (α : A ⟶ Y)
    (h : m ≫ eR.inv ≫ e.inv ≫ α = g) :
    (e ≪≫ eR ≪≫ (asIso m).symm).hom ≫ g = α := by
  simp [← h]

/-- Let `X` be an affine scheme, `T ⊆ X` a closed subset with quasi-compact complement, `U ⊆ X` a
quasi-compact open, `F` a perfect object of `D(𝒪_U)` with cohomology supported on `T ∩ U`, `G` an
object of `D(𝒪_X)` with quasi-coherent cohomology and `α : F ⟶ G|_U` a morphism. Then there are a
perfect object `Q` with cohomology supported on `T`, an isomorphism `F ⊕ F[1] ≅ Q|_U` and a morphism
`Q ⟶ G` whose restriction to `U` is `α` on the first summand and zero on the second. -/
theorem exists_supported_lift_biprod_shift_hom_of_isAffine
    (X : Scheme.{u}) [IsAffine X] (T : Set X) (hT : IsClosed T) (hTc : IsCompact Tᶜ)
    (U : X.Opens) (hU : IsCompact (U : Set X))
    (F : DerivedCategory U.toScheme.Modules)
    (hF : IsPerfect (X := U.toScheme.toRingedSpace) F)
    (hFT : CohomologySupportedOn U.toScheme.ringCatSheaf (Subtype.val ⁻¹' T) F)
    (G : DerivedCategory (SheafOfModules X.ringCatSheaf))
    (hG : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj G).IsQuasicoherent)
    (α : F ⟶ (derivedRestrict U.ι).obj G) :
    ∃ Q : DerivedCategory (SheafOfModules X.ringCatSheaf),
      IsPerfect.{u, u, u + 1} (X := X.toRingedSpace) Q ∧ CohomologySupportedOn X.ringCatSheaf T Q ∧
        ∃ (c : F ⊞ F⟦(1 : ℤ)⟧ ≅ (derivedRestrict U.ι).obj Q) (b : Q ⟶ G),
          c.hom ≫ (derivedRestrict U.ι).map b = biprod.fst ≫ α := by
  let := DCAG.SheafOfModules.derivedMonoidalStructure X.sheaf
  obtain ⟨P, hP, hPT, ⟨e⟩⟩ :=
    exists_isPerfectComplex_supported_restrict_iso_biprod_shift_of_isAffine X T hT hTc U hU F hF hFT
  let E : DerivedCategory (SheafOfModules X.ringCatSheaf) := DerivedCategory.Q.obj P
  have hE : IsPerfect.{u, u, u + 1} (X := X.toRingedSpace) E := ⟨P, hP, ⟨Iso.refl E⟩⟩
  let R := derivedRestrict U.ι
  let eRM := AlgebraicGeometry.RingedSpace.derivedRestrictModulesIsoRestrictFunctor X U
  let eR : DerivedCategory.Q.obj
      (((AlgebraicGeometry.RingedSpace.restrictModules.{u, u} X.toRingedSpace
        U).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≅ R.obj E :=
    (AlgebraicGeometry.RingedSpace.derivedRestrictModulesObjQIso X.toRingedSpace U P).symm ≪≫
      eRM.app E
  let α' : R.obj E ⟶ R.obj G := eR.inv ≫ e.inv ≫ biprod.fst ≫ α
  obtain ⟨I, b, γ, -, -, hEI, hiso, hcomm⟩ :=
    exists_isPerfect_derivedTensor_lift_of_isAffine X U hU E G hE hG α'
  refine ⟨E ⊗ I, hEI,
    DCAG.SheafOfModules.cohomologySupportedOn_derivedTensor_left X.sheaf T E I hPT, ?_⟩
  have := hiso
  exact ⟨_, γ, iso_trans_trans_symm_comp_eq e eR _ _ (biprod.fst ≫ α) hcomm⟩

/-- The restriction to an open of an object with quasi-coherent cohomology has quasi-coherent
cohomology. -/
theorem isQuasicoherent_homology_derivedRestrict {X : Scheme.{u}} (U : X.Opens)
    (G : DerivedCategory X.Modules)
    (hG : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj G).IsQuasicoherent)
    (i : ℤ) :
    ((DerivedCategory.homologyFunctor U.toScheme.Modules i).obj
      ((derivedRestrict U.ι).obj G)).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).prop_of_iso
    ((DerivedCategory.homologyFunctor U.toScheme.Modules i).mapIso
      ((AlgebraicGeometry.Scheme.Modules.derivedRestrictIsoDerivedPullback U.ι).app G).symm)
    (DCAG.Duality.isQuasicoherent_homology_derivedPullback_anyModel U.ι G hG i)

end DCAG.DerivedQCoh.OpenLift
