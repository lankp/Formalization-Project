/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CohomologyOfSheaves.Leray.ModuleSheafSpectralSequence
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Chow.GenericFibreResidueFieldSquare
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RepresentedAffinePushforwardPerfect
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineDerivedPushforwardPullbackTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineQuasicoherentDerivedSectionsHomology
public import Preliminaries.DerivedCategories.Modules.FieldDual
public import SchemeTheory.GroupoidSchemes.FiniteFlatQuotient.FieldObjectDivision
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.NotionsNonVacuity
public import TopicsForDerivedCategoriesInGeometry.Reflexivity.Basic
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.BoxGeneration.BoxProduct

/-!
# Duality over a field

For a representative `x : Spec k ⟶ X` of a point of an algebraic space, `N ∈ D_qc(Spec k)` and
`n ∈ ℤ`: if every morphism `N ⟶ 𝒪_{Spec k}[n]` is zero, then `H^{-n}(N) = 0`.  Under
`D_qc(Spec k) ≃ D(k)` (Stacks 06Z0), `Hom(N, k[n])` is the `k`-linear dual of `H^{-n}(N)`.  Used
for GL26 Remark 2.6 (`rmk:equivalences_induced`), (3) ⇒ (4)
(`library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Invariance/Perfect.lean`).

## Main results

* `isZero_homology_of_forall_hom_structureDerived_shift_eq_zero`: duality over a field.

## Implementation notes

The proof uses AxiomMath's derived equivalence for the affine object `Spec k` of the site
(Stacks 06Z0).  With `R = Γ(Spec k)`, a field:

* `N` is the image of `M = RΓ(N) ∈ D(R)` under the fully faithful functor
  `representedAffineDerivedAssociated`, which sends `R[0]` to `𝒪_{Spec k}`; so every morphism
  `M ⟶ R[n]` is zero;
* over the field `R`, `R` is an injective module, so `Hom(M, R[n])` is the dual of `H^{-n}(M)`
  and a vector space with zero dual is zero: `H^{-n}(M) = 0`
  (`DerivedCategory.isZero_homology_of_forall_hom_single_shift_eq_zero`);
* `Γ(H^{-n}(N)) ≅ H^{-n}(M) = 0` (`t`-exactness of `RΓ` on `D_qc`,
  `representedAffineDerivedSectionsHomologyIso`), and `H^{-n}(N)` is quasi-coherent on the
  affine `Spec k`, so it is the associated module of its sections, hence zero.

No boundedness of `N` is assumed.

## References

* GL26, Remark 2.6 (`rmk:equivalences_induced`).
* Stacks Project, tag 06Z0.

## Tags

duality, vector space, derived category, field, affine algebraic space
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry (yonedaSpace)
open AlgebraicGeometry.Space

namespace DCAG.Invariance

open DCAG.AlgebraicSpace DCAG.RelativelyQuasiPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Affine

variable (U : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
  (N : D B S hS (yonedaSpace B S hS U)) (hN : Dqc _ N)

include hN

/-- For `U` affine with ring of sections `R` and `N ∈ D_qc(U)`, the morphisms `N ⟶ 𝒪_U[n]` detect
those of `RΓ(U, N) ⟶ R[n]` in `D(R)`, by the equivalence `D(R) ≃ D_qc(U)` (Stacks 06Z0). -/
theorem eq_zero_of_forall_hom_structureDerived_shift_eq_zero (n : ℤ)
    (h : ∀ g : N ⟶ (structureDerived (yonedaSpace B S hS U))⟦n⟧, g = 0)
    (f : (representedAffineDerivedSections B S hS U).obj N ⟶
      ((DerivedCategory.singleFunctor
          (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) 0).obj
        (ModuleCat.of _ Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)))⟦n⟧) : f = 0 := by
  let Φ := representedAffineDerivedAssociated B S hS U
  let adj := representedAffineDerivedAdjunction B S hS U
  let M := (representedAffineDerivedSections B S hS U).obj N
  have hε : IsIso (adj.counit.app N) :=
    isIso_representedAffineDerivedAdjunction_counit_app B S hS U N hN
  let R := Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
  let i := representedAffineDerivedAssociatedSingleUnitIso B S hS U 0
  let Φ' : DerivedCategory (ModuleCat.{u} R) ⥤ D B S hS (yonedaSpace B S hS U) := Φ
  let ε : Φ'.obj M ≅ N := @asIso _ _ _ _ (adj.counit.app N) hε
  let c : Φ'.obj (((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
      (ModuleCat.of R R))⟦n⟧) ≅ (structureDerived (yonedaSpace B S hS U))⟦n⟧ :=
    (Φ.commShiftIso n).app _ ≪≫ (shiftFunctor (D B S hS (yonedaSpace B S hS U)) n).mapIso i
  let φ : Φ'.obj M ⟶ Φ'.obj (((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
      (ModuleCat.of R R))⟦n⟧) := Φ.map f
  have hg := h (ε.inv ≫ φ ≫ c.hom)
  have hΦ : φ = 0 :=
    calc φ = (φ ≫ c.hom) ≫ c.inv := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = (ε.hom ≫ ε.inv ≫ φ ≫ c.hom) ≫ c.inv :=
        congrArg (· ≫ c.inv) (ε.hom_inv_id_assoc _).symm
      _ = (ε.hom ≫ 0) ≫ c.inv := congrArg (fun g ↦ (ε.hom ≫ g) ≫ c.inv) hg
      _ = 0 := by rw [comp_zero, zero_comp]
  have : Φ'.IsLeftAdjoint := ⟨_, ⟨adj⟩⟩
  have : Φ'.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_isLeftAdjoint Φ'
  have hΦ0 : Φ'.map (0 : M ⟶ ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
      (ModuleCat.of R R))⟦n⟧) = 0 := Φ'.map_zero _ _
  exact (representedAffineDerivedAssociatedFullyFaithful B S hS U).map_injective
    (hΦ.trans hΦ0.symm)

/-- For `U` affine and `N ∈ D_qc(U)`, if `H^i(RΓ(U, N)) = 0` then `H^i(N) = 0`: `RΓ` is `t`-exact on
`D_qc(U)`, and `H^i(N)` is quasi-coherent, so it is the associated module of its sections. -/
theorem isZero_homology_of_isZero_homology_derivedSections (i : ℤ)
    (h : IsZero ((DerivedCategory.homologyFunctor
      (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) i).obj
        ((representedAffineDerivedSections B S hS U).obj N))) :
    IsZero ((DerivedCategory.homologyFunctor
      (Space.Modules.{u, u} B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)) i).obj
        N) := by
  let Hn := (DerivedCategory.homologyFunctor
    (Space.Modules.{u, u} B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)) i).obj N
  have hΓ : IsZero ((representedAffineSections B S hS U).obj Hn) :=
    h.of_iso (representedAffineDerivedSectionsHomologyIso B S hS U N hN i).symm
  have hc := isIso_representedAffineAssociatedAdjunction_counit_app B S hS (U := U) Hn (hN i)
  have : (representedAffineAssociated B S hS U).IsLeftAdjoint :=
    ⟨_, ⟨representedAffineAssociatedAdjunction B S hS U⟩⟩
  have : (representedAffineAssociated B S hS U).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_isLeftAdjoint _
  exact ((representedAffineAssociated B S hS U).map_isZero hΓ).of_iso
    (@asIso _ _ _ _ ((representedAffineAssociatedAdjunction B S hS U).counit.app Hn) hc).symm

end Affine

/-- **Duality over a field**: for a representative `x : Spec k ⟶ X` of a point,
`N ∈ D_qc(Spec k)` and `n ∈ ℤ`, if every morphism `N ⟶ 𝒪_{Spec k}[n]` is zero then
`H^{-n}(N) = 0`.  Through `D_qc(Spec k) ≃ D(k)` (Stacks 06Z0, AxiomMath's
`representedAffineDerivedAdjunction`), `Hom(N, k[n])` is the dual of `H^{-n}(N)`.  The hypotheses
hold for `N = 0`. -/
theorem isZero_homology_of_forall_hom_structureDerived_shift_eq_zero {X : AlgebraicSpaces B S hS}
    (x : Representative X) (N : D B S hS x.space) (hN : Dqc x.space N) (n : ℤ)
    (h : ∀ g : N ⟶ (structureDerived x.space)⟦n⟧, g = 0) :
    IsZero ((DerivedCategory.homologyFunctor
      (Space.Modules.{u, u} B S hS x.space.1 x.space.2) (-n)).obj N) := by
  let U : BigFppfOver B S hS := x.siteObject B S hS X.1
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj U) :=
    isAffine_toScheme_obj_siteObject B S hS x
  -- `R = Γ(Spec k)` is a field
  have hR : IsField Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) :=
    AlgebraicGeometry.isField_sections_of_isoSpecField x.carrier (Iso.refl _)
  exact isZero_homology_of_isZero_homology_derivedSections U N hN (-n)
    (DerivedCategory.isZero_homology_of_forall_hom_single_shift_eq_zero hR _ n
      (eq_zero_of_forall_hom_structureDerived_shift_eq_zero U N hN n h))

end DCAG.Invariance
