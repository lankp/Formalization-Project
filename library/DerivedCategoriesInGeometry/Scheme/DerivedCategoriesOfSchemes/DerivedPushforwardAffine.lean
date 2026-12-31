/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Coherator.QuasiCoherentDerivedPushforward
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AcyclicCovering
public import Preliminaries.DerivedCategories.Duality.AffineVanishing.DerivedBounds
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineMorphism
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DirectImageInDerivedCategory
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.UnboundedDerivedDirectImage.QuasiCoherence
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions

/-!
# The derived direct image along an affine morphism

For an affine morphism $f \colon X \to Y$ and a complex $K$ of quasi-coherent
$\mathcal{O}_X$-modules, $f_*K = Rf_*K$ ([Stacks, Tag 0G9R]): the canonical morphism
$f_*K \to Rf_*K$ is an isomorphism.  In particular $Rf_*M = f_*M$ for a quasi-coherent module $M$.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.derivedPushforwardModulesSingleIso`: the isomorphism
  $f_*M \cong Rf_*M$ for a quasi-coherent module $M$ in degree zero.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isIso_derivedPushforwardModulesUnit_app_of_isAffineHom`: the
  canonical morphism $f_*K \to Rf_*K$ is an isomorphism.

## Implementation notes

The derived categories are the standard model.

## References

* [Stacks, Tag 0G9R]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f]

/-- For an affine morphism $f \colon X \to Y$ and a complex $K$ of quasi-coherent
$\mathcal{O}_X$-modules, the canonical morphism $f_*K \to Rf_*K$ is an isomorphism: this is
[Stacks, Tag 0G9R] (`AlgebraicGeometry.isIso_pushforwardToRightDerived_of_isAffine`) for the functor
$Rf_*$ `AlgebraicGeometry.derivedPushforwardModules`. -/
theorem isIso_derivedPushforwardModulesUnit_app_of_isAffineHom (K : CochainComplex X.Modules ℤ)
    (hK : ∀ i, (K.X i).IsQuasicoherent) :
    IsIso ((derivedPushforwardModulesUnit f).app
      ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj K)) := by
  refine (Functor.computesRightDerived_iff_isIso_app _ DerivedCategory.Qh
    (derivedPushforwardModules f) (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))
    (derivedPushforwardModulesUnit f) _ ?_).1
      (isIso_pushforwardToRightDerived_of_isAffine f K hK)
  have hA := DCAG.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian X.Modules
  intro K
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  obtain ⟨I, s, hI, hs⟩ := hA K
  exact ⟨_, (HomotopyCategory.quotient _ _).map s,
    (HomotopyCategory.quotient_map_mem_quasiIso_iff s).2 hs,
    (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective _
      hA).2 (L := DerivedCategory.Qh) _ (derivedPushforwardModulesUnit f) I hI⟩

/-- For an affine morphism $f \colon X \to Y$ and a quasi-coherent module $M$ on $X$, the canonical
isomorphism $f_*M \cong Rf_*M$ in $D(Y)$, with $M$ and $f_*M$ in degree zero
([Stacks, Tag 0G9R]). -/
def derivedPushforwardModulesSingleIso (M : X.Modules) [M.IsQuasicoherent] :
    (DerivedCategory.singleFunctor Y.Modules 0).obj ((pushforward f).obj M) ≅
      (derivedPushforwardModules f).obj ((DerivedCategory.singleFunctor X.Modules 0).obj M) :=
  let K := (CochainComplex.singleFunctor X.Modules 0).obj M
  have := isIso_derivedPushforwardModulesUnit_app_of_isAffineHom f K
    (DCAG.AlgebraicGeometry.DerivedAffinePushforward.isQuasicoherent_single_obj_X M)
  (DerivedCategory.singleFunctorIsoCompQ Y.Modules 0).app _ ≪≫
    (DerivedCategory.Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex (pushforward f)
      (ComplexShape.up ℤ) 0).app M)).symm ≪≫
    ((DerivedCategory.quotientCompQhIso Y.Modules).app
      (((pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).symm ≪≫
    (DerivedCategory.Qh.mapIso
      (((pushforward f).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).app K)).symm ≪≫
    asIso ((derivedPushforwardModulesUnit f).app
      ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj K)) ≪≫
    (derivedPushforwardModules f).mapIso
      ((DerivedCategory.quotientCompQhIso X.Modules).app K ≪≫
        ((DerivedCategory.singleFunctorIsoCompQ X.Modules 0).app M).symm)

end AlgebraicGeometry.Scheme.Modules
