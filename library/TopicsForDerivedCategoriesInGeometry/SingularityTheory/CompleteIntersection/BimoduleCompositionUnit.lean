/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.IdealPowerTorsion
public import Preliminaries.MoreOnAlgebra.IPowerTorsion.Resolution
public import Preliminaries.MoreOnAlgebra.TensorProductOfBimodules.DerivedRestrictTensorUnit
public import Preliminaries.MoreOnAlgebra.Tor.FlatDerivedExtensionScalars
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.BimoduleCompositionUnitComplex
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.BimoduleTensorShift

/-!
# The diagonal bimodule is a unit for the composition of bimodules

Let `R` and `C` be commutative algebras over a commutative ring `k`, with `C` flat over `k`.  For an
object `Q` of `D(R ⊗[k] C)` this file constructs the isomorphism `R ⊗ᴸ_R Q ≅ Q` in `D(R ⊗[k] C)`,
where `R` is the diagonal bimodule, and proves that it is compatible with the associativity
isomorphism: for `M` in `D(C)`, the composite of `R ⊗ᴸ_R (Q ⊗ᴸ_C M) ≅ (R ⊗ᴸ_R Q) ⊗ᴸ_C M` with the
unit isomorphism of `Q` is the unit isomorphism `R ⊗ᴸ_R N ≅ N` for `N = Q ⊗ᴸ_C M`
(`DCAG.CompleteIntersection.bimoduleTensorDiagonalIso`, [Lan26l, Notation 4.1]).

## Main definitions

* `DCAG.CompleteIntersection.bimoduleCompositionUnitIso`: the unit isomorphism.

## Main results

* `DCAG.CompleteIntersection.algebraTensorAssocIso_hom_comp_unit`: the compatibility with
  the associativity isomorphism.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Notation 4.1.
-/

@[expose] public section

open CategoryTheory CochainComplex.ExtendScalars CochainComplex.DerivedExtensionScalars

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable (k R C : Type u) [CommRing k] [CommRing R] [CommRing C] [Algebra k R] [Algebra k C]

variable [Module.Flat k C]

/-- For `C` flat over `k`, the derived extension of scalars of the diagonal bimodule `R` along
`R ⊗[k] R → R ⊗[k] R ⊗[k] C` is computed by its termwise extension of scalars: the comparison
morphism is an isomorphism. -/
lemma isIso_extendScalarsComparison_diagonalComplex :
    IsIso ((extendScalarsComparison (tripleLeft k R R C).toRingHom).app (diagonalComplex k R)) :=
  (totalDerivedExtensionScalars.{u, u, u} _).isIso_comparison_app_of_flat
    (flat_tripleLeft k R R C) _

/-- **The diagonal bimodule is a unit on the left**: the isomorphism `R ⊗ᴸ_R Q ≅ Q` in
`D(R ⊗[k] C)`, natural in `Q`. -/
def bimoduleCompositionUnitIso :
    (bimoduleComposition k R R C).obj (diagonal k R) ≅
      𝟭 (DerivedCategory (ModuleCat.{u} (R ⊗[k] C))) :=
  derivedBimoduleCompUnitIso (tripleMul_comp_tripleRight k R C) (tripleMul_comp_tripleOuter k R C)
    (extendDiagonalComplexIso k R C) (extendDiagonalComplexIso_hom_f_one k R C)
      (isIso_extendScalarsComparison_diagonalComplex k R C)

/-- For a K-flat complex `M`, the unit isomorphism `R ⊗ᴸ_R M ≅ M` of Notation 4.1 is the canonical
morphism to the complex `R ⊗_R M` followed by the isomorphism `R ⊗_R M ≅ M` of complexes. -/
lemma bimoduleTensorDiagonalIso_hom_app_eq (M : CochainComplex (ModuleCat.{u} R) ℤ)
    (hM : M.KFlat) :
    (bimoduleTensorDiagonalIso k R).hom.app (DerivedCategory.Q.obj M) =
      derivedRestrictTensorComparisonApp _ _ (diagonalComplex k R) M ≫
        DerivedCategory.Q.map (restrictTensorUnitIso (lmul'_comp_includeRight k R)
          (lmul'_comp_includeLeft k R) (Iso.refl _) M).hom := by
  rw [restrictTensorUnitIso_refl, ← bimoduleTensorComplexIso_hom_comp_diagonal hM,
    ← bimoduleTensorToComplex_app (diagonalComplex k R) hM]
  exact congrArg (· ≫ _) (derivedRestrictTensorToComplex_app _ _ (diagonalComplex k R) M)

variable {R C}

/-- **The associativity and the unit.** For `C` flat over `k`, objects `Q` of `D(R ⊗[k] C)` and `M`
of `D(C)`, the associativity isomorphism `R ⊗ᴸ_R (Q ⊗ᴸ_C M) ≅ (R ⊗ᴸ_R Q) ⊗ᴸ_C M` followed by the
unit isomorphism `R ⊗ᴸ_R Q ≅ Q` is the unit isomorphism `R ⊗ᴸ_R (Q ⊗ᴸ_C M) ≅ Q ⊗ᴸ_C M`. -/
theorem algebraTensorAssocIso_hom_comp_unit (Q : DerivedCategory (ModuleCat.{u} (R ⊗[k] C)))
    (M : DerivedCategory (ModuleCat.{u} C)) :
    (((algebraTensorAssocIso k R R C).hom.app (diagonal k R)).app Q).app M ≫
        ((algebraTensor k R C).map ((bimoduleCompositionUnitIso k R C).hom.app Q)).app M =
      (bimoduleTensorDiagonalIso k R).hom.app (((algebraTensor k R C).obj Q).obj M) := by
  have h₁ := (congrArg ((extendDiagonalComplexIso k R C).hom.f 0)
    (extendDiagonalOne_eq k R C)).symm.trans (extendDiagonalComplexIso_hom_f_one k R C)
  have h₂ := derivedBimoduleCompUnitIso_congr (tripleMul_comp_tripleRight k R C)
    (tripleMul_comp_tripleOuter k R C) (extendDiagonalComplexIso k R C)
    (extendDiagonalComplexIso_hom_f_one k R C)
    (isIso_extendScalarsComparison_diagonalComplex k R C) h₁ (extendDiagonalOne_eq k R C)
  refine (congrArg (fun α ↦ (((algebraTensorAssocIso k R R C).hom.app (diagonal k R)).app Q).app M ≫
    ((algebraTensor k R C).map (α.hom.app Q)).app M) h₂).trans ?_
  exact derivedRestrictTensorAssocIso_hom_comp_unit (isPushout_tripleTensor k R R C)
    (tripleLeft_comp_includeLeft k R R C) (tripleOuter_comp_includeRight k R R C)
    (flat_includeLeft k R C) (lmul'_comp_includeRight k R) (lmul'_comp_includeLeft k R)
    (tripleMul_comp_tripleRight k R C) (tripleMul_comp_tripleOuter k R C) (Iso.refl _)
    (extendDiagonalComplexIso k R C) (δ := singleMk ((diagonalModuleEquiv k R).symm 1)) rfl h₁
    (isIso_extendScalarsComparison_diagonalComplex k R C) (bimoduleTensorDiagonalIso k R).hom
    (bimoduleTensorDiagonalIso_hom_app_eq k R) Q M

end DCAG.CompleteIntersection
