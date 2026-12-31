/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/NoetherianDerivedEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasiCompactFpqcLocalAtTarget
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjectExtensionAffine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SeparationAxioms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypePermanence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedQuasiFiniteEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedVariants
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedModulePushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentSeparator
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentSheavesAbelian
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffineEtaleDerivedCoheratorPushforward
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.PseudoCoherentCohomologyUnconditional
public import Preliminaries.DerivedCategories.DerivedCategory.ExactInclusionDerivedPushforward

/-!
# Étale morphisms from affine to Noetherian algebraic spaces

## Main results

* `AlgebraicGeometry.Space.isNoetherian_of_isOpenImmersion_of_isQuasiCompactSpace`: a quasi-compact
  open subspace of a Noetherian algebraic space is Noetherian.
* `AlgebraicGeometry.Space.isNoetherian_of_isEtale_of_isAffineSpace`: an affine algebraic space
  étale over a locally Noetherian one is Noetherian.

## References

* [Stacks Project, Tag 03EA](https://stacks.math.columbia.edu/tag/03EA)
* [Stacks Project, Tag 04ZK](https://stacks.math.columbia.edu/tag/04ZK)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A quasi-compact open subspace of a Noetherian algebraic space is Noetherian. -/
theorem isNoetherian_of_isOpenImmersion_of_isQuasiCompactSpace
    {W X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hW : IsAlgebraicSpace B S hS W)
    (hX : IsAlgebraicSpace B S hS X) (j : W ⟶ X) (hj : IsOpenImmersion B S hS j)
    (hWqc : IsQuasiCompactSpace B S hS W) (hN : IsNoetherian B S hS X) :
    IsNoetherian B S hS W :=
  ⟨hWqc,
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hW hN.2.1
      (isQuasiSeparated_of_isSeparated B S hS
        (isSeparated_of_mono (B := B) (S := S) (hS := hS) j (mono_of_presheaf_isOpenImmersion hj))),
    isLocallyNoetherian_of_isLocallyOfFiniteType B S hS hW hX j
      (isLocallyOfFiniteType_of_isEtale' B S hS j (isEtale_of_isOpenImmersion B S hS hj)) hN.2.2⟩

/-- An affine algebraic space étale over a locally Noetherian algebraic space is Noetherian. -/
theorem isNoetherian_of_isEtale_of_isAffineSpace
    {V W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hV : IsAlgebraicSpace B S hS V)
    (hW : IsAlgebraicSpace B S hS W) (j : V ⟶ W) (hj : IsEtale B S hS j)
    (hVa : IsAffineSpace B S hS V)
    (hN : HasEtaleLocalProperty B S hS W (fun T : Scheme.{u} => IsLocallyNoetherian T)) :
    IsNoetherian B S hS V :=
  ⟨(by
      obtain ⟨T, hT, ⟨e⟩⟩ := hVa
      exact isQuasiCompactSpace_of_iso B S hS e.symm
        (isQuasiCompactSpace_yoneda_of_isAffine B S hS T hT)),
    IsAffineSpace.isAbsolutelyQuasiSeparated B S hS hVa,
    isLocallyNoetherian_of_isLocallyOfFiniteType B S hS hV hW j
      (isLocallyOfFiniteType_of_isEtale' B S hS j hj) hN⟩

end AlgebraicGeometry.Space

end
