/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizing/DualizingComplexModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexScheme
public import Preliminaries.MoreOnAlgebra.DerivedCategory.GrothendieckModel
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonTransport

/-!
# Dualizing complexes at the standard and the locally small derived category

The derived category of `𝒪_X`-modules has a standard and a locally small model with the same
objects.  An object has the same cohomology sheaves at both, and it is a dualizing complex at one
if and only if it is at the other.

## Main definitions

* `DCAG.Duality.homologyModelIso`: the isomorphism of the cohomology sheaves.

## Main results

* `DCAG.Duality.hasDualizingModelOn_standard_iff`: the equivalence on one affine open.
* `DCAG.Duality.isDualizingComplex_standard_iff`: the equivalence.
-/

@[expose] public noncomputable section

-- The locally small derived categories, which are not global instances.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Duality

variable {X : Scheme.{u}}

/-- The cohomology sheaves of an object of the derived category at the standard and at the locally
small model are isomorphic. -/
def homologyModelIso (K : @DerivedCategory X.Modules _ _ (HasDerivedCategory.standard _)) (n : ℤ) :
    (@DerivedCategory.homologyFunctor X.Modules _ _ (HasDerivedCategory.standard _) n).obj K ≅
      (DerivedCategory.homologyFunctor X.Modules n).obj
        ((DCAG.Injectives.grothendieckModelEquiv.{u} X.Modules).functor.obj K) :=
  letI inst := DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{u} X.Modules
  letI : Localization.Lifting (@DerivedCategory.Q X.Modules _ _ (HasDerivedCategory.standard _))
      (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ))
      (HomologicalComplex.homologyFunctor X.Modules (ComplexShape.up ℤ) n)
      ((DCAG.Injectives.grothendieckModelEquiv.{u} X.Modules).functor ⋙
        @DerivedCategory.homologyFunctor X.Modules _ _ inst n) :=
    ⟨@DerivedCategory.homologyFunctorFactors X.Modules _ _ inst n⟩
  letI : Localization.Lifting (@DerivedCategory.Q X.Modules _ _ (HasDerivedCategory.standard _))
      (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ))
      (HomologicalComplex.homologyFunctor X.Modules (ComplexShape.up ℤ) n)
      (@DerivedCategory.homologyFunctor X.Modules _ _ (HasDerivedCategory.standard _) n) :=
    ⟨@DerivedCategory.homologyFunctorFactors X.Modules _ _ (HasDerivedCategory.standard _) n⟩
  (Localization.liftNatIso (@DerivedCategory.Q X.Modules _ _ (HasDerivedCategory.standard _))
    (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ))
    (HomologicalComplex.homologyFunctor X.Modules (ComplexShape.up ℤ) n)
    (HomologicalComplex.homologyFunctor X.Modules (ComplexShape.up ℤ) n)
    (@DerivedCategory.homologyFunctor X.Modules _ _ (HasDerivedCategory.standard _) n)
    ((DCAG.Injectives.grothendieckModelEquiv.{u} X.Modules).functor ⋙
      @DerivedCategory.homologyFunctor X.Modules _ _ inst n) (Iso.refl _)).app K

variable [IsLocallyNoetherian X]

/-- An object is given by a dualizing complex on the affine open `U` at the standard model if and
only if it is at the locally small one. -/
theorem hasDualizingModelOn_standard_iff
    (K : @DerivedCategory X.Modules _ _ (HasDerivedCategory.standard _)) (U : X.Opens)
    (hU : IsAffineOpen U) :
    @HasDualizingModelOn X _ (HasDerivedCategory.standard _) K U hU ↔
      HasDualizingModelOn ((DCAG.Injectives.grothendieckModelEquiv.{u} X.Modules).functor.obj K)
        U hU := by
  let : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let := HasDerivedCategory.standard U.toScheme.Modules
  have e := DCAG.Injectives.mapDerivedCategoryObjIso.{u} X.Modules
    (Scheme.Modules.restrictFunctor U.ι) K
  constructor
  · rintro ⟨ω, hω, ⟨i⟩⟩
    exact ⟨ω, hω, ⟨e.symm ≪≫ i⟩⟩
  · rintro ⟨ω, hω, ⟨i⟩⟩
    exact ⟨ω, hω, ⟨e ≪≫ i⟩⟩

/-- An object is a dualizing complex at the standard model if and only if it is at the locally
small one. -/
theorem isDualizingComplex_standard_iff
    (K : @DerivedCategory X.Modules _ _ (HasDerivedCategory.standard _)) :
    @IsDualizingComplex X _ (HasDerivedCategory.standard _) K ↔
      IsDualizingComplex ((DCAG.Injectives.grothendieckModelEquiv.{u} X.Modules).functor.obj K) :=
  forall₂_congr fun U hU ↦ hasDualizingModelOn_standard_iff K U hU

end DCAG.Duality
