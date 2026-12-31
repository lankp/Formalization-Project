/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DerivedHomothety/DiagonalModelHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomothety.FiniteDual
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChangeIsomorphism
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChangeMap
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.HomComplexChangeOfRings
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.ModelRestrictScalars
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.ScalarTransport

/-!
# The derived Hom complex from a ring, over the source ring

Let `Δ : S → A` be a homomorphism of commutative rings and `Z` an object of `D(S)`. The internal
derived Hom `RHom_S(A, Z)` in `D(S)` is the restriction of scalars of the object `RHom_S(A, Z)` of
`D(A)`.

## Main definitions

* `Dualizing.modelHomIsoRestrictScalarsDerivedHom`: the isomorphism, for a K-injective complex that
  represents `Z`.

## Main results

* `Dualizing.nonempty_modelHomIsoRestrictScalarsDerivedHom`: the isomorphism exists for every `Z`.

## References

* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks Project, Tag 0A70](https://stacks.math.columbia.edu/tag/0A70)
-/

@[expose] public section

open CategoryTheory

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing

variable {S A : Type u} [CommRing S] [CommRing A]

/-- The restriction of scalars of `A` in degree zero along `Δ : S → A` is represented by the
`S`-module `A` in degree zero. -/
noncomputable def sourceSingleRestrictScalarsIsoQ (Δ : S →+* A) :
    (ModuleCat.restrictScalars.{u} Δ).mapDerivedCategory.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) ≅
      DerivedCategory.Q.obj
        ((CochainComplex.singleFunctor (ModuleCat.{u} S) 0).obj (targetAsModule.{u, u} Δ)) :=
  ((ModuleCat.restrictScalars.{u} Δ).mapDerivedCategorySingleFunctor 0).app
      (ModuleCat.of A A) ≪≫
    (DerivedCategory.singleFunctor (ModuleCat.{u} S) 0).mapIso
      ((ModuleCat.restrictScalars.{u} Δ).mapIso
        (ULift.moduleEquiv.{u, u, u} (R := A) (M := A)).symm.toModuleIso) ≪≫
    (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} S) 0).app (targetAsModule.{u, u} Δ)

/-- Let the K-injective complex `I` represent `Z`. The internal derived Hom from `A` to `Z` in
`D(S)` is the restriction of scalars of the derived coextension of `Z`. -/
noncomputable def modelHomIsoRestrictScalarsDerivedHom (Δ : S →+* A)
    {Z : DerivedCategory (ModuleCat.{u} S)} (I : CochainComplex (ModuleCat.{u} S) ℤ)
    (hI : I.IsKInjective) (e : Z ≅ DerivedCategory.Q.obj I) :
    (DCAG.DerivedHom.DerivedInternalHom.Model.hom S).obj
        (Opposite.op ((ModuleCat.restrictScalars.{u} Δ).mapDerivedCategory.obj
          ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A))), Z) ≅
      (ModuleCat.restrictScalars.{u} Δ).mapDerivedCategory.obj
        ((derivedHom.{u, u, u} Δ).obj Z) :=
  letI := hI
  DCAG.DerivedHom.BaseChange.homModelIso
      ((CochainComplex.singleFunctor (ModuleCat.{u} S) 0).obj (targetAsModule.{u, u} Δ)) I
      (sourceSingleRestrictScalarsIsoQ Δ) e ≪≫
    (DerivedCategory.Q.mapIso (coextendComplexIsoHomComplexSingle.{u, u} Δ I)).symm ≪≫
    ((ModuleCat.restrictScalars.{u} Δ).mapDerivedCategoryFactors.app
      ((coextendComplex.{u, u, u} Δ).obj I)).symm ≪≫
    (ModuleCat.restrictScalars.{u} Δ).mapDerivedCategory.mapIso
      ((derivedHom.{u, u, u} Δ).mapIso e ≪≫
        derivedHomObjIsoCoextend.{u, u} Δ I hI).symm

/-- The internal derived Hom from `A` to `Z` in `D(S)` is isomorphic to the restriction of scalars
of the derived coextension of `Z`. -/
theorem nonempty_modelHomIsoRestrictScalarsDerivedHom (Δ : S →+* A)
    (Z : DerivedCategory (ModuleCat.{u} S)) :
    Nonempty
      ((DCAG.DerivedHom.DerivedInternalHom.Model.hom S).obj
          (Opposite.op ((ModuleCat.restrictScalars.{u} Δ).mapDerivedCategory.obj
            ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A))), Z) ≅
        (ModuleCat.restrictScalars.{u} Δ).mapDerivedCategory.obj
          ((derivedHom.{u, u, u} Δ).obj Z)) := by
  obtain ⟨I, q, hq, hI⟩ :=
    CochainComplex.exists_quasiIso_isKInjective (DerivedCategory.Q.objPreimage Z)
  have := hq
  exact ⟨modelHomIsoRestrictScalarsDerivedHom Δ I hI
    ((DerivedCategory.Q.objObjPreimageIso Z).symm ≪≫ asIso (DerivedCategory.Q.map q))⟩

end Dualizing
