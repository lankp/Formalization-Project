/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedCurrying.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.Existence
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsOnDerivedObjects
import Preliminaries.Tags.StacksAttribute

/-!
# `RSheafHom` out of a derived tensor product

Let `(C, O)` be a ringed site and `K`, `L`, `M ∈ D(O)`. There is a canonical isomorphism
`RSheafHom(K, RSheafHom(L, M)) ≅ RSheafHom(K ⊗ᴸ L, M)`. On `H⁰(C, -)` it gives the bijection
`Hom(K, RSheafHom(L, M)) ≃ Hom(K ⊗ᴸ L, M)`.

## Main definitions

* `AlgebraicGeometry.RingedSite.derivedCurryIso`: the isomorphism.
* `AlgebraicGeometry.RingedSite.derivedCurryHomEquiv`: the bijection.

## Main results

* `AlgebraicGeometry.RingedSite.derivedCurryHomEquiv_globalSections`: the bijection is the
  isomorphism on `H⁰(C, -)`.

## References

* [Stacks Project, Tag 08J8](https://stacks.math.columbia.edu/tag/08J8)
* [Stacks Project, Tag 08J9](https://stacks.math.columbia.edu/tag/08J9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.Cohomology.ModuleSections
open DCAG.SheafOfModules.Tensor (ringSheaf tensorComplex)

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

variable (K L M : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)))

/-- The isomorphism `RSheafHom(L, M) ≅ SheafHom(B, I)`, where `B` is the chosen K-flat complex that
represents `L` and `I` is the chosen K-injective complex that represents `M`. -/
def derivedSheafHomObjectsKFlatModelIso :
    ((derivedSheafHomBifunctor X).obj (op L)).obj M ≅
      DerivedCategory.Q.obj (sheafHomComplex X (kFlatModel X L) (kInjectiveModel X M)).obj :=
  derivedSheafHomObjectsModelIso X (kFlatModelIso X L) (kInjectiveModelIso X M) ≪≫
    derivedSheafHomComparison X (kFlatModel X L) (kInjectiveModel X M)

/-- The isomorphism `K ⊗ᴸ L ≅ Tot(A ⊗ B)`, where `A` is the chosen complex that represents `K` and
`B` is the chosen K-flat complex that represents `L`. -/
def derivedTensorObjectsKFlatModelIso :
    ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj K).obj L ≅
      DerivedCategory.Q.obj
        (((tensorComplex X.O).obj (kInjectiveModel X K)).obj
          (kFlatModel X L)) :=
  ((DCAG.SheafOfModules.derivedTensorProductFunctor X).mapIso
      (kInjectiveModelIso X K).symm).app L ≪≫
    ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj
        (DerivedCategory.Q.obj (kInjectiveModel X K))).mapIso (kFlatModelIso X L).symm ≪≫
      (DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparisonRight
        (kInjectiveModel X K) (kFlatModel X L) (isKFlat_kFlatModel X L)

/-- The isomorphism `RSheafHom(K, RSheafHom(L, M)) ≅ RSheafHom(K ⊗ᴸ L, M)`. It is the class of
`SheafHom(A, SheafHom(B, I)) ≅ SheafHom(Tot(A ⊗ B), I)` for the chosen complexes `A`, `B` and `I`
that represent `K`, `L` and `M`. -/
def derivedCurryIso :
    ((derivedSheafHomBifunctor X).obj (op K)).obj
        (((derivedSheafHomBifunctor X).obj (op L)).obj M) ≅
      ((derivedSheafHomBifunctor X).obj
        (op (((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj K).obj L))).obj M :=
  haveI : (sheafHomComplex X (kFlatModel X L) (kInjectiveModel X M)).obj.IsKInjective :=
    isKInjective_sheafHomComplex_of_isKFlat X (kFlatModel X L) (kInjectiveModel X M)
      (isKFlat_kFlatModel X L)
  derivedSheafHomObjectsModelIso X (kInjectiveModelIso X K)
      (derivedSheafHomObjectsKFlatModelIso X L M).symm ≪≫
    derivedSheafHomComparison X (kInjectiveModel X K)
        (sheafHomComplex X (kFlatModel X L) (kInjectiveModel X M)).obj ≪≫
      DerivedCategory.Q.mapIso (sheafHomTensorCurryIso X (kInjectiveModel X K)
          (kFlatModel X L) (kInjectiveModel X M)) ≪≫
        (derivedSheafHomComparison X
            (((tensorComplex X.O).obj (kInjectiveModel X K)).obj
              (kFlatModel X L)) (kInjectiveModel X M)).symm ≪≫
          (derivedSheafHomObjectsModelIso X
            (derivedTensorObjectsKFlatModelIso X K L).symm (kInjectiveModelIso X M)).symm

/-- The bijection `Hom(K, RSheafHom(L, M)) ≃ Hom(K ⊗ᴸ L, M)`. -/
@[stacks 08J8 "the tensor-internal-Hom bijection of morphism groups"]
def derivedCurryHomEquiv :
    (K ⟶ ((derivedSheafHomBifunctor X).obj (op L)).obj M) ≃+
      (((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj K).obj L ⟶ M) :=
  (derivedSheafHomGlobalSectionsEquiv X K
        (((derivedSheafHomBifunctor X).obj (op L)).obj M)).symm.trans
    (((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).mapIso
        ((derivedModuleGlobalSections X).mapIso
          (derivedCurryIso X K L M))).addCommGroupIsoToAddEquiv.trans
      (derivedSheafHomGlobalSectionsEquiv X
        (((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj K).obj L) M))

/-- The bijection `Hom(K, RSheafHom(L, M)) ≃ Hom(K ⊗ᴸ L, M)` is the isomorphism
`RSheafHom(K, RSheafHom(L, M)) ≅ RSheafHom(K ⊗ᴸ L, M)` on `H⁰(C, -)`. -/
@[stacks 08J9 "recovers the morphism-group bijection on H^0"]
theorem derivedCurryHomEquiv_globalSections
    (x : ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
      ((derivedModuleGlobalSections X).obj
        (((derivedSheafHomBifunctor X).obj (op K)).obj
          (((derivedSheafHomBifunctor X).obj (op L)).obj M))) : Type u)) :
    derivedCurryHomEquiv X K L M
        (derivedSheafHomGlobalSectionsEquiv X K
          (((derivedSheafHomBifunctor X).obj (op L)).obj M) x) =
      derivedSheafHomGlobalSectionsEquiv X
        (((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj K).obj L) M
        ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
          ((derivedModuleGlobalSections X).map (derivedCurryIso X K L M).hom) x) := by
  exact congrArg (fun y ↦ derivedSheafHomGlobalSectionsEquiv X _ M
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
        ((derivedModuleGlobalSections X).map (derivedCurryIso X K L M).hom) y))
    ((derivedSheafHomGlobalSectionsEquiv X K
      (((derivedSheafHomBifunctor X).obj (op L)).obj M)).symm_apply_apply x)

end AlgebraicGeometry.RingedSite

end
