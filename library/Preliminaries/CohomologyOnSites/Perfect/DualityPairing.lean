/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Perfect/DualityPairing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurrying
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingHomEquivNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorDual
import Preliminaries.Tags.StacksAttribute

/-!
# The duality pairing of an object of `D(O)` and its dual

Let `(C, O)` be a ringed site and let `K` be an object of `D(O)` with dual `K^∨ = RSheafHom(K, O)`
(`AlgebraicGeometry.RingedSite.derivedDual`). This file constructs the evaluation and the
coevaluation

`ε : K^∨ ⊗^L_O K ⟶ O`  and  `η : O ⟶ K ⊗^L_O K^∨`.

The evaluation exists for every `K`: it corresponds to the identity of `K^∨` under the bijection
`Hom(A ⊗^L K, B) ≃ Hom(A, RSheafHom(K, B))`. The coevaluation exists if the comparison `K ⊗^L_O K^∨
⟶ RSheafHom(K, K)` is an isomorphism: it corresponds to the identity of `K`. This is so for a
perfect `K`, by `AlgebraicGeometry.RingedSite.isIso_derivedTensorDualToSheafHom_of_isPerfect`. On a
ringed space the two morphisms then make `K^∨` a dual of `K` in the monoidal category `D(O)`, by
`DCAG.SheafOfModules.exactPairingDerivedDual`.

## Main definitions

* `AlgebraicGeometry.RingedSite.derivedStructureSheafGlobalSectionsEquiv`: morphisms `O ⟶ Z` in
  `D(O)` are the degree-zero global hypercohomology classes of `Z`.
* `AlgebraicGeometry.RingedSite.derivedIdentitySection`: the morphism `O ⟶ RSheafHom(K, K)`
  corresponding to `id_K`.
* `AlgebraicGeometry.RingedSite.derivedDualEvaluation`: the evaluation.
* `AlgebraicGeometry.RingedSite.derivedDualCoevaluation`: the coevaluation.

## Main results

* `AlgebraicGeometry.RingedSite.derivedIdentitySection_eq`: `derivedIdentitySection` is the
  class of `id_K` under the identifications `Hom(O, RSheafHom(K, K)) = H⁰(C, RSheafHom(K, K))` and
  `H⁰(C, RSheafHom(K, K)) = Hom(K, K)`.
* `AlgebraicGeometry.RingedSite.derivedDualEvaluation_eq`: the evaluation corresponds to
  `id_{K^∨}`.
* `AlgebraicGeometry.RingedSite.derivedDualCoevaluation_comp`: the coevaluation followed by the
  comparison `K ⊗^L_O K^∨ ⟶ RSheafHom(K, K)` is `derivedIdentitySection`.

## Implementation notes

The derived tensor product is `DCAG.SheafOfModules.canonicalDerivedTensorProduct`, for which
`AlgebraicGeometry.RingedSite.derivedCurryHomEquiv` is stated.

## References

* [Stacks Project, Tag 0FPU](https://stacks.math.columbia.edu/tag/0FPU)
* [Stacks Project, Tag 08JJ](https://stacks.math.columbia.edu/tag/08JJ)
* [Stacks Project, Tag 08JD](https://stacks.math.columbia.edu/tag/08JD)
* [Stacks Project, Tag 08J8](https://stacks.math.columbia.edu/tag/08J8)
* [Stacks Project, Tag 08JA](https://stacks.math.columbia.edu/tag/08JA)
* [Stacks Project, Tag 0A98](https://stacks.math.columbia.edu/tag/0A98)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.Cohomology.ModuleSections

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u}
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]

/-- **Morphisms out of the structure sheaf are global hypercohomology classes.** For an object
`Z` of `D(O)` the group `H⁰(C, Z)` is the group of morphisms `O ⟶ Z` in `D(O)`, since
`H⁰(C, RSheafHom(O, Z)) = Hom(O, Z)` and `RSheafHom(O, Z) ≅ Z`. -/
def derivedStructureSheafGlobalSectionsEquiv
    (Z : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))) :
    ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
        ((derivedModuleGlobalSections X).obj Z) : Type u) ≃+
      (derivedStructureSheaf X ⟶ Z) :=
  (((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).mapIso
        ((derivedModuleGlobalSections X).mapIso
          (derivedStructureSheafHomIso X Z).symm)).addCommGroupIsoToAddEquiv).trans
    (derivedSheafHomGlobalSectionsEquiv X (derivedStructureSheaf X) Z)

/-- **The section corresponding to `id_K`.** For an object `K` of `D(O)` this is the morphism
`O ⟶ RSheafHom(K, K)` which the identifications `Hom(O, RSheafHom(K, K)) = H⁰(C, RSheafHom(K, K))`
and `H⁰(C, RSheafHom(K, K)) = Hom(K, K)` carry to the identity of `K`. -/
def derivedIdentitySection
    (K : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))) :
    derivedStructureSheaf X ⟶ ((derivedSheafHomBifunctor X).obj (op K)).obj K :=
  derivedStructureSheafGlobalSectionsEquiv X (((derivedSheafHomBifunctor X).obj (op K)).obj K)
    ((derivedSheafHomGlobalSectionsEquiv X K K).symm (𝟙 K))

omit [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u}
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
    (ComplexShape.up ℤ)]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).obj A).Additive] in
/-- **`derivedIdentitySection` is the section corresponding to `id_K`.** It is the class of the
identity of `K` under the identification of the global sections of `RSheafHom(K, K)` with the
endomorphisms of `K` ([Stacks, Tag 08JA]). -/
theorem derivedIdentitySection_eq
    (K : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))) :
    derivedIdentitySection X K =
      derivedStructureSheafGlobalSectionsEquiv X
        (((derivedSheafHomBifunctor X).obj (op K)).obj K)
          ((derivedSheafHomGlobalSectionsEquiv X K K).symm (𝟙 K)) :=
  rfl

/-- **The evaluation map.** For an object `K` of `D(O)` with dual `K^∨ = RSheafHom(K, O)` the
evaluation is the morphism

`ε : K^∨ ⊗^L_O K ⟶ O`

that corresponds to the identity of `K^∨`, since morphisms `K^∨ ⊗^L_O K ⟶ O` are morphisms
`K^∨ ⟶ RSheafHom(K, O) = K^∨`. It exists for every object of `D(O)`. -/
@[stacks 0FPU "evaluation"]
def derivedDualEvaluation
    (K : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))) :
    ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj (derivedDual X K)).obj K ⟶
      derivedStructureSheaf X :=
  derivedCurryHomEquiv X (derivedDual X K) K (derivedStructureSheaf X) (𝟙 (derivedDual X K))

/-- **The evaluation map corresponds to the identity of `K^∨`** under the bijection
`Hom(K^∨, RSheafHom(K, O)) ≃ Hom(K^∨ ⊗^L_O K, O)`. -/
theorem derivedDualEvaluation_eq
    (K : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))) :
    derivedDualEvaluation X K =
      derivedCurryHomEquiv X (derivedDual X K) K (derivedStructureSheaf X)
        (𝟙 (derivedDual X K)) :=
  rfl

/-- The bijection `Hom(A, K^∨) ≃ Hom(A ⊗ᴸ K, O)` takes `c` to `c ⊗ 1` followed by the evaluation. -/
@[stacks 08J8 "the bijection at the dual"]
theorem derivedCurryHomEquiv_derivedDual_apply
    {A : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))}
    (K : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    (c : A ⟶ derivedDual X K) :
    derivedCurryHomEquiv X A K (derivedStructureSheaf X) c =
      ((DCAG.SheafOfModules.derivedTensorProductFunctor X).map c).app K ≫
        derivedDualEvaluation X K := by
  rw [derivedCurryHomEquiv_apply, derivedSheafHomCounit_eq, derivedDualEvaluation_eq]

/-- **The coevaluation map.** For an object `K` of `D(O)` whose comparison

`K ⊗^L_O K^∨ ⟶ RSheafHom(K, K)`

is an isomorphism, the coevaluation is the morphism `η : O ⟶ K ⊗^L_O K^∨` corresponding to
`id_K`, that is, `derivedIdentitySection` followed by the inverse of the comparison.

For a perfect `K` the comparison is an isomorphism, by
`AlgebraicGeometry.RingedSite.isIso_derivedTensorDualToSheafHom_of_isPerfect`. For a perfect object
on a ringed space see `DCAG.SheafOfModules.derivedDualCoevaluation`. -/
def derivedDualCoevaluation
    (K : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    (h : IsIso (derivedTensorDualToSheafHom X
      (DCAG.SheafOfModules.canonicalDerivedTensorProduct X) K K)) :
    derivedStructureSheaf X ⟶
      ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj K).obj (derivedDual X K) :=
  haveI := h
  derivedIdentitySection X K ≫
    inv (derivedTensorDualToSheafHom X
      (DCAG.SheafOfModules.canonicalDerivedTensorProduct X) K K)

/-- **The coevaluation map corresponds to `id_K`.** Composed with the comparison
`K ⊗^L_O K^∨ ⟶ RSheafHom(K, K)` it is the section corresponding to the identity of `K`. -/
theorem derivedDualCoevaluation_comp
    (K : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    (h : IsIso (derivedTensorDualToSheafHom X
      (DCAG.SheafOfModules.canonicalDerivedTensorProduct X) K K)) :
    derivedDualCoevaluation X K h ≫
        derivedTensorDualToSheafHom X
          (DCAG.SheafOfModules.canonicalDerivedTensorProduct X) K K =
      derivedIdentitySection X K := by
  have := h
  change (derivedIdentitySection X K ≫
      inv (derivedTensorDualToSheafHom X
        (DCAG.SheafOfModules.canonicalDerivedTensorProduct X) K K)) ≫
      derivedTensorDualToSheafHom X
        (DCAG.SheafOfModules.canonicalDerivedTensorProduct X) K K =
    derivedIdentitySection X K
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end AlgebraicGeometry.RingedSite

end
