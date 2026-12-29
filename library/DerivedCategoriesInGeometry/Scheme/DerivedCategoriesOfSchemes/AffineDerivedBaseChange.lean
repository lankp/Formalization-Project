/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineDerivedBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedGlobalSections
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology
public import Preliminaries.MoreOnAlgebra.HomotopyCategory.QuasiIsoAlongExactFunctor
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.LerayForDerivedSections
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedPullback
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Limits.PseudoCoherent.FiniteFreeLift
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.AdjunctionUnconditional

/-!
# Derived global sections on an affine scheme commute with base change

Let `φ : R ⟶ R'` be a homomorphism of commutative rings, `g = Spec φ : Spec R' ⟶ Spec R`, and let
`P` be an object of `D(𝒪_{Spec R})` whose cohomology sheaves are quasi-coherent. Then

`RΓ(Spec R, P) ⊗_R^𝐋 R' ≅ RΓ(Spec R', Lg^*P)`

in `D(R')`, by the canonical map: the derived base-change map adjoint to

`RΓ(Spec R, P) ⟶ RΓ(Spec R, Rg_* Lg^*P) = φ^* RΓ(Spec R', Lg^*P)`,

the image of the unit of `Lg^* ⊣ Rg_*` followed by the Leray identification
`AlgebraicGeometry.derivedGlobalSectionsOverDerivedPushforwardRestrictScalarsIso`.

## Implementation notes

The geometric declarations take all four derived categories at `HasDerivedCategory.standard`,
scoped to each declaration by `attribute [local instance 10000] HasDerivedCategory.standard in`:
the Leray identification for the derived pushforward,
`AlgebraicGeometry.derivedGlobalSectionsOverDerivedPushforwardRestrictScalarsIso`, is only stated
there (a binder `[HasDerivedCategory X.Modules]` is not found for the ringed-space spelling
`SheafOfModules (structureSheafRing X.toSheafedSpace)` in which `Rg_*` and `Lg^*` are stated),
and `DCAG.DerivedInverseLimit.derivedBaseChangeComparison` is only stated at the standard
model on module categories.

## References

* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
* [Stacks Project, Tag 08DW](https://stacks.math.columbia.edu/tag/08DW)
* [Stacks Project, Tag 0D5W](https://stacks.math.columbia.edu/tag/0D5W)
* [Stacks Project, Tag 0CTE](https://stacks.math.columbia.edu/tag/0CTE)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe w₁ w₂ w₃ w₄ u

namespace CategoryTheory.Adjunction

variable {C C' D D' : Type*} [Category C] [Category C'] [Category D] [Category D']

/-- For an adjunction `T ⊣ E` whose counit is invertible at `X`, the functor `E` is bijective on
morphisms out of `X`: `E.map f` is the adjoint transpose of `ε_X ≫ f`. -/
theorem bijective_map_of_isIso_counit_app {T : D ⥤ C} {E : C ⥤ D} (a : T ⊣ E) (X Z : C)
    [IsIso (a.counit.app X)] : Function.Bijective (fun f : X ⟶ Z => E.map f) := by
  have h : (fun f : X ⟶ Z => E.map f) =
      (a.homEquiv _ _) ∘ (fun f : X ⟶ Z => a.counit.app X ≫ f) := by
    funext f
    simp [Adjunction.homEquiv_unit]
  rw [h]
  exact (a.homEquiv _ _).bijective.comp ((isIso_iff_coyoneda_map_bijective _).1 inferInstance Z)

end CategoryTheory.Adjunction

end
