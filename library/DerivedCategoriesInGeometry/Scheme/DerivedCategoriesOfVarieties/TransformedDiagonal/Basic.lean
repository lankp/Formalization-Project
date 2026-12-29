/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/TransformedDiagonal/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Duality.TwistedInverseImage.QuasiCoherentPullback
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedTensor
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Perfect.DiagonalResolution
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Defs
public import Preliminaries.Tags.StacksAttribute

/-!
# Transforming a resolution of the diagonal by a functor on perfect complexes

Let `X` and `Y` be schemes over `Spec A` and let

`… → ℰ₁ ⊠ 𝒢₁ → ℰ₀ ⊠ 𝒢₀ → 𝒪_Δ → 0`

be a resolution of the structure sheaf of the diagonal of `X` whose positive-degree terms are
external tensor products of finite locally free modules. Given a functor
`F : D_perf(𝒪_X) ⥤ D_perf(𝒪_Y)`, replacing each second factor `𝒢ᵢ` by `F(𝒢ᵢ)` gives the complex

`… → ℰ₂ ⊠ F(𝒢₂) → ℰ₁ ⊠ F(𝒢₁) → ℰ₀ ⊠ F(𝒢₀)`

on `X ×_A Y`, where `⊠` is now the derived external tensor product. Its differentials are those
of the resolution, read through the identification of Hom groups that the Künneth formula and the
full faithfulness of `F` provide.

## Main definitions

* `AlgebraicGeometry.DiagonalResolution.boxTerm` and
  `AlgebraicGeometry.DiagonalResolution.boxDifferential`: the terms `ℰᵢ ⊠ 𝒢ᵢ` of a resolution of
  the diagonal and the differentials between them.

## Main results

* `AlgebraicGeometry.DiagonalResolution.boxDifferential_comp`: two consecutive differentials of a
  resolution of the diagonal compose to zero on the external tensor products.

## Implementation notes

The terms are indexed from zero, so the term with index `i` transforms the degree `i + 1` term of
the augmented resolution; degree zero of that resolution carries `𝒪_Δ` and plays no part here.

Everything is at the locally small derived category of `𝒪_X`-modules, the model at which
`DCAG.Duality.derivedPullback` and `DCAG.Duality.derivedTensor` are available for schemes.
Accordingly `perfectDerived` repeats the full subcategory of perfect objects at that model;
it uses the perfectness predicate `DCAG.Cohomology.PerfectComplexes.IsPerfect` of
`DCAG.Perfect.BoundedLocallyFreeComplexes.PerfectDerivedCategory`, which is itself pinned to
`CategoryTheory.HasDerivedCategory.standard` and so describes a different derived category.

The Künneth formula identifies `Hom(ℰᵢ ⊠ 𝒢ᵢ, ℰⱼ ⊠ 𝒢ⱼ)` with
`Hom(ℰᵢ, ℰⱼ) ⊗ Hom(𝒢ᵢ, 𝒢ⱼ)`, and likewise for the transformed terms; full faithfulness of `F`
identifies the second tensor factors. The composite identification is the data of a
`HomTransport`, whose compatibility with identities and composition is what makes the
transported differentials into a complex.

## References

* [Stacks Project, Tag 0G0A](https://stacks.math.columbia.edu/tag/0G0A)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for sheaves of modules on a small site.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits DCAG.Cohomology.PerfectComplexes

universe u

namespace AlgebraicGeometry

/-! ### The derived external tensor product -/

namespace DiagonalResolution

variable {A : Type u} [CommRing A] {X Y : Scheme.{u}} {f : X ⟶ Spec (.of A)}

/-! ### The external tensor products of a resolution of the diagonal -/

/-- The external tensor product `ℰᵢ ⊠ 𝒢ᵢ` of the two `i`-th factors of a resolution of the
diagonal, a module on `X ×_A X`. -/
abbrev boxTerm (R : DiagonalResolution f) (i : ℕ) : (pullback f f).Modules :=
  externalTensorProduct f f (R.left i) (R.right i)

/-- The differential `ℰᵢ₊₁ ⊠ 𝒢ᵢ₊₁ ⟶ ℰᵢ ⊠ 𝒢ᵢ` of a resolution of the diagonal, read through the
identifications of its terms with external tensor products. -/
def boxDifferential (R : DiagonalResolution f) (i : ℕ) : R.boxTerm (i + 1) ⟶ R.boxTerm i :=
  (R.termIso (i + 1)).inv ≫ R.complex.d (i + 2) (i + 1) ≫ (R.termIso i).hom

/-- Two consecutive differentials of a resolution of the diagonal compose to zero. -/
theorem boxDifferential_comp (R : DiagonalResolution f) (i : ℕ) :
    R.boxDifferential (i + 1) ≫ R.boxDifferential i = 0 := by
  rw [boxDifferential, boxDifferential, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
    R.complex.d_comp_d_assoc, zero_comp, comp_zero]

end DiagonalResolution

end AlgebraicGeometry

end
