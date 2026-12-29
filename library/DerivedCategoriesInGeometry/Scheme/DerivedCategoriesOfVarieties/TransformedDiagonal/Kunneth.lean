/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/TransformedDiagonal/Kunneth.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.TransformedDiagonal.Terms
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import SchemeTheory.MorphismsOfSchemes.ResolutionsAndBounds.ExternalTensorFunctorial

/-!
# The Hom identification behind the transformed resolution of the diagonal

Let `X` and `Y` be schemes over `Spec A`, let

`… → ℰ₁ ⊠ 𝒢₁ → ℰ₀ ⊠ 𝒢₀ → 𝒪_Δ → 0`

be a resolution of the diagonal of `X` by external tensor products of finite locally free
modules, and let `F : D_perf(𝒪_X) ⥤ D_perf(𝒪_Y)`. The complex

`… → ℰ₂ ⊠ F(𝒢₂) → ℰ₁ ⊠ F(𝒢₁) → ℰ₀ ⊠ F(𝒢₀)`

of [Stacks, Tag 0G0A] has for differentials those of the resolution, read through an
identification of the Hom group `Hom(ℰᵢ ⊠ 𝒢ᵢ, ℰⱼ ⊠ 𝒢ⱼ)` with `Hom(ℰᵢ ⊠ F(𝒢ᵢ), ℰⱼ ⊠ F(𝒢ⱼ))`.
This file constructs such an identification, compatible with identities and with composition,
from Künneth data on pure maps.

A pair of maps `a : ℰᵢ ⟶ ℰⱼ` and `b : 𝒢ᵢ ⟶ 𝒢ⱼ` of factors gives `a ⊠ b : ℰᵢ ⊠ 𝒢ᵢ ⟶ ℰⱼ ⊠ 𝒢ⱼ`
on `X ×_A X` and `a ⊠ F(b) : ℰᵢ ⊠ F(𝒢ᵢ) ⟶ ℰⱼ ⊠ F(𝒢ⱼ)` on `X ×_A Y`, and both assignments are
extended additively to formal integral combinations of such pairs. The Künneth data say that
both extensions are surjective and that they have the same kernel; the identification of Hom
groups is then the isomorphism of the two quotients.

## Main definitions

* `AlgebraicGeometry.DiagonalResolution.boxPairing` and
  `AlgebraicGeometry.DiagonalResolution.transformedPairing`: the additive extensions of
  `(a, b) ↦ a ⊠ b` and of `(a, b) ↦ a ⊠ F(b)` to formal integral combinations of pairs.

## References

* [Stacks Project, Tag 0FXZ](https://stacks.math.columbia.edu/tag/0FXZ)
* [Stacks Project, Tag 0G08](https://stacks.math.columbia.edu/tag/0G08)
* [Stacks Project, Tag 0G0A](https://stacks.math.columbia.edu/tag/0G0A)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for `R`-modules.
-- `D(R)` for sheaves of modules on a small site.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits DCAG.Cohomology.PerfectComplexes

universe u

namespace AlgebraicGeometry

/-! ### Functoriality of the derived external tensor product -/

namespace DiagonalResolution

variable {A : Type u} [CommRing A] {X Y : Scheme.{u}} {f : X ⟶ Spec (.of A)}
  (R : DiagonalResolution f) (g : Y ⟶ Spec (.of A))

/-! ### The two pairings -/

/-- A pair of a map of first factors and a map of second factors, from index `i` to index `j`:
the data a pure map on either side is attached to. -/
abbrev FactorPair (i j : ℕ) : Type u :=
  (R.left i ⟶ R.left j) × (R.right i ⟶ R.right j)

/-- **The additive extension of `(a, b) ↦ a ⊠ b`**, from formal integral combinations of pairs
of maps of factors to maps `ℰᵢ ⊠ 𝒢ᵢ ⟶ ℰⱼ ⊠ 𝒢ⱼ` on `X ×_A X`. -/
def boxPairing (i j : ℕ) :
    FreeAbelianGroup (R.FactorPair i j) →+ (R.boxTerm i ⟶ R.boxTerm j) :=
  FreeAbelianGroup.lift fun p ↦ externalTensorProductMap f f p.1 p.2

end DiagonalResolution

end AlgebraicGeometry

end
