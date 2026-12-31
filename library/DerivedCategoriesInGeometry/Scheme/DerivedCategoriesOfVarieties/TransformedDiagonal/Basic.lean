/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/TransformedDiagonal/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Duality.TwistedInverseImage.QuasiCoherentPullback
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedTensor
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Perfect.DiagonalResolution
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import SchemeTheory.Descent.FpqcHomSheafRefinement
public import SchemeTheory.Descent.QuasiCoherent.TopologyComparison
public import SchemeTheory.EtaleCohomology.Topologies.Fpqc.FinerTopologies
public import SchemeTheory.MoreOnFlatness.PureModules.Purity

/-!
# The external tensor products in a resolution of the diagonal

Let `X` be a scheme over `Spec A` and `… → ℰ₁ ⊠ 𝒢₁ → ℰ₀ ⊠ 𝒢₀ → 𝒪_Δ → 0` a resolution of the diagonal
by external tensor products of finite locally free modules.

## Main definitions

* `AlgebraicGeometry.DiagonalResolution.boxTerm`: the module `ℰᵢ ⊠ 𝒢ᵢ`.
* `AlgebraicGeometry.DiagonalResolution.boxDifferential`: the differential between two of them.

## Main results

* `AlgebraicGeometry.DiagonalResolution.boxDifferential_comp`: two consecutive differentials compose
  to zero.

## References

* [Stacks Project, Tag 0FZ2](https://stacks.math.columbia.edu/tag/0FZ2)
-/

@[expose] public noncomputable section

-- The locally small models of the derived categories.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

namespace DiagonalResolution

variable {A : Type u} [CommRing A] {X Y : Scheme.{u}} {f : X ⟶ Spec (.of A)}

/-- The module `ℰᵢ ⊠ 𝒢ᵢ` on `X ×_A X`, the term of degree `i + 1` of the augmented resolution. -/
abbrev boxTerm (R : DiagonalResolution f) (i : ℕ) : (pullback f f).Modules :=
  externalTensorProduct f f (R.left i) (R.right i)

/-- The differential `ℰᵢ₊₁ ⊠ 𝒢ᵢ₊₁ ⟶ ℰᵢ ⊠ 𝒢ᵢ` of a resolution of the diagonal. -/
def boxDifferential (R : DiagonalResolution f) (i : ℕ) : R.boxTerm (i + 1) ⟶ R.boxTerm i :=
  (R.termIso (i + 1)).inv ≫ R.complex.d (i + 2) (i + 1) ≫ (R.termIso i).hom

/-- Two consecutive differentials of a resolution of the diagonal compose to zero. -/
theorem boxDifferential_comp (R : DiagonalResolution f) (i : ℕ) :
    R.boxDifferential (i + 1) ≫ R.boxDifferential i = 0 := by
  rw [boxDifferential, boxDifferential, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
    R.complex.d_comp_d_assoc, zero_comp, comp_zero]

end DiagonalResolution

end AlgebraicGeometry
