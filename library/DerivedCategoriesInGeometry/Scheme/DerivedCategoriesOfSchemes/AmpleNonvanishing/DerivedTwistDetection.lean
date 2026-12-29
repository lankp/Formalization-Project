/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleNonvanishing/DerivedTwistDetection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AmpleNonvanishing.TwistedSectionChart
public import SchemeTheory.PropertiesOfSchemes.AmpleGlobalGeneration.Twist
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Equivalence
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.RingTheory.Finiteness.Projective
public import Preliminaries.MoreOnAlgebra.DerivedCategory.HomFromSingleNonzero
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import Preliminaries.Tags.StacksAttribute

/-!
# The negative tensor powers of an ample module detect the bounded-below part of `D_QCoh(𝒪_X)`

Let `X` be a scheme carrying an ample invertible `𝒪_X`-module `L`. This file proves that the
family `L ^⊗ (-p)`, `p ≥ 0`, detects the zero object among the objects of `D_QCoh(𝒪_X)` that are
**bounded below**: if every morphism `L ^⊗ (-p)[-j] ⟶ K` out of a shift of a negative tensor
power vanishes, and the cohomology sheaves of `K` are quasi-coherent and vanish below some
degree, then `K = 0`.

For bounded-below `K` no representation of `K` by a complex of quasi-coherent modules is needed:
`DerivedCategory.exists_hom_singleFunctor_ne_zero_of_isGE` produces a nonzero morphism out of the
lowest nonvanishing cohomology sheaf directly. The statement for all of `D_QCoh(𝒪_X)`, on a scheme
with affine diagonal, is
`DCAG.AmpleNonvanishingChart.isZero_of_forall_hom_tensorPowModule_neg_eq_zero`
(`Scheme/DerivedCategoriesOfSchemes/AmpleNonvanishing/DerivedQCohDetection.lean`).

## Main results

* `DCAG.AmpleNonvanishingChart.homTensorPowModuleNegOfUnitHom` and
  `DCAG.AmpleNonvanishingChart.homTensorPowModuleNegOfUnitHom_ne_zero` — the untwisting of a
  morphism `𝒪_X ⟶ F ⊗ L ^⊗ p` into a morphism `L ^⊗ (-p) ⟶ F`, and its nonvanishing.

## Implementation notes

The global sections of a sheaf of modules are a compatible family over all opens, while
[Stacks, Tag 0BQR]'s witness is a section over `⊤`. The bijection between the two is
`AlgebraicGeometry.Scheme.Modules.sectionsTopEquiv`. The
passage from a nonzero section to a nonzero morphism is made through `Nontrivial` rather than
through additivity of the bijections, none of which is recorded.

## References

* [Stacks Project, Tag 0BQR](https://stacks.math.columbia.edu/tag/0BQR)
* [Stacks Project, Tag 0A9V](https://stacks.math.columbia.edu/tag/0A9V)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category TopologicalSpace Opposite
open MonoidalCategory AlgebraicGeometry
open DCAG.Ample

universe u

namespace DCAG.AmpleNonvanishingChart

attribute [local instance] DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory
  DCAG.SectionRingGeometric.schemeTensorRightAdditive

/-! ### Untwisting a morphism out of `𝒪_X` -/

section Untwist

variable {X : Scheme.{u}} (L : X.Modules) [IsInvertibleModule X L] (F : X.Modules) (p : ℤ)

/-- **The untwisting of a morphism `𝒪_X ⟶ F ⊗ L ^⊗ p` into a morphism `L ^⊗ (-p) ⟶ F`.** Tensor
the morphism on the right with `L ^⊗ (-p)` and cancel the twist by
`DCAG.AmpleGlobalGeneration.twistCancelIso`. -/
def homTensorPowModuleNegOfUnitHom (g : 𝟙_ X.Modules ⟶ F ⊗ tensorPowModule X L p) :
    tensorPowModule X L (-p) ⟶ F :=
  (λ_ (tensorPowModule X L (-p))).inv ≫
    (MonoidalCategory.tensorRight (tensorPowModule X L (-p))).map g ≫
    (DCAG.AmpleGlobalGeneration.twistCancelIso L F p).hom

/-- **The untwisting of a nonzero morphism is nonzero.** Tensoring on the right with the
invertible module `L ^⊗ (-p)` is an equivalence, hence faithful, and the two outer factors of
the untwisting are isomorphisms. -/
theorem homTensorPowModuleNegOfUnitHom_ne_zero
    (g : 𝟙_ X.Modules ⟶ F ⊗ tensorPowModule X L p) (hg : g ≠ 0) :
    homTensorPowModuleNegOfUnitHom L F p g ≠ 0 := by
  intro h
  have := DCAG.AmpleGlobalGeneration.isEquivalence_tensorRight L (-p)
  refine hg ((MonoidalCategory.tensorRight (tensorPowModule X L (-p))).map_injective ?_)
  rw [Functor.map_zero, homTensorPowModuleNegOfUnitHom] at *
  simpa using h

end Untwist

end DCAG.AmpleNonvanishingChart

end
