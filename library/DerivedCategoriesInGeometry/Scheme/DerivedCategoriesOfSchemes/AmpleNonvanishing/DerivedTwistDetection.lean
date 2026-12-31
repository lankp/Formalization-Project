/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleNonvanishing/DerivedTwistDetection.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AmpleNonvanishing.TwistedSectionChart
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Localization.FiniteProducts
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.MoreOnAlgebra.DerivedCategory.HomFromSingleNonzero
public import Preliminaries.MoreOnAlgebra.DerivedCategory.IsZero
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import SchemeTheory.PropertiesOfSchemes.AmpleGlobalGeneration.Twist

/-!
# The negative tensor powers of an ample module detect the bounded-below part of `D_QCoh(𝒪_X)`

Let `X` be a scheme with an ample invertible `𝒪_X`-module `L`. A bounded-below object `K` of
`D_QCoh(𝒪_X)` is zero if every morphism `L ^⊗ (-p)[-j] ⟶ K` with `p ≥ 0` vanishes.

## Main results

* `DCAG.AmpleNonvanishingChart.homTensorPowModuleNegOfUnitHom`,
  `DCAG.AmpleNonvanishingChart.homTensorPowModuleNegOfUnitHom_ne_zero`: the untwisting of a
  morphism `𝒪_X ⟶ F ⊗ L ^⊗ p` into a morphism `L ^⊗ (-p) ⟶ F`, and its nonvanishing.
-/

@[expose] public noncomputable section

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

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

/-- The untwisting of a morphism `𝒪_X ⟶ F ⊗ L ^⊗ p` into a morphism `L ^⊗ (-p) ⟶ F`. Tensor the
morphism on the right with `L ^⊗ (-p)` and cancel the twist by
`DCAG.AmpleGlobalGeneration.twistCancelIso`. -/
def homTensorPowModuleNegOfUnitHom (g : 𝟙_ X.Modules ⟶ F ⊗ tensorPowModule X L p) :
    tensorPowModule X L (-p) ⟶ F :=
  (λ_ (tensorPowModule X L (-p))).inv ≫
    (MonoidalCategory.tensorRight (tensorPowModule X L (-p))).map g ≫
    (DCAG.AmpleGlobalGeneration.twistCancelIso L F p).hom

/-- The untwisting of a nonzero morphism is nonzero. Tensoring on the right with the invertible
module `L ^⊗ (-p)` is an equivalence, hence faithful, and the two outer factors of the untwisting
are isomorphisms. -/
theorem homTensorPowModuleNegOfUnitHom_ne_zero
    (g : 𝟙_ X.Modules ⟶ F ⊗ tensorPowModule X L p) (hg : g ≠ 0) :
    homTensorPowModuleNegOfUnitHom L F p g ≠ 0 := by
  intro h
  have := DCAG.AmpleGlobalGeneration.isEquivalence_tensorRight (tensorPowModule X L (-p))
  refine hg ((MonoidalCategory.tensorRight (tensorPowModule X L (-p))).map_injective ?_)
  rw [Functor.map_zero, homTensorPowModuleNegOfUnitHom] at *
  simpa using h

end Untwist

end DCAG.AmpleNonvanishingChart
