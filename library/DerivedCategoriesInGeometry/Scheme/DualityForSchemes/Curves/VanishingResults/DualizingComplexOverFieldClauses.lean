/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/DualizingComplexOverFieldClauses.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Curves.VanishingResults.DualizingComplex
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Curves.VanishingResults.DualizingSheafDuality
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperOverField.Duality
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperOverField.DualizingComplex
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperOverFieldDuality
public import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs
public import SchemeTheory.CohomologyOfSchemes.Coherent.Depth
import Preliminaries.Tags.StacksAttribute

/-!
# The dualizing complex `f^×𝒪_{Spec k}` of a proper scheme of dimension at most one

Let `X` be a proper scheme of dimension at most one over a field `k`, with structure morphism
`f : X ⟶ Spec k`, and let

  `ω_X^• = f^×(𝒪_{Spec k}) = a(𝒪_{Spec k})`

be the value at `𝒪_{Spec k}` of the right adjoint `a` of `Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_{Spec k})`
([Stacks, Tag 0A9E]), which is `DCAG.Duality.dualizingComplexOverField f`, and let
`ω_X = H^{-1}(ω_X^•)`, which is `DCAG.Duality.dualizingSheafOverField f`. This file proves, for
this complex, that it is a dualizing complex and clauses (1)–(4) of [Stacks, Tag 0BS2].

## Main results

* `DCAG.Duality.isDualizingComplex_dualizingComplexOverField` — `ω_X^•` is a dualizing complex.

## Implementation notes

The proofs follow the source: `ω_X^•` is the complex of [Stacks, Tag 0FVV], which is a dualizing
complex whose cohomology lives in degrees `[-dim X, 0]`, whose module `H^{-dim X}(ω_X^•)` is
coherent with property `(S₂)` and supported on the components of dimension `dim X`, and whose
stalks at closed points have depth-controlled cohomology. With `dim X ≤ 1` these read as clauses
(1)–(3):

* when `dim X = 1`, `ω_X = H^{-1}(ω_X^•)` is the module of [Stacks, Tag 0FVV], and on a scheme
  of dimension at most one, property `(S₂)` is Cohen--Macaulayness, since the support of every
  stalk has dimension at most one;
* when `dim X ≤ 0` (this includes `X = ∅`), `ω_X = 0` by the degree bound, and `X` has no
  irreducible component of dimension `1`.

The stalk `H^0(ω_{X,x}^•)` of clause (3) is written as the stalk at `x` of the cohomology sheaf
`H^0(ω_X^•)`, as in part (4) of [Stacks, Tag 0FVV]; the stalk functor is exact, so the two agree.

## References

* [Stacks Project, Tag 0BS2](https://stacks.math.columbia.edu/tag/0BS2)
* [Stacks Project, Tag 0FVV](https://stacks.math.columbia.edu/tag/0FVV)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for `R`-modules.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Duality

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]

/-- **`ω_X^• = f^×(𝒪_{Spec k})` is a dualizing complex** on a proper scheme over a field
([Stacks, Tag 0FVV]). -/
@[stacks 0BS2 "the existence assertion: ω_X^• = f^× O_{Spec k} is a dualizing complex"]
theorem isDualizingComplex_dualizingComplexOverField :
    letI := LocallyOfFiniteType.isLocallyNoetherian f
    IsDualizingComplex (dualizingComplexOverField f).obj :=
  isDualizingComplex_relativeDualizingComplex_of_isProper f

end DCAG.Duality

end
