/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/DualizingSheafClauseFive.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; without the declarations that this
library does not need; docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Curves.VanishingResults.DualizingSheafDuality

/-!
# A module placed in degree $-1$

For a module $\mathcal{F}$ on a scheme, the object $\mathcal{F}[1]$ of the derived category lies in
degrees $\le -1$.

## Main results

* `DCAG.Duality.isLE_singleShiftOne`: $\mathcal{F}[1] \in D^{\le -1}(\mathcal{O}_X)$.

## References

* [Stacks Project, Tag 0BS2](https://stacks.math.columbia.edu/tag/0BS2)
-/

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace DCAG.Duality

/-- For an $\mathcal{O}_X$-module $\mathcal{F}$, the shift $\mathcal{F}[1]$ lies in degrees $\le
-1$. -/
theorem isLE_singleShiftOne {X : Scheme.{u}} (F : X.Modules) :
    DerivedCategory.TStructure.t.IsLE
      (((DerivedCategory.singleFunctor X.Modules 0).obj F)⟦(1 : ℤ)⟧) (-1) :=
  DerivedCategory.TStructure.t.isLE_shift _ 0 1 (-1) (by simp)

end DCAG.Duality

end
