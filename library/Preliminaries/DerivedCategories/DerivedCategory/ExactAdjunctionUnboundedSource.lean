/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/ExactAdjunctionUnboundedSource.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.BaseChangeBoundedBelow
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowCoreflection
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The derived adjunction of an exact left adjoint, with an unbounded source

Let `L ⊣ R` be an adjunction between abelian categories `A` and `B` with enough injectives,
whose left adjoint `L` is exact. Then `L` acts on the unbounded derived categories, degreewise,
and the right adjoint has a total right derived functor `R⁺ : D⁺(B) ⥤ D⁺(A)` on the bounded
below derived categories. This file proves

`Hom_{D(B)}(L E, H) ≃ Hom_{D(A)}(E, R⁺ H)`

for *every* object `E` of the unbounded derived category `D(A)` and every bounded below object
`H` of `D⁺(B)`, the bijection being `a ↦ L(a) ≫ ε_H` with `ε` the counit of the adjunction
`L⁺ ⊣ R⁺` on `D⁺`. This is a form of Stacks 07A6.

## Implementation notes

The proof is a truncation argument. Choose `n` with both `H` and `R⁺ H` in `D^{≥ n}`, and let
`π : E ⟶ τ_{≥ n} E` be the truncation. Precomposition with `π` is a bijection onto morphisms
from `E` to any object of `D^{≥ n}` (`CategoryTheory.Triangulated.TStructure.descTruncGE`); and
precomposition with `L(π)` is a bijection onto morphisms from `L E` into `H`, because the cone
of `L(π)` is `L(τ_{< n} E)⟦1⟧` and `L`, being exact, keeps `τ_{< n} E` in `D^{≤ n - 1}`. Since
`τ_{≥ n} E` is bounded below, the adjunction on `D⁺` concludes.

## References

* [Stacks Project, Tag 07A6](https://stacks.math.columbia.edu/tag/07A6)
* [Stacks Project, Tag 07BE](https://stacks.math.columbia.edu/tag/07BE)
-/

@[expose] public noncomputable section

universe vA uA vB uB wA wB

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.Functor

variable {C : Type uA} [Category.{vA} C] [Abelian C] [HasDerivedCategory.{wA} C]
  {D : Type uB} [Category.{vB} D] [Abelian D] [HasDerivedCategory.{wB} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **An exact functor preserves boundedness above.** Its action on the derived category
commutes with cohomology, so the degrees in which the cohomology vanishes are unchanged. -/
theorem isLE_obj_mapDerivedCategory (X : DerivedCategory C) (n : ℤ) (hX : X.IsLE n) :
    (F.mapDerivedCategory.obj X).IsLE n := by
  rw [DerivedCategory.isLE_iff]
  intro i hi
  exact (F.map_isZero ((DerivedCategory.isLE_iff X n).1 hX i hi)).of_iso
    ((F.mapDerivedCategoryHomologyIso i).app X)

end CategoryTheory.Functor
