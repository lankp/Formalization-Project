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
# Exact functors preserve complexes that are bounded above

Let `F` be an exact functor between abelian categories. Its extension to the derived categories
commutes with cohomology, so it maps objects with zero cohomology in the degrees `> n` to such
objects.

## Main results

* `isLE_obj_mapDerivedCategory`: `F.mapDerivedCategory.obj X` is `≤ n` if `X` is.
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
