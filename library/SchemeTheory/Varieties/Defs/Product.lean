/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Defs/Product.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Composite
public import SchemeTheory.MoreOnGroupoidSchemes.Groupoids.OverField.Morphisms.Dimension
public import SchemeTheory.Varieties.Defs.Basic

/-!
# Products of varieties over an algebraically closed field

## Main results

* `AlgebraicGeometry.isVariety_pullback`: the fibre product of two varieties over an algebraically
  closed field is a variety.

## References

* [Stacks Project, Tag 05P3](https://stacks.math.columbia.edu/tag/05P3)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-- **Stacks Project, Tag 05P3.** The fibre product of two varieties over an
algebraically closed field is a variety. -/
@[stacks 05P3]
public instance isVariety_pullback (k : Type u) [Field k] [IsAlgClosed k]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    [IsVariety k f] [IsVariety k g] :
    IsVariety k (pullback.fst f g ≫ f) := by
  have : GeometricallyIrreducible f :=
    geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k X f
  have : GeometricallyReduced f := geometricallyReduced_of_isReduced f
  have : GeometricallyIntegral f :=
    GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible f
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian g
  constructor

end AlgebraicGeometry

end
