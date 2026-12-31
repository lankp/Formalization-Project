/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Germs/EtaleLocalDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Preliminaries.Topology.Dimension.OpenGeneralizingMap
public import SchemeTheory.Descent.EtaleLocal.Fiber

/-!
# Étale morphisms preserve the local dimension

`AlgebraicGeometry.topologicalKrullDimAt_eq_of_etale`: an étale morphism of schemes `f : U ⟶ V`
preserves the local Krull dimension, `dim_u U = dim_{f u} V`.

## References

* [Stacks Project, Tag 04N4](https://stacks.math.columbia.edu/tag/04N4)
-/

@[expose] public section

universe u

namespace AlgebraicGeometry

/-- An étale morphism preserves the local Krull dimension at a point. -/
@[stacks 04N4]
theorem topologicalKrullDimAt_eq_of_etale
    {U V : Scheme.{u}} (f : U ⟶ V) [Etale f] (u : U) :
    topologicalKrullDimAt U u = topologicalKrullDimAt V (f u) := by
  have hinj : ∀ ⦃x y : U⦄, x ⤳ y → f x = f y → x = y := fun x y hxy hEq ↦
    (f.isDiscrete_preimage_singleton (f x)).eq_of_specializes hxy (by simp) (by simp [hEq])
  exact Topology.topologicalKrullDimAt_eq_of_isOpenMap_of_generalizingMap f f.continuous
    f.isOpenMap (Flat.generalizingMap f) hinj u

end AlgebraicGeometry
