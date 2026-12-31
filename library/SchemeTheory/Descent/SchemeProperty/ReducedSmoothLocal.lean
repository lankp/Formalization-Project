/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/SchemeProperty/ReducedSmoothLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.LocalProperties.Reduced

/-!
# Reducedness is étale local

## Main results

* `AlgebraicGeometry.isReduced_isLocal_etale`: being reduced is local in the étale topology.

## References

* [Stacks Project, Tag 034E](https://stacks.math.columbia.edu/tag/034E)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- Being reduced is local for étale coverings of schemes. -/
instance isReduced_isLocal_etale :
    ObjectProperty.IsLocal (fun X : Scheme.{u} ↦ IsReduced X)
      Scheme.etalePrecoverage :=
  ObjectProperty.IsLocal.of_le
    (Scheme.precoverage_mono (P := (@Etale.{u} : MorphismProperty Scheme.{u}))
      (Q := (@Smooth.{u} : MorphismProperty Scheme.{u})) (fun _ _ f hf ↦ by
      have : Etale f := hf
      exact inferInstance))

end AlgebraicGeometry
