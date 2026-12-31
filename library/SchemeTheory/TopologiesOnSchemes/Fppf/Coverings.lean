/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Fppf/Coverings.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Preliminaries.Tags.StacksAttribute

/-!
# Étale and Zariski coverings are fppf coverings

The statements are inclusions of precoverages. For Zariski coverings it is Mathlib's
`AlgebraicGeometry.Scheme.zariskiPrecoverage_le_fppfPrecoverage`.

## Main results

* `AlgebraicGeometry.Scheme.etalePrecoverage_le_fppfPrecoverage`

## References

* [Stacks Project, Tag 021N](https://stacks.math.columbia.edu/tag/021N)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme

/-- Every étale covering family is an fppf covering family. -/
@[stacks 021N "étale coverings"]
theorem etalePrecoverage_le_fppfPrecoverage :
    Scheme.etalePrecoverage ≤ Scheme.fppfPrecoverage :=
  Scheme.precoverage_mono fun _ _ f hf ↦ by
    let _ : Etale f := hf
    exact ⟨inferInstance, inferInstance⟩

add_to_stacks 021N "Zariski coverings" Scheme.zariskiPrecoverage_le_fppfPrecoverage

end AlgebraicGeometry.Scheme
