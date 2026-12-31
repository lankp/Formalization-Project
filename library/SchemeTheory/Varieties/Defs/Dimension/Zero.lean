/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Defs/Dimension/Zero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.RingTheory.Artinian.Module
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.PropertiesOfSchemes.Dimension

/-!
# Zero-dimensional schemes over a field

A zero-dimensional scheme of finite type over a field is finite over the field.

## Main results

* `AlgebraicGeometry.isFinite_of_finiteType_of_dimension_zero`: the structure morphism of a
  zero-dimensional scheme of finite type over a field is finite.

## References

* [Stacks Project, Tag 06LH](https://stacks.math.columbia.edu/tag/06LH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The structure morphism of a zero-dimensional scheme of finite type over a field is finite. -/
@[stacks 06LH "finiteness in the algebraic case"]
theorem isFinite_of_finiteType_of_dimension_zero
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f]
    (hdim : topologicalKrullDim X = 0) : IsFinite f := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsLocallyArtinian X := IsLocallyArtinian.of_topologicalKrullDim_le_zero hdim.le
  have : LocallyQuasiFinite f := locallyQuasiFinite_iff_isDiscrete_preimage_singleton.mpr
    fun _ ↦ IsDiscrete.univ.mono (Set.subset_univ _)
  exact IsFinite.of_locallyQuasiFinite f

end AlgebraicGeometry

end
