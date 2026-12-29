/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Defs/Dimension/Zero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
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

A scheme locally of finite type over a field and of dimension zero is a disjoint union of
spectra of finite-dimensional local Artinian algebras. If the scheme is also quasi-compact,
then it is affine and its structure morphism is finite.

## Main results

* `AlgebraicGeometry.isFinite_of_finiteType_of_dimension_zero` proves finiteness of the
  structure morphism in the algebraic case.

## Implementation notes

The given morphism to `Spec k` is retained in the decomposition: the displayed isomorphism is an
isomorphism over `Spec k`. Finite-dimensionality is expressed by `Module.Finite`. Following the
finite-type convention for schemes over a field, "locally algebraic" is `LocallyOfFiniteType`,
while "algebraic" additionally assumes `QuasiCompact`. The indexing type of the coproduct is the
set of points of the scheme and the summand rings are its stalks, matching the canonical
dimension-zero decomposition.

## References

* [Stacks Project, Tag 06LH](https://stacks.math.columbia.edu/tag/06LH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- A scheme locally of finite type over a field and of dimension zero has locally quasi-finite
structure morphism, its fibres being discrete. -/
private lemma locallyQuasiFinite_of_dimension_zero
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] (hdim : topologicalKrullDim X = 0) :
    LocallyQuasiFinite f := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsLocallyArtinian X := IsLocallyArtinian.of_topologicalKrullDim_le_zero hdim.le
  exact locallyQuasiFinite_iff_isDiscrete_preimage_singleton.mpr fun _ ↦
    IsDiscrete.univ.mono (Set.subset_univ _)

/-- The structure morphism of a zero-dimensional scheme of finite type over a field is finite. -/
private lemma isFinite_toSpec_of_dimension_zero
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f]
    (hdim : topologicalKrullDim X = 0) : IsFinite f := by
  have := locallyQuasiFinite_of_dimension_zero k f hdim
  exact IsFinite.of_locallyQuasiFinite f

/-- The structure morphism of a zero-dimensional scheme of finite type over a field is finite. -/
@[stacks 06LH "finiteness in the algebraic case"]
theorem isFinite_of_finiteType_of_dimension_zero
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f]
    (hdim : topologicalKrullDim X = 0) : IsFinite f :=
  isFinite_toSpec_of_dimension_zero k f hdim

end AlgebraicGeometry

end
