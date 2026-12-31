/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Smooth/SmoothLocusAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-!
# The smooth locus of a morphism of affine schemes

The smooth locus of `Spec A ⟶ Spec R` is the set `Algebra.smoothLocus R A` of the primes at which
`A` is formally smooth over `R`.

## Main results

* `AlgebraicGeometry.locallyOfFinitePresentation_specMap`,
  `AlgebraicGeometry.locallyOfFiniteType_specMap`: the morphism of an algebra of finite presentation
  (of finite type) is locally of finite presentation (of finite type).

## References

* [Stacks Project, Tag 00TB](https://stacks.math.columbia.edu/tag/00TB), smoothness of a ring map
  at a prime.
* [Stacks Project, Tag 00TF](https://stacks.math.columbia.edu/tag/00TF), openness of the smooth
  locus.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

/-- The morphism of affine schemes attached to an algebra of finite presentation is locally of
finite presentation (Stacks 01TQ). -/
instance locallyOfFinitePresentation_specMap [Algebra.FinitePresentation R A] :
    LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap R A))) :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.finitePresentation_algebraMap.mpr ‹_›)

/-- The morphism of affine schemes attached to an algebra of finite type is locally of finite
type (Stacks 01T2). -/
instance locallyOfFiniteType_specMap [Algebra.FiniteType R A] :
    LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap R A))) :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr ‹_›)

end AlgebraicGeometry
