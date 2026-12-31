/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/PseudoCoherentMorphism/FinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.MoreOnMorphisms.Morphisms.PseudoCoherent

/-!
# Pseudo-coherence of flat morphisms locally of finite presentation

## Main results

* `AlgebraicGeometry.pseudoCoherent_of_flat_of_locallyOfFinitePresentation`: a flat morphism locally
  of finite presentation is pseudo-coherent.

## References

* [Stacks Project, Tag 0695](https://stacks.math.columbia.edu/tag/0695)
* [Stacks Project, Tag 067J](https://stacks.math.columbia.edu/tag/067J)
-/

@[expose] public noncomputable section

open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-- A flat morphism of schemes locally of finite presentation is pseudo-coherent. -/
@[stacks 0695]
instance pseudoCoherent_of_flat_of_locallyOfFinitePresentation {X S : Scheme.{u}} (f : X ⟶ S)
    [Flat f] [LocallyOfFinitePresentation f] : PseudoCoherent f := by
  rw [HasRingHomProperty.iff_appLE (P := @PseudoCoherent)]
  exact fun V U e ↦ RingHom.PseudoCoherent.of_flat_of_finitePresentation
    (HasRingHomProperty.appLE @Flat f ‹_› V U e)
    (HasRingHomProperty.appLE @LocallyOfFinitePresentation f ‹_› V U e)

end AlgebraicGeometry
