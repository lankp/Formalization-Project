/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/PseudoCoherentMorphism/SyntomicLocalAtSource.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Descent.Morphisms.SyntomicScheme
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentMorphism.Composition
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentMorphism.FinitePresentation
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Comp
public import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Properties

/-!
# Pseudo-coherent morphisms and syntomic morphisms

## Main results

* `AlgebraicGeometry.PseudoCoherent.respectsLeft_syntomic`: the composite of a syntomic and a
  pseudo-coherent morphism is pseudo-coherent.

## References

* [Stacks Project, Tag 0681](https://stacks.math.columbia.edu/tag/0681)
* [Stacks Project, Tag 0695](https://stacks.math.columbia.edu/tag/0695)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The composite of a syntomic morphism and a pseudo-coherent morphism is pseudo-coherent. -/
theorem PseudoCoherent.respectsLeft_syntomic :
    MorphismProperty.RespectsLeft (@PseudoCoherent.{u} : MorphismProperty Scheme.{u})
      (@Syntomic.{u} : MorphismProperty Scheme.{u}) where
  precomp i hi f hf := by
    have : Flat i := flat hi
    have : LocallyOfFinitePresentation i := locallyOfFinitePresentation hi
    have : PseudoCoherent f := hf
    exact inferInstance

end AlgebraicGeometry
