/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/PseudoCoherentMorphism/EtaleLocalAtSource.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.MoreOnMorphisms.PseudoCoherentMorphism.SyntomicDescent
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale

/-!
# Pseudo-coherence is local on the source for the étale topology

## Main results

* `AlgebraicGeometry.PseudoCoherent.isLocalAtSource_etalePrecoverage`: pseudo-coherence of morphisms
  is local on the source for the étale topology.

## References

* [Stacks Project, Tag 02GQ](https://stacks.math.columbia.edu/tag/02GQ)
* [Stacks Project, Tag 0698](https://stacks.math.columbia.edu/tag/0698)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- Pseudo-coherence of morphisms of schemes is local on the source for the étale topology. -/
instance PseudoCoherent.isLocalAtSource_etalePrecoverage :
    MorphismProperty.IsLocalAtSource (@PseudoCoherent.{u} : MorphismProperty Scheme.{u})
      Scheme.etalePrecoverage :=
  MorphismProperty.IsLocalAtSource.of_le Scheme.etalePrecoverage_le_syntomicPrecoverage

end AlgebraicGeometry
