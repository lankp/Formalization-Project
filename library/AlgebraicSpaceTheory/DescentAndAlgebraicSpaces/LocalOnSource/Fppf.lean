/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/LocalOnSource/Fppf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.LocalOnSource.TopologyTransfer
public import SchemeTheory.Descent.LocalOnSourceTopologies.Fppf

/-!
# Morphisms locally of finite presentation are fppf local on the source

## Main results

* `AlgebraicGeometry.Space.isLocallyOfFinitePresentation_isLocalAtSource_fppf`: being locally of
  finite presentation is fppf local on the source.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 06EV.** Being locally of finite presentation is local on the source for the fppf
topology on the algebraic spaces over `S`. -/
@[stacks 06EV]
instance isLocallyOfFinitePresentation_isLocalAtSource_fppf :
    MorphismProperty.IsLocalAtSource
      (fun ⦃F G : AlgebraicSpaces B S hS⦄ (f : F ⟶ G) ↦
        IsLocallyOfFinitePresentation B S hS f.hom)
      (Topology.fppf.precoverage.{u, v} B S hS) := by
  let : MorphismProperty.IsLocalAtSource
      (@LocallyOfFinitePresentation.{u} : MorphismProperty Scheme.{u})
      (Topology.schemePrecoverage .fppf) := locallyOfFinitePresentation_isLocalAtSource
  exact Topology.isLocalAtSource_of_schemes B S hS .fppf
    (Topology.hasCoveringStability_fppf B S hS) _
    LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget

end AlgebraicGeometry.Space

end
