/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FppfSourceLocalityFiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.LocalOnSource.TopologyTransfer
public import SchemeTheory.MorphismsOfSchemes.FppfSourceLocality

/-!
# Morphisms locally of finite type are fppf local on the source

## Main results

* `AlgebraicGeometry.Space.isLocallyOfFiniteType_isLocalAtSource_fppf`: being locally of finite
  type is fppf local on the source.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 06EW.** Being locally of finite type is local on the source for the fppf topology on
the algebraic spaces over `S`. -/
@[stacks 06EW]
instance isLocallyOfFiniteType_isLocalAtSource_fppf :
    MorphismProperty.IsLocalAtSource
      (fun ⦃F G : AlgebraicSpaces B S hS⦄ (f : F ⟶ G) ↦
        IsLocallyOfFiniteType B S hS f.hom)
      (Topology.precoverage.{u, v} .fppf B S hS) :=
  have : MorphismProperty.IsLocalAtSource @LocallyOfFiniteType.{u}
      (Topology.schemePrecoverage .fppf) :=
    inferInstanceAs (MorphismProperty.IsLocalAtSource @LocallyOfFiniteType.{u}
      Scheme.fppfPrecoverage)
  Topology.isLocalAtSource_of_schemes B S hS .fppf (Topology.hasCoveringStability_fppf B S hS)
    (@LocallyOfFiniteType.{u})
    LocallyOfFiniteType.isEtaleLocalOnSourceAndTarget

end AlgebraicGeometry.Space

end
