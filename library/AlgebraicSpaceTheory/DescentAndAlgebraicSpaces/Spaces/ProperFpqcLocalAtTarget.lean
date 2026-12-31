/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ProperFpqcLocalAtTarget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Fpqc.UniversallyClosed
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FiniteTypeFpqcLocalAtTarget
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SeparatedFpqcLocalAtTarget

/-!
# Proper morphisms are fpqc local on the base

## Main results

* `AlgebraicGeometry.Space.proper_isLocalAtTarget_fpqc`,
  `AlgebraicGeometry.Space.proper_isLocalAtTarget_fppf`: being proper is fpqc and fppf local on the
  base.
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry.Space

universe u v

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 0422.** Being proper is local on the base for the fpqc topology on the algebraic
spaces over `S`. See also [SGA, 1 VIII 4.8], [SGA, 4 IV 8.5.5]. -/
@[stacks 0422]
instance proper_isLocalAtTarget_fpqc :
    (properProperty B S hS).IsLocalAtTarget
      (Topology.precoverage.{u, v} .fpqc B S hS) :=
  properProperty_isLocalAtTarget B S hS
    (separated_isLocalAtTarget_fpqc B S hS)
    (isFiniteType_isLocalAtTarget_fpqc B S hS)
    (universallyClosed_isLocalAtTarget_fpqc B S hS)

/-- Being proper is local on the base for the fppf topology on the algebraic spaces over `S`. See
also [SGA, 1 VIII 4.8], [SGA, 4 IV 8.5.5]. -/
instance proper_isLocalAtTarget_fppf :
    (properProperty B S hS).IsLocalAtTarget
      (Topology.fppf.precoverage.{u, v} B S hS) :=
  .of_le (fppfPrecoverage_le_fpqcPrecoverage B S hS)

end AlgebraicGeometry.Space

end
