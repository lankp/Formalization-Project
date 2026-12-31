/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteTypeFpqcLocalAtTarget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationBaseChange
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasiCompactFpqcLocalAtTarget
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalityFiniteness

/-!
# Morphisms of finite type are fpqc local on the base

## Main results

* `AlgebraicGeometry.Space.isFiniteType_isLocalAtTarget_fpqc`: being of finite type is fpqc local
  on the base.
* `AlgebraicGeometry.Space.isFiniteType_isLocalAtTarget_fppf`: being of finite type is fppf local
  on the base.
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry.Space

universe u v

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 041U.** Being of finite type is local on the base for the fpqc topology on the
algebraic spaces over `S`. -/
@[stacks 041U]
instance isFiniteType_isLocalAtTarget_fpqc :
    (finiteTypeProperty B S hS).IsLocalAtTarget
      (Topology.fpqc.precoverage.{u, v} B S hS) :=
  finiteTypeProperty_isLocalAtTarget B S hS
    (isLocallyOfFiniteType_isLocalAtTarget_fpqc B S hS)
    (quasiCompact_isLocalAtTarget_fpqc B S hS)

/-- Being of finite type is local on the base for the fppf topology on the algebraic spaces over
`S`. -/
instance isFiniteType_isLocalAtTarget_fppf :
    (finiteTypeProperty B S hS).IsLocalAtTarget
      (Topology.fppf.precoverage.{u, v} B S hS) :=
  .of_le (fppfPrecoverage_le_fpqcPrecoverage B S hS)

end AlgebraicGeometry.Space

end
