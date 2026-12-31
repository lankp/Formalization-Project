/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasiFiniteFpqcLocalAtTarget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcTargetLocalityTransfer
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasiCompactFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationBaseChange
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.FppfCoverings
public import SchemeTheory.Descent.EtaleLocal.QuasiFiniteLocalAtSource

/-!
# Quasi-finite morphisms are fpqc local on the base

## Main results

* `AlgebraicGeometry.Space.isLocallyQuasiFinite_isLocalAtTarget_fpqc`,
  `AlgebraicGeometry.Space.isQuasiFinite_isLocalAtTarget_fpqc`: being locally quasi-finite and
  being quasi-finite are fpqc local on the base.
* `AlgebraicGeometry.Space.isLocallyQuasiFinite_isLocalAtTarget_fppf`,
  `AlgebraicGeometry.Space.isQuasiFinite_isLocalAtTarget_fppf`: they are fppf local on the base.
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry.Space

universe u v

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 0427, locally quasi-finite morphisms.** Being locally quasi-finite is local on the
base for the fpqc topology on the algebraic spaces over `S`. -/
@[stacks 0427 "locally quasi-finite case"]
instance isLocallyQuasiFinite_isLocalAtTarget_fpqc :
    MorphismProperty.IsLocalAtTarget
      (fun ⦃X Y : AlgebraicSpaces B S hS⦄ (f : X ⟶ Y) ↦ IsLocallyQuasiFinite B S hS f.hom)
      (Topology.precoverage.{u, v} .fpqc B S hS) := by
  have := MorphismProperty.IsStableUnderBaseChange.inf
    (P := (@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}))
    (Q := (@LocallyQuasiFinite.{u} : MorphismProperty Scheme.{u}))
  exact holdsOnEveryEtaleChart_isLocalAtTarget_fpqc B S hS _
    locallyOfFiniteType_inf_locallyQuasiFinite_isEtaleLocalOnSourceAndTarget

/-- **Stacks 0427, quasi-finite morphisms.** Being quasi-finite is local on the base for the fpqc
topology on the algebraic spaces over `S`. See also [SGA, 4 IV 8.5.5]. -/
@[stacks 0427 "quasi-finite case"]
instance isQuasiFinite_isLocalAtTarget_fpqc :
    MorphismProperty.IsLocalAtTarget
      (fun ⦃X Y : AlgebraicSpaces B S hS⦄ (f : X ⟶ Y) ↦ IsQuasiFinite B S hS f.hom)
      (Topology.precoverage.{u, v} .fpqc B S hS) :=
  MorphismProperty.IsLocalAtTarget.inf _ _

/-- Being locally quasi-finite is local on the base for the fppf topology on the algebraic spaces
over `S`. -/
instance isLocallyQuasiFinite_isLocalAtTarget_fppf :
    MorphismProperty.IsLocalAtTarget
      (fun ⦃X Y : AlgebraicSpaces B S hS⦄ (f : X ⟶ Y) ↦ IsLocallyQuasiFinite B S hS f.hom)
      (Topology.precoverage.{u, v} .fppf B S hS) :=
  .of_le (fppfPrecoverage_le_fpqcPrecoverage B S hS)

/-- Being quasi-finite is local on the base for the fppf topology on the algebraic spaces over `S`.
-/
instance isQuasiFinite_isLocalAtTarget_fppf :
    MorphismProperty.IsLocalAtTarget
      (fun ⦃X Y : AlgebraicSpaces B S hS⦄ (f : X ⟶ Y) ↦ IsQuasiFinite B S hS f.hom)
      (Topology.precoverage.{u, v} .fppf B S hS) :=
  .of_le (fppfPrecoverage_le_fpqcPrecoverage B S hS)

end AlgebraicGeometry.Space

end
