/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FinitePresentationFpqcLocalAtTarget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcTargetLocalityTransfer
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
public import Preliminaries.Topology.Sober.Defs
public import SchemeTheory.Descent.FiniteLocallyFree.FpqcDescent

/-!
# Morphisms locally of finite presentation are fpqc local on the base

## Main results

* `AlgebraicGeometry.Space.isLocallyOfFinitePresentation_isLocalAtTarget_fpqc`: being locally of
  finite presentation is fpqc local on the base.
* `AlgebraicGeometry.Space.isLocallyOfFinitePresentation_isLocalAtTarget_fppf`: it is fppf local on
  the base.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry.Space

/-- **Stacks 041T.** Being locally of finite presentation is local on the base for the fpqc
topology on the algebraic spaces over `S`. See also [EGA, IV 2.7.1], [SGA, 4 IV 8.5.5]. -/
@[stacks 041T, sga "3 VIB 10.8" "(i)⇒(ii)"]
instance isLocallyOfFinitePresentation_isLocalAtTarget_fpqc
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (S_mem : B.Contains S) :
    MorphismProperty.IsLocalAtTarget
      (fun ⦃X Y : AlgebraicSpaces B S S_mem⦄ (f : X ⟶ Y) ↦
        IsLocallyOfFinitePresentation B S S_mem f.hom)
      (Topology.fpqc.precoverage.{u, v} B S S_mem) :=
  holdsOnEveryEtaleChart_isLocalAtTarget_fpqc B S S_mem
    (@AlgebraicGeometry.LocallyOfFinitePresentation.{u} : MorphismProperty Scheme.{u})
    LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget

/-- Being locally of finite presentation is local on the base for the fppf topology on the
algebraic spaces over `S`. -/
instance isLocallyOfFinitePresentation_isLocalAtTarget_fppf
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    MorphismProperty.IsLocalAtTarget
      (fun ⦃X Y : AlgebraicSpaces B S hS⦄ (f : X ⟶ Y) ↦
        IsLocallyOfFinitePresentation B S hS f.hom)
      (Topology.fppf.precoverage.{u, v} B S hS) :=
  .of_le (fppfPrecoverage_le_fpqcPrecoverage B S hS)

end AlgebraicGeometry.Space

end
