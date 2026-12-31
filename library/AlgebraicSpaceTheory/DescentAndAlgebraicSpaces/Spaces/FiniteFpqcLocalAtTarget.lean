/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteFpqcLocalAtTarget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.ProperFpqcLocalAtTarget
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasiFiniteFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.FiniteProperQuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedAffineBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.CompatibleEtaleCharts
public import Preliminaries.CommutativeAlgebra.Noetherian.Spec
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.BaseChange

/-!
# Finite morphisms are fpqc local on the base

## Main definitions

* `AlgebraicGeometry.Space.finiteMorphismProperty`: finite morphisms of algebraic spaces, as a
  property of morphisms.

## Main results

* `AlgebraicGeometry.Space.finiteMorphismProperty_eq_inf`: a morphism is finite if and only if it
  is proper and locally quasi-finite.
* `AlgebraicGeometry.Space.isFinite_isLocalAtTarget_fpqc`,
  `AlgebraicGeometry.Space.isFinite_isLocalAtTarget_fppf`: being finite is fpqc and fppf local on
  the base.
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry.Space

universe u v

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Finite morphisms, as a property of the morphisms of algebraic spaces over `S`. It is an
abbreviation so that the instances for `AlgebraicGeometry.Space.IsFinite` apply. -/
abbrev finiteMorphismProperty : MorphismProperty (AlgebraicSpaces B S hS) :=
  fun _ _ f ↦ IsFinite B S hS f.hom

/-- A morphism of algebraic spaces over `S` is finite if and only if it is proper and locally
quasi-finite (see [Stacks, Tag 0A4X]). -/
theorem finiteMorphismProperty_eq_inf :
    finiteMorphismProperty B S hS =
      properProperty B S hS ⊓ locallyQuasiFiniteProperty B S hS := by
  funext X Y f
  exact propext
    ⟨isProper_and_isLocallyQuasiFinite_of_isFinite B S hS X.property Y.property f.hom,
      fun h ↦ isFinite_of_isProper_of_isLocallyQuasiFinite B S hS X.property Y.property f.hom
        h.1 h.2⟩

/-- **Stacks 0426.** Being finite is local on the base for the fpqc topology on the algebraic
spaces over `S`. See also [SGA, 4 IV 8.5.5]. -/
@[stacks 0426]
instance isFinite_isLocalAtTarget_fpqc :
    (finiteMorphismProperty B S hS).IsLocalAtTarget
      (Topology.precoverage.{u, v} .fpqc B S hS) := by
  rw [finiteMorphismProperty_eq_inf]
  exact MorphismProperty.IsLocalAtTarget.inf _ _

/-- Being finite is local on the base for the fppf topology on the algebraic spaces over `S`. -/
instance isFinite_isLocalAtTarget_fppf :
    (finiteMorphismProperty B S hS).IsLocalAtTarget
      (Topology.precoverage.{u, v} .fppf B S hS) :=
  .of_le (fppfPrecoverage_le_fpqcPrecoverage B S hS)

end AlgebraicGeometry.Space

end
