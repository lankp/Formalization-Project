/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Chow/GenericFibreResidueFieldSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ResidueField
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.ModuleFinitenessDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.SheavesOfModules.PicardGroup.Descent
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.NormInvertible.Cocycle
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic

/-!
# The spectrum of the field of a field-valued point

## Main results

* `AlgebraicGeometry.Space.isAffine_toScheme_obj_siteObject`: it is an affine scheme.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The spectrum of the field of a field-valued point is an affine scheme. -/
theorem isAffine_toScheme_obj_siteObject (q : FieldValuedPoint B S hS Y) :
    IsAffine ((BigFppfOver.toScheme B S hS).obj (q.siteObject B S hS Y)) :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of q.carrier)))

end AlgebraicGeometry.Space

end
