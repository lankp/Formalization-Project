/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.DeltaQc
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.NonVacuity
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.Qcqs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Supported.CompactGeneration

/-!
# A fibered square with a flat morphism to its corner is Tor independent

Guisado Villalgordo–Lank (GL26), **Lemma 6.10** (`lem:fm_cube_locally_finite_tor_dimension`), first
claim.  The proof uses AxiomMath's `AlgebraicGeometry.Space.torIndependent_of_isFlat_left` and
`AlgebraicGeometry.Space.TorIndependent.symm` (Stacks 08IP).

## Main results

* `torIndependent_of_isFlat_or_isFlat`: a fibered square of algebraic spaces in which one of the two
  morphisms to the corner is flat is Tor independent.

## References

* GL26, Lemma 6.10; Stacks Project, Tag 08IP.

## Tags

Tor independence, flat morphisms, algebraic spaces
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
  AlgebraicGeometry.Space

namespace DCAG.Mates

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

section TorIndependence

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {B S hS} in
/-- **Lemma 6.10** (`lem:fm_cube_locally_finite_tor_dimension`), first claim: a fibered square of
algebraic spaces in which one of the two morphisms `f : X ⟶ Y`, `g : Y' ⟶ Y` to its corner is flat
is Tor independent (AxiomMath's `torIndependent_of_isFlat_left` and `TorIndependent.symm`, Stacks
08IP).

Source statement: A fibered square of algebraic spaces in which one of the two morphisms to its
corner is flat is tor-independent. -/
@[paper GL26 "lem:fm_cube_locally_finite_tor_dimension" "(first claim)"]
theorem torIndependent_of_isFlat_or_isFlat {X Y' Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (g : Y' ⟶ Y) (h : IsFlat B S hS f.hom ∨ IsFlat B S hS g.hom) :
    TorIndependent X.2 Y'.2 Y.2 f.hom g.hom :=
  h.elim (torIndependent_of_isFlat_left f g) fun hg ↦
    TorIndependent.symm B S hS (torIndependent_of_isFlat_left g f hg)

end TorIndependence

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Square

variable {X' X Z' Z : Sp B S hS} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}

end Square

section Pasting

variable {X'' X' X Y'' Y' Y : Sp B S hS} {g' : X'' ⟶ X'} {g : X' ⟶ X} {h' : Y'' ⟶ Y'}
  {h : Y' ⟶ Y} {f'' : X'' ⟶ Y''} {f' : X' ⟶ Y'} {f : X ⟶ Y}

end Pasting

/-! ### Non-vacuity -/

variable (X : Sp B S hS)

end DCAG.Mates
