/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSite
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits

/-!
# Sheafification of abelian groups on the small étale site

Presheaves of abelian groups on the small étale site of an algebraic space have a sheafification.
This is AxiomMath's `AlgebraicGeometry.Space.SmallEtale.instHasSheafify` for abelian groups; the
instance here shortens the search, which otherwise tries general sites first.

## Main results

* `AlgebraicGeometry.Space.SmallEtale.instHasSheafifyAddCommGrpCat`: the sheafification exists.

## Tags

small étale site, sheafification, abelian group
-/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Space.SmallEtale

/-- Presheaves of abelian groups on the small étale site have a sheafification.  This instance
shortens a search. -/
instance instHasSheafifyAddCommGrpCat (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :
    HasSheafify (precoverage B S hS F).toGrothendieck AddCommGrpCat.{u} :=
  instHasSheafify B S hS F AddCommGrpCat.{u}

end AlgebraicGeometry.Space.SmallEtale
