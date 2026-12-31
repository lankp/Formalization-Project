/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/StructureSheafAsADerivedUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Geometry.RingedSpace.Basic
public import Preliminaries.ModulesOnSites.RingedSite

/-!
# The ringed site of a ringed space

The open sets of a ringed space with their open coverings and the structure sheaf form a ringed
site.

## Main definitions

* `AlgebraicGeometry.RingedSpace.toRingedSite`: the ringed site of a ringed space.
-/

@[expose] public section

open TopologicalSpace

namespace AlgebraicGeometry.RingedSpace

universe u

/-- The ringed site of a ringed space: its open sets with their open coverings and the structure
sheaf. It is reducible so that instances on the site of open sets are found. -/
abbrev toRingedSite (X : RingedSpace.{u, u}) : RingedSite.{u, u, u} where
  C := Opens X.carrier
  J := Opens.grothendieckTopology X.carrier
  O := X.sheaf

end AlgebraicGeometry.RingedSpace

end
