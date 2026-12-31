/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ReflexiveHull/LocalKernelPresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.AlgebraicGeometry.Scheme
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalSheafTensor

/-!
# Schemes as ringed sites

## Main definitions

* `DCAG.AlgebraicGeometry.ReflexiveModules.schemeRingedSite`: the ringed site of the open subsets of
  a scheme.

## Main results

* `DCAG.AlgebraicGeometry.ReflexiveModules.hasFiniteBiproductsOver`: Sheaves of modules on an open
  subset of a scheme have finite biproducts.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry

noncomputable section

universe u

namespace DCAG.AlgebraicGeometry.ReflexiveModules

/-- The ringed site of the open subsets of a scheme. -/
def schemeRingedSite (X : Scheme.{u}) : RingedSite.{u, u, u} where
  C := Opens ↥X
  J := Opens.grothendieckTopology ↥X
  O := X.sheaf

section

attribute [local instance] _root_.SheafOfModules.monoidalCategory
  _root_.SheafOfModules.symmetricCategory SheafOfModules.monoidalClosed

/-- Sheaves of modules on an open subset of a scheme have finite biproducts. -/
instance hasFiniteBiproductsOver (X : Scheme.{u}) (U : X.Opens) :
    HasFiniteBiproducts
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (X.sheaf.over U))) :=
  HasFiniteBiproducts.of_hasFiniteProducts

end

end DCAG.AlgebraicGeometry.ReflexiveModules

end

end
