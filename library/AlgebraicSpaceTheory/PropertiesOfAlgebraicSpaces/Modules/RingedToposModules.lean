/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullback

/-!
# The modules of the small étale ringed topos of an algebraic space

AxiomMath packages the small étale site of an algebraic space `X` with its structure sheaf
`𝒪_X` twice: as the ringed site `AlgebraicGeometry.Space.smallEtaleRingedSite`, whose sheaves of
modules `AlgebraicGeometry.Space.Modules` carry `QCoh`, `D_QCoh`, perfectness and support, and as
the ringed topos `AlgebraicGeometry.Space.smallEtaleRingedTopos`, over whose structure sheaf
`AlgebraicGeometry.Space.ringedToposStructureRingSheaf` AxiomMath states `Lf^*`, `Rf_*`, `⊗^L`
and `RHom`.  This file states that the two categories of `𝒪_X`-modules are the same.

## Main results

* `AlgebraicGeometry.Space.sheafOfModules_ringedToposStructureRingSheaf`: the sheaves of modules
  over the structure sheaf of the small étale ringed topos of `X` are the `𝒪_X`-modules of its
  small étale ringed site.

## Implementation notes

The equality holds by unfolding `AlgebraicGeometry.Space.smallEtaleRingedSite`, a definition, and
not up to reducible unfolding: instance search does not identify the category, abelian and
derived-category structures of the two sides, and instances found for one spelling are not used
for the other.
-/

public section

namespace AlgebraicGeometry.Space

universe u m

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **The modules of the small étale ringed topos.**  The sheaves of modules over the structure
sheaf of the small étale ringed topos of an algebraic space `X`
(`AlgebraicGeometry.Space.ringedToposStructureRingSheaf`, the spelling in which AxiomMath states
`Lf^*`, `Rf_*`, `⊗^L` and `RHom`) are the `𝒪_X`-modules of its small étale ringed site
(`AlgebraicGeometry.Space.Modules`, the spelling of `QCoh`, `D_QCoh`, perfectness and support).
The equality holds by unfolding `AlgebraicGeometry.Space.smallEtaleRingedSite`, not up to
reducible unfolding, so instances are not shared between the two spellings. -/
theorem sheafOfModules_ringedToposStructureRingSheaf (X : AlgebraicSpaces B S hS) :
    SheafOfModules.{m} (ringedToposStructureRingSheaf B S hS X) =
      Modules.{u, m} B S hS X.1 X.2 :=
  rfl

end AlgebraicGeometry.Space
