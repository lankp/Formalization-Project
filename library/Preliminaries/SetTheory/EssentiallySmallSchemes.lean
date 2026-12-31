/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Size/EssentiallySmallSchemes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SetTheory.EssentiallySmall
public import SchemeTheory.TopologiesOnSchemes.Fppf

/-!
# The schemes of a big fppf site are essentially small

## Main results

* `AlgebraicGeometry.essentiallySmallSchemes`: the category of schemes of a big fppf site is
  essentially small.
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

/-- The category of schemes of a big fppf site is essentially small. -/
instance essentiallySmallSchemes (B : BigFppfSite.{u}) :
    EssentiallySmall.{u} B.Schemes :=
  essentiallySmall_schemeBelow B.cutoff

end AlgebraicGeometry
