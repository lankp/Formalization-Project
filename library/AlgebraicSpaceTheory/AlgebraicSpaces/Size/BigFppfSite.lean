/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteTypeStackSmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.SetTheory.EssentiallySmall
public import SchemeTheory.TopologiesOnSchemes.Fppf

/-!
# The big fppf site of a scheme is essentially small

## Main results

* `AlgebraicGeometry.essentiallySmall_bigFppfOver`: the category of `S`-schemes of a big fppf site
  is essentially small. -/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

/-- The category of `S`-schemes of a big fppf site is essentially small. -/
theorem essentiallySmall_bigFppfOver (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) : EssentiallySmall.{u} (BigFppfOver B S hS) := by
  let _ : EssentiallySmall.{u} (SchemeBelow B.cutoff) := essentiallySmall_schemeBelow B.cutoff
  exact essentiallySmall_of_fully_faithful
    (Over.post (equivSmallModel.{u} B.Schemes).functor)

end AlgebraicGeometry
