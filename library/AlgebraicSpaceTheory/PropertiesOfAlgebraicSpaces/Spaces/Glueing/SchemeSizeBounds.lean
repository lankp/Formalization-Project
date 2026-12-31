/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Glueing/SchemeSizeBounds.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.SetTheory.Monomorphism
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite

/-!
# The number of points of a scheme

## Main results

* `AlgebraicGeometry.Space.mk_points_lt_cutoff`: an object of a big fppf site has fewer points than
  the cutoff of the site.
-/

@[expose] public section

open Cardinal CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

namespace Space

/-- An object of the big fppf site over `S` has fewer points than the cutoff of the site. -/
theorem mk_points_lt_cutoff (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (T : BigFppfOver B S hS) :
    #((BigFppfOver.toScheme B S hS).obj T) < B.cutoff :=
  (Scheme.mk_le_two_pow_size ((BigFppfOver.toScheme B S hS).obj T)).trans_lt
    (B.cutoff_isStrongPrelimit T.left.property)

end Space

end AlgebraicGeometry

end
