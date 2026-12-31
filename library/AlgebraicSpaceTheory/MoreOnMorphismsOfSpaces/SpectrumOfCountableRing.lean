/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Thickenings/LiftedEtalePresentationCharts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteContainsSpec

/-!
# Spectra of countable rings

## Main results

* `contains_spec_of_countable`: a big fppf site contains the spectrum of each countable ring.
-/

public section

universe u

namespace AlgebraicGeometry.Space

/-- A big fppf site contains the spectrum of each countable ring. -/
theorem contains_spec_of_countable (B : BigFppfSite.{u}) (R : Type u) [CommRing R] [Countable R] :
    B.Contains (Spec (.of R)) :=
  BigFppfSite.contains_spec_of_mk_lt_cutoff B (Cardinal.mk_le_aleph0.trans_lt B.aleph0_lt_cutoff)

end AlgebraicGeometry.Space
