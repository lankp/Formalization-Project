/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Fppf/FiniteCoproducts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.CategoryTheory.Extensive
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import SchemeTheory.TopologiesOnSchemes.Spaces.Coproduct

/-!
# Finite coproducts in big fppf sites

The schemes below the cardinal of a big fppf site are closed under finite coproducts. So the big
fppf category over a scheme has finite coproducts, and they are disjoint and stable under base
change.

## Main results

* `AlgebraicGeometry.schemeSizeBelow_isClosedUnderFiniteCoproducts`: the closure property.
* `AlgebraicGeometry.finitaryExtensive_bigFppfOver`: the big fppf category over a scheme is finitary
  extensive.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The schemes of a big fppf site are closed under finite coproducts. -/
instance schemeSizeBelow_isClosedUnderFiniteCoproducts (B : BigFppfSite.{u}) :
    (schemeSizeBelow B.cutoff).IsClosedUnderFiniteCoproducts :=
  .of_isClosedUnderColimitsOfShape fun _ _ ↦
    schemeSizeBelow_isClosedUnderColimitsOfShape_discrete B.aleph0_lt_cutoff
      B.aleph0_lt_cutoff_cof Cardinal.mk_le_aleph0

/-- The big fppf category over `S` is finitary extensive: its finite coproducts are disjoint and
stable under base change. -/
instance finitaryExtensive_bigFppfOver (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    FinitaryExtensive (BigFppfOver B S hS) :=
  finitaryExtensive_of_preserves_and_reflects_isomorphism (BigFppfOver.toScheme B S hS)

end AlgebraicGeometry
