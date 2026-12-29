/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Glueing/SmallSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsCardinalClosure
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Preliminaries.SetTheory.EssentiallySmall
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite

/-!
# The big fppf site over a scheme is essentially small, and its topology is subcanonical

Two size facts about the big fppf site of a scheme `S` inside a big fppf site `B`. First,
the schemes of size below a cardinal cutoff form an essentially small full subcategory of
schemes, hence so does the slice over `S`; this is what makes sheafification available on
the slice. Second, the topology of the slice is subcanonical, so representable presheaves on
it are sheaves.

## Main results

* `AlgebraicGeometry.bigFppfOver_subcanonical`: the topology of the big fppf category
  over `S` is subcanonical.

## Implementation notes

The affine schemes of bounded cardinality are indexed by the commutative ring structures on
subsets of a set of the given cardinality, which is what makes them essentially small.
Essential smallness of the size cutoff itself is
`AlgebraicGeometry.essentiallySmall_schemeSizeBelow`: a scheme of bounded size is the colimit
of its affine Zariski site, which is thin and of bounded arrow cardinality, so the scheme
lies in the closure of the bounded affines under colimits of bounded shape.

Subcanonicity of the slice is subcanonicity of the topology of `B`, which is
`AlgebraicGeometry.BigFppfSite.subcanonical_topology`, together with
`CategoryTheory.GrothendieckTopology.subcanonical_over`.
-/

@[expose] public section

open Cardinal CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The topology of the big fppf category over `S` is subcanonical. -/
theorem bigFppfOver_subcanonical (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) : (BigFppfOver.topology B S hS).Subcanonical := by
  let : B.topology.Subcanonical := BigFppfSite.subcanonical_topology B
  exact GrothendieckTopology.subcanonical_over B.topology (B.obj hS)

end AlgebraicGeometry

end
