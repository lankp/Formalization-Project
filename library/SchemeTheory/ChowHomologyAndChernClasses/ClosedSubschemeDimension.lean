/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/RelativeCycles/SpecialFibreDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# The dimension of a closed subscheme

## Main definitions

* `DCAG.Chow.subschemeHomeoSupport`: the homeomorphism of a closed subscheme with the support of its
  ideal sheaf.

## Main results

* `DCAG.Chow.topologicalKrullDim_subscheme`: a closed subscheme has the dimension of its support.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace DCAG.Chow

/-- The closed subscheme of an ideal sheaf is homeomorphic to the support of the ideal sheaf. -/
def subschemeHomeoSupport {Y : Scheme.{u}} (I : Y.IdealSheafData) :
    I.subscheme ≃ₜ (I.support : Set Y) :=
  (Homeomorph.Set.univ I.subscheme).symm.trans <|
    (I.subschemeι.isClosedEmbedding.isEmbedding.homeomorphImage _).trans
      (Homeomorph.setCongr (by rw [Set.image_univ, I.range_subschemeι]))

/-- A closed subscheme has the Krull dimension of its support. -/
theorem topologicalKrullDim_subscheme {Y : Scheme.{u}} (I : Y.IdealSheafData) :
    topologicalKrullDim I.subscheme = topologicalKrullDim (I.support : Set Y) :=
  (subschemeHomeoSupport I).isHomeomorph.topologicalKrullDim_eq

end DCAG.Chow
