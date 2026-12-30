/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleSplitQuasiFiniteReduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: split in two; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Scheme
public import Preliminaries.SetTheory.Cutoff
public import SchemeTheory.TopologiesOnSchemes.Fppf

/-!
# Points of a scheme locally of finite type
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **A scheme quasi-compact and of finite type over an object of the site is contained in the
site.** This is Stacks 000R (5),
`AlgebraicGeometry.Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact`, at the size cutoff
of the big fppf site. Neither the strong-prelimit nor the cofinality field
of `AlgebraicGeometry.BigFppfSite` is needed for it. -/
theorem contains_of_locallyOfFiniteType_of_quasiCompact {Y₀ : BigFppfOver B S hS}
    {V : Scheme.{u}} (ν : V ⟶ (BigFppfOver.toScheme B S hS).obj Y₀)
    [AlgebraicGeometry.LocallyOfFiniteType ν] [AlgebraicGeometry.QuasiCompact ν] :
    B.Contains V :=
  Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact ν Y₀.left.property

end AlgebraicGeometry.Space

end
