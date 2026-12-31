/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/FittingIdeal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Restriction to an open subscheme and zero morphisms

The restriction of $\mathcal O_X$-modules to an open subscheme preserves zero morphisms, so it acts
on complexes.
-/

@[expose] public section

namespace AlgebraicGeometry

open CategoryTheory

universe u

/-- The restriction of `𝒪_X`-modules to an open subscheme preserves zero morphisms. -/
instance Scheme.Modules.restrictFunctor_preservesZeroMorphisms {X : Scheme.{u}} (U : X.Opens) :
    (Scheme.Modules.restrictFunctor U.ι).PreservesZeroMorphisms where
  map_zero _ _ := by
    ext _ _
    rfl

end AlgebraicGeometry

end
