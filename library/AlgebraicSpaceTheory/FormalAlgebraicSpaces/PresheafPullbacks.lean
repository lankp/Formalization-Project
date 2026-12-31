/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalSpace/Affine/QuasiFiniteRepresentableULift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.TopologiesOnSchemes.Fppf

/-!
# Pullbacks of presheaves on a big fppf site

## Main results

* `AlgebraicGeometry.BigFppfOver.hasPullback_presheaf_type`: the presheaves of sets on a big fppf
  site have pullbacks, in every universe.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.BigFppfOver

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The presheaves of sets on the big fppf site of `S` have pullbacks, in every universe. -/
instance hasPullback_presheaf_type.{v}
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type v} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

end AlgebraicGeometry.BigFppfOver

end
