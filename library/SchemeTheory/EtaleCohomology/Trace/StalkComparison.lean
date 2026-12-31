/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/Trace/StalkComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import SchemeTheory.TopologiesOnSchemes.SmallEtaleEssentiallySmall
import SchemeTheory.TopologiesOnSchemes.Etale.Limits

/-!
# Fibre products in the small étale site
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The functor from the small étale site in a big étale site to Mathlib's preserves fibre products.
-/
theorem preservesPullbacks_toEtaleSite :
    PreservesLimitsOfShape WalkingCospan (SmallEtale.toEtaleSite B S hS) :=
  have : PreservesLimitsOfShape WalkingCospan
      (SmallEtale.toEtaleSite B S hS ⋙
        Scheme.Etale.forget S ⋙ CategoryTheory.Over.forget S) :=
    inferInstanceAs (PreservesLimitsOfShape WalkingCospan (SmallEtale.toScheme B S hS))
  preservesLimitsOfShape_of_reflects_of_preserves (SmallEtale.toEtaleSite B S hS)
    (Scheme.Etale.forget S ⋙ CategoryTheory.Over.forget S)

end AlgebraicGeometry
