/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/Trace/StalkComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Point.Comap
public import SchemeTheory.EtaleCohomology.ConstantCoefficients
public import SchemeTheory.EtaleCohomology.PullbackStalk.SitePoint
public import SchemeTheory.TopologiesOnSchemes.Etale.Limits
public import SchemeTheory.TopologiesOnSchemes.SmallEtaleDenseSubsite

/-!
# Comparing the two small étale sites at a geometric point

The library carries two small étale sites: the bounded one `SmallEtale B S hS` indexed by a big
étale site, and Mathlib's `S.Etale`. They are compared by `SmallEtale.toEtaleSite`, which is a
dense subsite inclusion. This file shows that the inclusion is representably flat and compares
the stalks of the two sites at a geometric point.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u w r

namespace AlgebraicGeometry

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The inclusion into Mathlib's small étale site preserves pullbacks. -/
public theorem preservesPullbacks_toEtaleSite :
    PreservesLimitsOfShape WalkingCospan (SmallEtale.toEtaleSite B S hS) :=
  have : PreservesLimitsOfShape WalkingCospan
      (SmallEtale.toEtaleSite B S hS ⋙
        Scheme.Etale.forget S ⋙ CategoryTheory.Over.forget S) :=
    inferInstanceAs (PreservesLimitsOfShape WalkingCospan (SmallEtale.toScheme B S hS))
  preservesLimitsOfShape_of_reflects_of_preserves (SmallEtale.toEtaleSite B S hS)
    (Scheme.Etale.forget S ⋙ CategoryTheory.Over.forget S)

end AlgebraicGeometry

end
