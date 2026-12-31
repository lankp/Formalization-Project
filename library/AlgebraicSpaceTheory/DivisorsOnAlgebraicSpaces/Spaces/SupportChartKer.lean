/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AdmissibleBlowupDominating.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; split in two; reduced to the
declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierDivisorSum
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import SchemeTheory.LimitsOfSchemes.AffineClosedUnion.Basic

/-!
# The support of the kernel on a chart
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The topological range of the base change of the inclusion of a closed subspace along a
chart is the support of the chart ideal sheaf. -/
theorem range_rep_snd_eq_support_chartKer (X : AlgebraicSpaces B S hS)
    (D : ClosedSubspaces B S hS X.1) {A : BigFppfOver B S hS} (q : yoneda.obj A ⟶ X.1) :
    Set.range ((BigFppfOver.toScheme B S hS).map (D.2.2.rep.snd q)) =
      ((chartKer B S hS X D q).support : Set ((BigFppfOver.toScheme B S hS).obj A)) :=
  (DCAG.AffineClosedUnion.support_ker_eq_range
    ((BigFppfOver.toScheme B S hS).map (D.2.2.rep.snd q))).symm

end AlgebraicGeometry.Space

end
