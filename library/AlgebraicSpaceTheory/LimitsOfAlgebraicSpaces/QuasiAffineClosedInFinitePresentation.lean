/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/QuasiAffineClosedInFinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartFppfDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartRespectsIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ImmersionQuasiAffineTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae
public import Preliminaries.SetTheory.Cutoff
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.EtaleLocal.FinitePresentationLocalAtSource
public import SchemeTheory.LimitsOfSchemes.Descent.Finiteness.ClosedImmersionIntoFinitePresentation
public import SchemeTheory.MorphismsOfSchemes.Descent.EtaleLocal.FiniteTypeLocalAtSource

/-!
# A quasi-affine morphism of finite type is closed in one of finite presentation

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` which is locally of finite
type and quasi-affine, with `Y` quasi-compact and quasi-separated.  Then `X` is a closed
subspace of an algebraic space of finite presentation over `Y`.  This file proves it for a target
represented by an object of the site.

## Main results

* `AlgebraicGeometry.Space.isFinitePresentation_yoneda_map`: a morphism of the site of finite
  presentation represents a morphism of algebraic spaces of finite presentation.

## References

* [Stacks Project, Tag 000R](https://stacks.math.columbia.edu/tag/000R)
* [Stacks Project, Tag 01ZG](https://stacks.math.columbia.edu/tag/01ZG)
* [Stacks Project, Tag 0871](https://stacks.math.columbia.edu/tag/0871)
* [Stacks Project, Tag 03WM](https://stacks.math.columbia.edu/tag/03WM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Finite presentation of a represented morphism -/

/-- A morphism of the big fppf site of `S` of finite presentation represents a morphism of
algebraic spaces of finite presentation in the sense of Stacks 03XP, part (3). -/
theorem isFinitePresentation_yoneda_map {a b : BigFppfOver B S hS} (p : a ⟶ b)
    (hp : FinitePresentation ((BigFppfOver.toScheme B S hS).map p)) :
    IsFinitePresentation B S hS (yoneda.map p) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (holdsOnEveryEtaleChart_yoneda_map_iff B S hS
      LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget p).2
      (FinitePresentation.locallyOfFinitePresentation hp)
  · exact isQuasiCompact_of_presheaf_quasiCompact B S hS
      ((presheaf_yoneda_map_iff B S hS
        (P := @AlgebraicGeometry.QuasiCompact.{u}) inferInstance p).2
        (FinitePresentation.quasiCompact hp))
  · exact (isQuasiSeparated_yoneda_map_iff B S hS p).2 (FinitePresentation.quasiSeparated hp)

end AlgebraicGeometry.Space

end
