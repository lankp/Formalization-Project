/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/EffectiveCartierCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHom
public import SchemeTheory.Divisors.EffectiveCartier

/-!
# A local criterion for effective Cartier divisors

## Main results

* `DCAG.Divisors.isEffectiveCartierDivisor_of_dualBasisOne`: a closed subscheme whose ideal sheaf
  has dual bases of rank one on the members of an open cover is an effective Cartier divisor.
* `DCAG.Divisors.isEffectiveCartierDivisor_of_forall_exists_dualBasisOne`: the same with an open
  for each point.

## References

* [Stacks Project, Tag 01WS](https://stacks.math.columbia.edu/tag/01WS)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace DCAG.Divisors

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- The ideal sheaf of a closed subscheme, as a sheaf of `𝒪_X`-modules. -/
abbrev idealSheafOfModules : SheafOfModules.{u}
    (structureSheafRing X.toRingedSpace) :=
  DCAG.ClosedImmersion.idealSheaf I.subschemeι.toLRSHom.toShHom

/-- If the ideal sheaf of a closed subscheme admits a rank-one dual basis over each member of a
family of opens covering `X`, then the closed subscheme is an effective Cartier divisor. -/
theorem isEffectiveCartierDivisor_of_dualBasisOne {Ix : Type u} (V : Ix → Opens X)
    (hV : (Opens.grothendieckTopology X).CoversTop V)
    (b : ∀ i, DCAG.SheafOfModules.DualBasisOne X.sheaf.obj
      (structureSheafRing X.toRingedSpace).property
      (idealSheafOfModules I) (V i)) :
    IsEffectiveCartierDivisor I := DCAG.SheafOfModules.isInvertible_of_dualBasisOne _ _ hV b

/-- If every point of `X` has an open neighbourhood over which the ideal sheaf of a closed subscheme
admits a rank-one dual basis, then the closed subscheme is an effective Cartier divisor. -/
theorem isEffectiveCartierDivisor_of_forall_exists_dualBasisOne
    (h : ∀ x : X, ∃ V : Opens X, x ∈ V ∧
      Nonempty (DCAG.SheafOfModules.DualBasisOne X.sheaf.obj
        (structureSheafRing X.toRingedSpace).property
        (idealSheafOfModules I) V)) :
    IsEffectiveCartierDivisor I := by
  choose V hV b using h
  refine isEffectiveCartierDivisor_of_dualBasisOne I V ?_ fun x ↦ (b x).some
  refine (Opens.coversTop_iff X V).2 (IsOpenCover.mk ?_)
  ext y
  simpa using ⟨y, hV y⟩

end DCAG.Divisors

end
