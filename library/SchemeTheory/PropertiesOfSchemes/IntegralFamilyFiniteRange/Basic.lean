/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/IntegralFamilyFiniteRange/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Artinian.Module
public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Basic
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.LocallyNoetherian
public import Preliminaries.Tags.StacksAttribute

/-!
# The range of an integral family of points of a scheme of finite presentation

Let `k` be a field and `A` a `k`-algebra which is integral over `k`. For every scheme `T` which
is locally of finite presentation over the terminal scheme, the image of every morphism
`Spec A ⟶ T` is a *finite* subset of `T`.

The set `Spec A` itself need not be finite: `A` is the directed union of its module-finite
`k`-subalgebras, each of which has finite spectrum, so `Spec A` is the corresponding inverse
limit, a profinite set which may well be infinite. The image is finite because a morphism out of
a limit of affine schemes into a scheme locally of finite presentation factors through one of
the stages (`AlgebraicGeometry.Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation`).

## Main results

* `DCAG.IntegralFamilyFiniteRange.compactSpace_and_quasiSeparatedSpace_of_finiteType`: a
  scheme of finite type over the terminal scheme is quasi-compact and quasi-separated.

## References

* [Stacks Project, Tag 0E21](https://stacks.math.columbia.edu/tag/0E21)
* [Stacks Project, Tag 0817](https://stacks.math.columbia.edu/tag/0817)
* [Stacks Project, Tag 01TX](https://stacks.math.columbia.edu/tag/01TX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace DCAG.IntegralFamilyFiniteRange

universe u v

/-- A scheme of finite type over the terminal scheme is quasi-compact and quasi-separated. -/
public theorem compactSpace_and_quasiSeparatedSpace_of_finiteType (T : Scheme.{u})
    [LocallyOfFiniteType (terminal.from T)] [QuasiCompact (terminal.from T)] :
    CompactSpace T ∧ QuasiSeparatedSpace T := by
  let e : (⊤_ Scheme.{u}) ≅ Spec (CommRingCat.of (ULift.{u} ℤ)) :=
    (specULiftZIsTerminal.uniqueUpToIso terminalIsTerminal).symm
  have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  have : IsLocallyNoetherian (⊤_ Scheme.{u}) := LocallyOfFiniteType.isLocallyNoetherian e.hom
  have : CompactSpace (⊤_ Scheme.{u}) := QuasiCompact.compactSpace_of_compactSpace e.hom
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian (terminal.from T)
  exact ⟨QuasiCompact.compactSpace_of_compactSpace (terminal.from T), inferInstance⟩

end DCAG.IntegralFamilyFiniteRange

end
