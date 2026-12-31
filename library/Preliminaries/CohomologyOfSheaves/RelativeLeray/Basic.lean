/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeLeray/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.SheavesOnSpaces.Functors.Module.EnoughInjectives
import Preliminaries.CohomologyOfSheaves.CechAcyclicity.FlasquePushforwardVanishing
import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationComparison

/-!
# Direct images of injective modules are acyclic for direct images

For morphisms $f : X \to Y$ and $g : Y \to Z$ of ringed spaces and an injective
$\mathcal{O}_X$-module $I$, the module $f_*I$ is right acyclic for $g_*$.  This is the hypothesis of
the relative Leray spectral sequence.

## Main results

* `DCAG.RelativeLeray.isZero_rightDerivedPlus_modulePushforward_obj_injective`: $R^pg_*(f_*I) = 0$
  for $p > 0$.
* `DCAG.RelativeLeray.rightAcyclic_modulePushforward_obj_injective`: $f_*I$ is right acyclic for
  $g_*$.

## References

* [Stacks Project, Tag 015C](https://stacks.math.columbia.edu/tag/015C)
* [Stacks Project, Tag 01F6](https://stacks.math.columbia.edu/tag/01F6)
* [Stacks Project, Tag 09T0](https://stacks.math.columbia.edu/tag/09T0)
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.RelativeLeray

attribute [local instance] HasDerivedCategory.standard

-- This instance is found before the search that asks for injective terms of an unknown complex.
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- If $I$ is an injective $\mathcal{O}_X$-module, then $R^pg_*(f_*I) = 0$ for $p > 0$: the module
$f_*I$ is flasque. -/
theorem isZero_rightDerivedPlus_modulePushforward_obj_injective
    {X Y Z : RingedSpace.{u, u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (I : SheafOfModules.{u} (structureSheafRing X)) [Injective I] (p : ℤ) (hp : 0 < p) :
    IsZero (((modulePushforward g).rightDerivedPlus p).obj ((modulePushforward f).obj I)) :=
  let _ : TopCat.Presheaf.IsFlasque (X := TopCat.of Y.carrier)
      ((SheafOfModules.toSheaf (structureSheafRing Y)).obj ((modulePushforward f).obj I)).obj :=
    DCAG.Cohomology.PushforwardAcyclic.modulePushforward_underlying_isFlasque f I
  DCAG.Cohomology.FlasquePushforward.isZero_rightDerivedPlus_modulePushforward_of_isFlasque
    g ((modulePushforward f).obj I) p hp

/-- If $I$ is an injective $\mathcal{O}_X$-module, then $f_*I$ is right acyclic for $g_*$. -/
theorem rightAcyclic_modulePushforward_obj_injective
    {X Y Z : RingedSpace.{u, u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (I : SheafOfModules.{u} (structureSheafRing X)) [Injective I] :
    (modulePushforward g).rightAcyclic ((modulePushforward f).obj I) :=
  ((Functor.rightAcyclic_iff_isIso_and_isZero_rightDerivedPlus (modulePushforward g)
      ((modulePushforward f).obj I)).2 inferInstance).2
    fun p hp ↦ isZero_rightDerivedPlus_modulePushforward_obj_injective f g I p hp

end DCAG.RelativeLeray

end
