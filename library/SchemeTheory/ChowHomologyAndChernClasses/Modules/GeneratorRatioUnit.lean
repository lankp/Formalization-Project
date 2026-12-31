/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/VoevodskyNilpotence/NormGroupTensorChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.Divisors.FiniteTrivialize.Basic
public import SchemeTheory.Divisors.Norm.Basic
public import SchemeTheory.Divisors.NormInvertible.Basic
public import SchemeTheory.Divisors.NormInvertible.Cocycle
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator

/-!
# Transition units of generators and pullback

## Main results

* `DCAG.Divisors.generatorRatioUnit_restrict_pullbackGenerator`: the transition unit of `f^*s` and
  `f^*t` over an open `A ≤ f ⁻¹ᵁ U` is the image of the transition unit of `s` and `t` under
  `AlgebraicGeometry.Scheme.Hom.appLE`, the pullback along `f` followed by restriction to `A`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace RingedSpaceModuleAdjunction
open DCAG.SheafOfModules
open DCAG.Norm (MorphismNormMap)

universe u

namespace DCAG.Divisors

variable {P Q : Scheme.{u}}

/-- The transition unit of `f^*s` and `f^*t` over an open `A ≤ f ⁻¹ᵁ U` is the image of the
transition unit of `s` and `t` under `AlgebraicGeometry.Scheme.Hom.appLE`, the pullback along `f`
followed by restriction to `A`. -/
theorem generatorRatioUnit_restrict_pullbackGenerator {X Y : Scheme.{u}} (f : X ⟶ Y)
    (L : Y.Modules)
    (hL : IsInvertible Y.presheaf (structureSheafRing Y.toRingedSpace).property L)
    {U : Y.Opens} {A : X.Opens} (h : A ≤ f ⁻¹ᵁ U) (s t : GeneratorSections Y.toRingedSpace L U) :
    generatorRatioUnit ((modulePullback f.toLRSHom.toShHom).obj L) A
        (generatorRestrict _ h (pullbackGenerator f L hL U s))
        (generatorRestrict _ h (pullbackGenerator f L hL U t)) =
      Units.map (f.appLE U A h).hom.toMonoidHom (generatorRatioUnit L U s t) :=
  (generatorRatioUnit_restrict _ h (pullbackGenerator f L hL U s)
      (pullbackGenerator f L hL U t)).trans
    ((congrArg (Units.map (X.presheaf.map (homOfLE h).op).hom.toMonoidHom)
      (generatorRatioUnit_pullbackGenerator f L hL U s t)).trans rfl)

end DCAG.Divisors
