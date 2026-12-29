/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/VoevodskyNilpotence/NormGroupTensorChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Support
public import Preliminaries.SheavesOfModules.PicardGroup.Pullback
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.NormInvertible.Basic
public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.Divisors.Morphisms.FiniteLocallyFree.Norm
public import SchemeTheory.Divisors.NormInvertible.Cocycle
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import Preliminaries.SheavesOfModules.PicardGroup.Basic
public import Preliminaries.SheavesOfModules.PullbackInvertible.RingedSpace
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Divisors.NormInvertible.TensorPowerGenerator

/-!
# The norm–tensor isomorphism from an identity on functions

Let `π : P ⟶ Q` be finite with a norm `Norm_π` of degree `d`, and let `a : G → (P ⟶ P)` be a
finite family of endomorphisms of `P` with `a σ ≫ π = π`. If `π^♯ ∘ Norm_π = ∏_{σ ∈ G} (a σ)^♯` on
functions, then every invertible module `ℒ` on `P` satisfies

  `π^*(Norm_π ℒ) ≅ ⨂_{σ ∈ G} (a σ)^*ℒ`,

that is, `DCAG.Divisors.HasNormGroupProductTensor` holds.

## Main results

* `DCAG.Divisors.generatorRatioUnit_restrict_pullbackGenerator`: the transition unit of two
  pulled-back generators, restricted to any open of the source inside the preimage, is the
  `AlgebraicGeometry.Scheme.Hom.appLE` of the transition unit upstairs.

## References

* Stacks Project, Tag 0FH9: https://stacks.math.columbia.edu/tag/0FH9
* Stacks Project, Tag 0BCY: https://stacks.math.columbia.edu/tag/0BCY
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

end
