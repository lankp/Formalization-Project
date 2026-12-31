/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/DivisorInvertibleSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Preliminaries.SheavesOfModules.InvertibleTrivialization.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import Preliminaries.SheavesOfModules.InvertibleDual.Evaluation
public import SchemeTheory.Divisors.EffectiveCartier
public import SchemeTheory.MorphismsOfSchemes.Thickenings.ConormalSheaf

/-!
# The invertible sheaf of an effective Cartier divisor

Let `X` be a scheme and let `D ⊆ X` be an effective Cartier divisor, i.e. a closed subscheme
whose sheaf of ideals `ℐ_D ⊆ 𝒪_X` is an invertible `𝒪_X`-module. The *invertible sheaf
associated to `D`* is the dual

`𝒪_X(D) = SheafHom_{𝒪_X}(ℐ_D, 𝒪_X)`,

and the inclusion `ℐ_D ⟶ 𝒪_X` is itself a global section of it, the *canonical section* `1_D`.
Dually one writes `𝒪_X(-D) = ℐ_D`, and for a second effective Cartier divisor `D'`,
`𝒪_X(D - D') = 𝒪_X(D) ⊗_{𝒪_X} 𝒪_X(-D')`.

## Main definitions

* `DCAG.Divisors.invertibleSheaf'`: the sheaf `𝒪_X(D) = SheafHom_{𝒪_X}(ℐ_D, 𝒪_X)` associated to a
  closed subscheme `D ⊆ X`
* `DCAG.Divisors.canonicalSection'`: the canonical section `1_D` of `𝒪_X(D)`: the global section
  corresponding to the inclusion of the ideal sheaf `ℐ_D` into `𝒪_X`
* `DCAG.Divisors.negativeTwist'`: the sheaf `𝒪_X(-D) = ℐ_D` of a closed subscheme `D ⊆ X`: its sheaf
  of ideals

## Main results

* `DCAG.Divisors.invertibleSheaf_isInvertible`: the sheaf `𝒪_X(D)` of an effective Cartier divisor
  is invertible
* `DCAG.Divisors.canonicalSection_val`: the canonical section of `𝒪_X(D)` is, over every open `U`,
  the restricted ideal inclusion
* `DCAG.Divisors.isTensorInvertible_negativeTwist`: the sheaf of ideals of an effective Cartier
  divisor is invertible in the sense of `DCAG.SheafOfModules.IsInvertible`
* `DCAG.Divisors.isTensorInvertible_invertibleSheaf`: the sheaf `𝒪_X(D)` of an effective Cartier
  divisor is invertible in the sense of `DCAG.SheafOfModules.IsInvertible`; see
  `DCAG.Divisors.invertibleSheaf_isInvertible`

## References

* [Stacks Project, Tag 01WX](https://stacks.math.columbia.edu/tag/01WX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open DCAG.SheafOfModules.TensorSheafification
open DCAG.SheafOfModules (dualSheaf)

universe u

namespace DCAG.Divisors

variable {X : Scheme.{u}} (D D' : X.IdealSheafData)

/-- The sheaf `𝒪_X(-D) = ℐ_D` of a closed subscheme `D ⊆ X`: its sheaf of ideals ([Stacks, Tag 01WX
(3)]). -/
@[stacks 01WX "part (3): negative twist"]
noncomputable abbrev negativeTwist' : SheafOfModules.{u} (structureSheafRing X.toRingedSpace) :=
  DCAG.ClosedImmersion.idealSheaf D.subschemeι.toLRSHom.toShHom

/-- The sheaf `𝒪_X(D) = SheafHom_{𝒪_X}(ℐ_D, 𝒪_X)` associated to a closed subscheme `D ⊆ X` ([Stacks,
Tag 01WX (1)]). -/
@[stacks 01WX "part (1): associated sheaf"]
noncomputable abbrev invertibleSheaf' : SheafOfModules.{u} (structureSheafRing X.toRingedSpace) :=
  dualSheaf X.presheaf (structureSheafRing X.toRingedSpace).property (negativeTwist' D)

/-- The sheaf of ideals of an effective Cartier divisor is invertible, stated at the index
`(X.presheaf, (structureSheafRing X.toRingedSpace).property)` rather than the one
`DCAG.Divisors.IsEffectiveCartierDivisor` is written with. -/
instance isInvertible_negativeTwist [h : IsEffectiveCartierDivisor D] :
    DCAG.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property (negativeTwist' D) := h

/-- The sheaf of ideals of an effective Cartier divisor is invertible in the sense of
`DCAG.SheafOfModules.IsInvertible`. -/
theorem isTensorInvertible_negativeTwist [IsEffectiveCartierDivisor D] :
    DCAG.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property (negativeTwist' D) :=
  isInvertible_negativeTwist D

/-- The sheaf `𝒪_X(D)` of an effective Cartier divisor is invertible in the sense of
`DCAG.SheafOfModules.IsInvertible`. -/
theorem isTensorInvertible_invertibleSheaf [IsEffectiveCartierDivisor D] :
    DCAG.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property (invertibleSheaf' D) :=
  have := isTensorInvertible_negativeTwist D
  DCAG.SheafOfModules.isInvertible_of_tensorIsoUnit _ _ _ (negativeTwist' D)
    (DCAG.SheafOfModules.tensorSheafBraiding _ _ _ _ ≪≫
      DCAG.SheafOfModules.Scheme.evaluationIso X (negativeTwist' D))

/-- The sheaf `𝒪_X(D)` of an effective Cartier divisor is invertible ([Stacks, Tag 01WX (1)]). -/
@[stacks 01WX "part (1): invertibility", instance]
theorem invertibleSheaf_isInvertible [IsEffectiveCartierDivisor D] :
    DCAG.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property (invertibleSheaf' D) :=
  isTensorInvertible_invertibleSheaf D

/-- The component over an open `U` of the canonical section of `𝒪_X(D)`: the restriction to `U` of
the inclusion `ℐ_D ⟶ 𝒪_X`. -/
noncomputable def canonicalSectionComponent (U : Opens X) :
    (invertibleSheaf' D).val.obj (op U) :=
  (restrFun X.presheaf U).map
    (DCAG.ClosedImmersion.idealSheafι D.subschemeι.toLRSHom.toShHom).val

/-- The canonical section `1_D` of `𝒪_X(D)`: the global section corresponding to the inclusion of
the ideal sheaf `ℐ_D` into `𝒪_X` ([Stacks, Tag 01WX (2)]). -/
@[stacks 01WX "part (2): canonical section"]
noncomputable def canonicalSection' : (invertibleSheaf' D).sections :=
  (invertibleSheaf' D).val.sectionsMk (fun U => canonicalSectionComponent D U.unop)
    (fun _ _ _ => rfl)

/-- The canonical section of `𝒪_X(D)` is, over every open `U`, the restricted ideal
inclusion. -/
@[simp]
theorem canonicalSection_val (U : Opens X) :
    (canonicalSection' D).val (op U) = canonicalSectionComponent D U := rfl

end DCAG.Divisors

end
