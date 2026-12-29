/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GluedQuotientFiniteTypeOverIntegers.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.GluedQuotientLimit
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EmptyOpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiSeparatedAbsolute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSurjection
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiSeparatedFibreProducts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae03KM
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartFppfDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartRespectsIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.PointsOfFiniteType
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasiCompactFpqcLocalAtTarget
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ConditionComparisons
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyClosed
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedDescent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FlatFieldCover
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.NoetherianApproximationStep
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The glued quotients of Stacks 07SU are quasi-separated and of finite type over `ℤ`

In the proof of absolute Noetherian approximation, Stacks 07SU, the stages are the quotients
`X_i = V_i/R_i` of the extended relations `R_i = V_i ⊔_{W_i} (W_i ×_{U_i} W_i)`
(`AlgebraicGeometry.Space.OpenKernelPairExtension.quotient`). The source observes: "As `V_i` is
of finite type over `ℤ` and `R_i` is quasi-compact we see that `X_i` is quasi-separated and of
finite type over `ℤ` (Stacks 07S4, 040W and 040Y)", where `R_i` is quasi-compact "as `U_i` is
quasi-separated and `W_i` quasi-compact". This file proves that observation (step (d) of the
proof), and also that the empty open subspace of an algebraic space over `Spec ℤ` has a
Noetherian approximation, the base case of the descending induction of
`AlgebraicGeometry.Space.hasNoetherianApproximation_of_extendsOverElementaryChart`.

## Main results

All names below lie in the namespace `AlgebraicGeometry.Space`.

## References

* [Stacks Project, Tag 07SU](https://stacks.math.columbia.edu/tag/07SU)
* [Stacks Project, Tag 07S4](https://stacks.math.columbia.edu/tag/07S4)
* [Stacks Project, Tag 040W](https://stacks.math.columbia.edu/tag/040W)
* [Stacks Project, Tag 040Y](https://stacks.math.columbia.edu/tag/040Y)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

section General

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

local notation "F" => BigFppfOver.toScheme B S hS

set_option synthInstance.maxHeartbeats 400000 in
-- instance search for `HasPullbacks` of presheaves on the big fppf site times out otherwise
/-- Pullbacks of presheaves on the big fppf site over `S` (instance search times out without
this shortcut). -/
local instance hasPullbacks_presheaf_GluedQuotientFiniteTypeOverIntegers :
    HasPullbacks ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) := inferInstance

local instance (priority := high) hasPullback_presheaf_GluedQuotientFiniteTypeOverIntegers
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

end General

/-! ### Finite type over `Spec ℤ` -/

section OverIntegers

variable {B : BigFppfSite.{u}} {hZ : B.Contains (⊤_ Scheme.{u})}

local notation "F" => BigFppfOver.toScheme B (⊤_ Scheme) hZ

end OverIntegers

end AlgebraicGeometry.Space

end
