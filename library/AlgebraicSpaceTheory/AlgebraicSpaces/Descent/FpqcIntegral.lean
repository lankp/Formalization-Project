/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/FpqcIntegral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineEtaleDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineFlatChartDescent
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomEffectiveDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.AffineHomEtaleDescent

/-!
# Integral morphisms are fpqc local on the target

An integral morphism of schemes is an affine and universally closed one, and both properties
descend along surjective flat quasi-compact morphisms.

## Main results

* `DCAG.Descent.isIntegralHom_isLocalAtTarget_fpqc`
* `AlgebraicGeometry.Space.isEffectiveDescentAlongSurjectiveEtale_isIntegralHom`: effective descent
  along surjective étale morphisms of the big fppf site.

## References

* [Stacks Project, Tag 02L9](https://stacks.math.columbia.edu/tag/02L9)
* [Stacks Project, Tag 03I2](https://stacks.math.columbia.edu/tag/03I2)
-/

@[expose] public section

open CategoryTheory MorphismProperty AlgebraicGeometry

universe u

namespace DCAG.Descent

/-- Integral morphisms of schemes respect isomorphisms. -/
theorem isIntegralHom_respectsIso :
    MorphismProperty.RespectsIso (@IsIntegralHom.{u} : MorphismProperty Scheme.{u}) :=
  MorphismProperty.IsStableUnderBaseChange.respectsIso

/-- Integral morphisms of schemes satisfy fpqc descent. -/
@[stacks 02L9 "the descent step", sga "1 VIII 5.7" "detection (integral)"]
theorem isIntegralHom_descendsAlong_surjective_inf_flat_inf_quasiCompact :
    MorphismProperty.DescendsAlong (@IsIntegralHom.{u} : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
  rw [IsIntegralHom.eq_universallyClosed_inf_isAffineHom]
  exact DescendsAlong.inf

/-- Integral morphisms of schemes are fpqc local on the target. -/
@[stacks 02L9, ega "IV 2.7.1" "(xvii)", sga "4 IV 8.5.5"]
instance isIntegralHom_isLocalAtTarget_fpqc :
    MorphismProperty.IsLocalAtTarget (@IsIntegralHom.{u} : MorphismProperty Scheme.{u})
      Scheme.fpqcPrecoverage :=
  have := isIntegralHom_descendsAlong_surjective_inf_flat_inf_quasiCompact.{u}
  have := AlgebraicGeometry.Space.isZariskiLocalAtTarget_isIntegralHom.{u}
  have := isStableUnderFlatBaseChange_of_isStableUnderBaseChange
    (@IsIntegralHom.{u} : MorphismProperty Scheme.{u})
  isLocalAtTarget_fpqcPrecoverage _

end DCAG.Descent

namespace AlgebraicGeometry.Space

/-- Integral morphisms of schemes descend effectively along surjective étale morphisms of the big
fppf site of `S`. -/
theorem isEffectiveDescentAlongSurjectiveEtale_isIntegralHom
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    IsEffectiveDescentAlongSurjectiveEtale B S hS
      (@_root_.AlgebraicGeometry.IsIntegralHom.{u} : MorphismProperty Scheme.{u}) :=
  have := DCAG.Descent.isIntegralHom_respectsIso.{u}
  have := _root_.AlgebraicGeometry.isIntegralHom_descendsAlong_fppf.{u}
  isEffectiveDescentAlongSurjectiveEtale_of_le
    (isEffectiveDescentAlongSurjectiveEtale_isAffineHom B S hS) isIntegralHom_le_isAffineHom.{u}

end AlgebraicGeometry.Space
