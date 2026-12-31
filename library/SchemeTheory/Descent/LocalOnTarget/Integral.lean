/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/LocalOnTarget/Integral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.FpqcAffine
public import SchemeTheory.Descent.ProperFpqcLocalAtTarget

/-!
# Integral and finite morphisms are fpqc local on the base

## Main results

* `AlgebraicGeometry.isIntegralHom_isLocalAtTarget_fpqc`: being integral is fpqc local on the base.
* `AlgebraicGeometry.isFinite_isLocalAtTarget_fpqc`: being finite is fpqc local on the base.

## References

* [Stacks Project, Tag 02L9](https://stacks.math.columbia.edu/tag/02L9)
* [Stacks Project, Tag 02LA](https://stacks.math.columbia.edu/tag/02LA)
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

/-- Being integral is fpqc local on the base. See also [EGA, IV 2.7.1], [SGA, 1 VIII 5.7],
[SGA, 4 IV 8.5.5]. -/
@[sga "4 IV 8.5.5"]
instance isIntegralHom_isLocalAtTarget_fpqc :
    MorphismProperty.IsLocalAtTarget
      (@IsIntegralHom : MorphismProperty Scheme.{u}) Scheme.fpqcPrecoverage := by
  rw [IsIntegralHom.eq_universallyClosed_inf_isAffineHom]
  exact .inf _ _

/-- Being finite is fpqc local on the base. See also [EGA, II 6.3.10], [SGA, 4 IV 8.5.5]. -/
@[sga "4 IV 8.5.5"]
instance isFinite_isLocalAtTarget_fpqc :
    MorphismProperty.IsLocalAtTarget
      (@IsFinite : MorphismProperty Scheme.{u}) Scheme.fpqcPrecoverage := by
  rw [IsFinite.eq_inf]
  exact .inf _ _

end AlgebraicGeometry
