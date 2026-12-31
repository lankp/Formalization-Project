/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Fppf/QuasiCompactLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.FpqcLocalAtTarget

/-!
# Properties of morphisms that are fppf local on the base

A property of morphisms of schemes that is fpqc local on the base is fppf local on the base.  This
holds for quasi-compact morphisms and for those locally of finite type.

## Main results

* `DCAG.Descent.isLocalAtTarget_fppfPrecoverage`: fpqc local implies fppf local.
* `DCAG.Descent.quasiCompact_isLocalAtTarget_fppf`,
  `DCAG.Descent.locallyOfFiniteType_isLocalAtTarget_fppf`: the two properties.

## References

* [Stacks Project, Tag 02WH](https://stacks.math.columbia.edu/tag/02WH)
-/

@[expose] public section

open CategoryTheory MorphismProperty AlgebraicGeometry

universe u

namespace DCAG.Descent

/-- A property of morphisms of schemes that is fpqc local on the base is fppf local on the base. -/
theorem isLocalAtTarget_fppfPrecoverage (P : MorphismProperty Scheme.{u})
    [P.IsLocalAtTarget Scheme.fpqcPrecoverage] :
    P.IsLocalAtTarget Scheme.fppfPrecoverage :=
  .of_le Scheme.fppfPrecoverage_le_fpqcPrecoverage

/-- **Stacks 02WH.** Being quasi-compact is fppf local on the base. -/
@[stacks 02WH "quasi_compact"]
instance quasiCompact_isLocalAtTarget_fppf :
    MorphismProperty.IsLocalAtTarget (@QuasiCompact : MorphismProperty Scheme.{u})
      Scheme.fppfPrecoverage :=
  isLocalAtTarget_fppfPrecoverage _

/-- **Stacks 02WH.** Being locally of finite type is fppf local on the base. -/
@[stacks 02WH "locally_finite_type"]
instance locallyOfFiniteType_isLocalAtTarget_fppf :
    MorphismProperty.IsLocalAtTarget
      (@LocallyOfFiniteType : MorphismProperty Scheme.{u})
      Scheme.fppfPrecoverage :=
  isLocalAtTarget_fppfPrecoverage _

end DCAG.Descent
