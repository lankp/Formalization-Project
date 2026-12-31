/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/FpqcQuasiFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Preliminaries.CommutativeAlgebra.QuasiFinite.Descent
public import SchemeTheory.Descent.FpqcLocalAtTarget

/-!
# Quasi-finiteness is fpqc local on the base

In the Stacks Project, a locally quasi-finite morphism is in addition locally of finite type, and a
quasi-finite morphism is also quasi-compact. Mathlib's `AlgebraicGeometry.LocallyQuasiFinite` has no
condition of finite type.

## Main results

* `DCAG.Descent.locallyQuasiFinite_isLocalAtTarget_fpqc`: `AlgebraicGeometry.LocallyQuasiFinite` is
  fpqc local on the base.
* `DCAG.Descent.locallyOfFiniteType_inf_locallyQuasiFinite_isLocalAtTarget_fpqc`: so is being
  locally of finite type and locally quasi-finite.
* `DCAG.Descent.finiteType_inf_locallyQuasiFinite_isLocalAtTarget_fpqc`: so is being quasi-finite.

## References

* [Stacks Project, Tag 02VI](https://stacks.math.columbia.edu/tag/02VI)
-/

@[expose] public section

open CategoryTheory MorphismProperty AlgebraicGeometry

universe u

namespace DCAG.Descent

/-- Being locally quasi-finite is Zariski local on the base. -/
private lemma locallyQuasiFinite_isZariskiLocalAtTarget :
    IsZariskiLocalAtTarget (@LocallyQuasiFinite : MorphismProperty Scheme.{u}) :=
  HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := RingHom.QuasiFinite)

/-- A morphism whose base change along a surjective flat quasi-compact morphism is locally
quasi-finite is locally quasi-finite. -/
instance locallyQuasiFinite_descendsAlong_surjective_inf_flat_inf_quasiCompact :
    MorphismProperty.DescendsAlong (@LocallyQuasiFinite : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
  HasRingHomProperty.descendsAlong_flat RingHom.QuasiFinite.codescendsAlong_faithfullyFlat

/-- `AlgebraicGeometry.LocallyQuasiFinite` is fpqc local on the base. -/
instance locallyQuasiFinite_isLocalAtTarget_fpqc :
    MorphismProperty.IsLocalAtTarget (@LocallyQuasiFinite : MorphismProperty Scheme.{u})
      Scheme.fpqcPrecoverage :=
  have := locallyQuasiFinite_isZariskiLocalAtTarget.{u}
  have := isStableUnderFlatBaseChange_of_isStableUnderBaseChange
    (@LocallyQuasiFinite : MorphismProperty Scheme.{u})
  isLocalAtTarget_fpqcPrecoverage _

/-- Being locally of finite type and locally quasi-finite is fpqc local on the base. See also
[SGA, 1 VIII 3.5]. -/
@[stacks 02VI "locally quasi-finite case"]
instance locallyOfFiniteType_inf_locallyQuasiFinite_isLocalAtTarget_fpqc :
    MorphismProperty.IsLocalAtTarget
      ((@LocallyOfFiniteType : MorphismProperty Scheme.{u}) ⊓ @LocallyQuasiFinite)
      Scheme.fpqcPrecoverage :=
  .inf _ _

/-- Being quasi-finite is fpqc local on the base. See also [SGA, 1 VIII 3.5], [SGA, 3 VIB 2.1.2]. -/
@[stacks 02VI "quasi-finite case", sga "4 IV 8.5.5"]
instance finiteType_inf_locallyQuasiFinite_isLocalAtTarget_fpqc :
    MorphismProperty.IsLocalAtTarget
      (((@LocallyOfFiniteType : MorphismProperty Scheme.{u}) ⊓ @QuasiCompact) ⊓
        @LocallyQuasiFinite) Scheme.fpqcPrecoverage :=
  .inf _ _

end DCAG.Descent
