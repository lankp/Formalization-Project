/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/SeparatedQuasiFiniteEtaleDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.EffectiveEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiGluingCover
public import SchemeTheory.Descent.FpqcQuasiFinite
public import SchemeTheory.Descent.ProperFpqcLocalAtTarget

/-!
# fppf descent of separated and locally quasi-finite morphisms

If the base change of a morphism of schemes along a surjective flat morphism locally of finite
presentation is separated and locally quasi-finite, then so is the morphism.  Mathlib's locally
quasi-finite morphisms need not be locally of finite type; the second result adds this property to
both sides.

## Main results

* `AlgebraicGeometry.isSeparated_inf_locallyQuasiFinite_descendsAlong_fppf`
* `AlgebraicGeometry.isSeparated_inf_locallyQuasiFinite_inf_locallyOfFiniteType_descendsAlong_fppf`

## References

* [Stacks Project, Tag 02KU](https://stacks.math.columbia.edu/tag/02KU)
* [Stacks Project, Tag 02VI](https://stacks.math.columbia.edu/tag/02VI)
* [Stacks Project, Tag 02W8](https://stacks.math.columbia.edu/tag/02W8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Separated locally quasi-finite morphisms are Zariski local on the target. -/
theorem isSeparated_inf_locallyQuasiFinite_isZariskiLocalAtTarget :
    IsZariskiLocalAtTarget
      (@IsSeparated.{u} ⊓ @LocallyQuasiFinite : MorphismProperty Scheme.{u}) :=
  have : IsZariskiLocalAtTarget (@LocallyQuasiFinite : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := RingHom.QuasiFinite)
  MorphismProperty.IsLocalAtTarget.inf _ _

/-- Separated locally quasi-finite morphisms are stable under base change. -/
theorem isSeparated_inf_locallyQuasiFinite_isStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange
      (@IsSeparated.{u} ⊓ @LocallyQuasiFinite : MorphismProperty Scheme.{u}) :=
  .inf

/-- Separated locally quasi-finite morphisms locally of finite type are stable under base change. -/
theorem isSeparated_inf_locallyQuasiFinite_inf_locallyOfFiniteType_isStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange
      (@IsSeparated.{u} ⊓ @LocallyQuasiFinite ⊓ @LocallyOfFiniteType :
        MorphismProperty Scheme.{u}) :=
  have := isSeparated_inf_locallyQuasiFinite_isStableUnderBaseChange.{u}
  .inf

/-- Separated locally quasi-finite morphisms satisfy fppf descent. -/
theorem isSeparated_inf_locallyQuasiFinite_descendsAlong_fppf :
    MorphismProperty.DescendsAlong
      (@IsSeparated.{u} ⊓ @LocallyQuasiFinite : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
  have := isSeparated_descendsAlong_surjective_inf_flat_inf_quasiCompact.{u}
  have := isSeparated_inf_locallyQuasiFinite_isZariskiLocalAtTarget.{u}
  have : MorphismProperty.DescendsAlong
      (@IsSeparated.{u} ⊓ @LocallyQuasiFinite : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := MorphismProperty.DescendsAlong.inf
  descendsAlong_fppf_of_descendsAlong_fpqc _

/-- Separated locally quasi-finite morphisms locally of finite type satisfy fppf descent. -/
theorem isSeparated_inf_locallyQuasiFinite_inf_locallyOfFiniteType_descendsAlong_fppf :
    MorphismProperty.DescendsAlong
      (@IsSeparated.{u} ⊓ @LocallyQuasiFinite ⊓ @LocallyOfFiniteType :
        MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
  have := isSeparated_inf_locallyQuasiFinite_descendsAlong_fppf.{u}
  have : IsZariskiLocalAtTarget (@LocallyOfFiniteType : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := RingHom.FiniteType)
  have : MorphismProperty.DescendsAlong (@LocallyOfFiniteType : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
    descendsAlong_fppf_of_descendsAlong_fpqc _
  MorphismProperty.DescendsAlong.inf

end AlgebraicGeometry
