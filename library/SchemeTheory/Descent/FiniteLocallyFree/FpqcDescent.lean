/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteLocallyFree/FpqcDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.FpqcLocalAtTarget

/-!
# Flatness and local finite presentation are fpqc local on the base

## Main results

* `RingHom.Flat.codescendsAlong_faithfullyFlat`: flatness of ring maps descends along faithfully
  flat ring maps.
* `AlgebraicGeometry.flat_descendsAlong_surjective_inf_flat_inf_quasiCompact`: flatness of morphisms
  of schemes descends along surjective flat quasi-compact morphisms.
* `DCAG.Descent.flat_isLocalAtTarget_fpqc`: flatness is fpqc local on the base.
* `DCAG.Descent.locallyOfFinitePresentation_isLocalAtTarget_fpqc`: local finite presentation is fpqc
  local on the base.

## References

* [Stacks Project, Tag 02KY](https://stacks.math.columbia.edu/tag/02KY)
* [Stacks Project, Tag 02L2](https://stacks.math.columbia.edu/tag/02L2)
-/

@[expose] public section

open CategoryTheory MorphismProperty AlgebraicGeometry TensorProduct

universe u

/-- If `R → S` is faithfully flat and `S → S ⊗[R] T` is flat, then `R → T` is flat. See also
[SGA, 3 XIX 2.1]. -/
lemma RingHom.Flat.codescendsAlong_faithfullyFlat :
    RingHom.CodescendsAlong RingHom.Flat RingHom.FaithfullyFlat := by
  refine RingHom.CodescendsAlong.mk _ RingHom.Flat.respectsIso ?_
  intro R S T _ _ _ _ _ hff hflat
  have : Module.FaithfullyFlat R S := RingHom.faithfullyFlat_algebraMap_iff.mp hff
  have : Module.Flat S (S ⊗[R] T) := RingHom.flat_algebraMap_iff.mp hflat
  exact RingHom.flat_algebraMap_iff.mpr (Module.Flat.of_flat_tensorProduct R T S)

namespace AlgebraicGeometry

/-- If the base change of `g` along a surjective flat quasi-compact morphism is flat, then so is
`g`. -/
instance flat_descendsAlong_surjective_inf_flat_inf_quasiCompact :
    MorphismProperty.DescendsAlong (@Flat : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
  HasRingHomProperty.descendsAlong_flat (Q := RingHom.Flat)
    RingHom.Flat.codescendsAlong_faithfullyFlat

end AlgebraicGeometry

namespace DCAG.Descent

/-- Flatness is Zariski local on the target. See also [SGA, 4 IV 8.5.5]. -/
lemma flat_isZariskiLocalAtTarget :
    IsZariskiLocalAtTarget (@Flat : MorphismProperty Scheme.{u}) :=
  HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := RingHom.Flat)

/-- Local finite presentation is Zariski local on the target. See also [SGA, 4 IV 8.5.5]. -/
lemma locallyOfFinitePresentation_isZariskiLocalAtTarget :
    IsZariskiLocalAtTarget (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
  HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := RingHom.FinitePresentation)

/-- Flatness of morphisms of schemes is fpqc local on the base. See also [SGA, 4 IV 8.5.5]. -/
@[stacks 02L2]
instance flat_isLocalAtTarget_fpqc :
    MorphismProperty.IsLocalAtTarget (@Flat : MorphismProperty Scheme.{u})
      Scheme.fpqcPrecoverage :=
  have := flat_isZariskiLocalAtTarget.{u}
  have := isStableUnderFlatBaseChange_of_isStableUnderBaseChange
    (@Flat : MorphismProperty Scheme.{u})
  isLocalAtTarget_fpqcPrecoverage _

/-- Local finite presentation of morphisms of schemes is fpqc local on the base. See also
[SGA, 4 IV 8.5.5]. -/
@[stacks 02KY, ega "IV 2.7.1" "(iv)"]
instance locallyOfFinitePresentation_isLocalAtTarget_fpqc :
    MorphismProperty.IsLocalAtTarget
      (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) Scheme.fpqcPrecoverage :=
  have := locallyOfFinitePresentation_isZariskiLocalAtTarget.{u}
  have := isStableUnderFlatBaseChange_of_isStableUnderBaseChange
    (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u})
  isLocalAtTarget_fpqcPrecoverage _

end DCAG.Descent
