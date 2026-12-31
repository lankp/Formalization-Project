/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/EtaleFpqcLocalAtTarget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.Descent.LocalOnTarget.Unramified
public import SchemeTheory.MorphismsOfSchemes.Etale.FlatUnramified

/-!
# Étale morphisms are fpqc local on the target

A morphism of schemes is étale if and only if it is flat, locally of finite presentation and
unramified, and each of these properties is fpqc local on the target.

## Main results

* `AlgebraicGeometry.etale_iff_flat_and_locallyOfFinitePresentation_and_unramified`
* `AlgebraicGeometry.etale_isLocalAtTarget_fpqc`, `AlgebraicGeometry.etale_isLocalAtTarget_fppf`

## References

* [Stacks Project, Tag 02VN](https://stacks.math.columbia.edu/tag/02VN)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A morphism of schemes is étale if and only if it is flat, locally of finite presentation and
unramified. -/
@[ega "IV 17.6.2"]
theorem etale_iff_flat_and_locallyOfFinitePresentation_and_unramified {X Y : Scheme.{u}}
    (f : X ⟶ Y) :
    Etale f ↔ (Flat f ∧ LocallyOfFinitePresentation f) ∧ Unramified f := by
  rw [etale_iff_flat_and_gUnramified,
    gUnramified_iff_locallyOfFinitePresentation_and_formallyUnramified,
    unramified_iff_locallyOfFiniteType_and_formallyUnramified]
  constructor
  · rintro ⟨hflat, hfp, hfu⟩
    have _ : LocallyOfFinitePresentation f := hfp
    exact ⟨⟨hflat, hfp⟩, inferInstance, hfu⟩
  · rintro ⟨⟨hflat, hfp⟩, _, hfu⟩
    exact ⟨hflat, hfp, hfu⟩

/-- Étale morphisms are the flat, locally finitely presented and unramified ones. -/
theorem etale_eq_flat_inf_locallyOfFinitePresentation_inf_unramified :
    (@Etale : MorphismProperty Scheme.{u})
      = (@Flat ⊓ @LocallyOfFinitePresentation ⊓ @Unramified : MorphismProperty Scheme.{u}) :=
  MorphismProperty.ext _ _ fun _ _ f ↦
    etale_iff_flat_and_locallyOfFinitePresentation_and_unramified f

/-- Étale morphisms of schemes are fpqc local on the target. -/
@[stacks 02VN, stacks 02WH "etale"]
instance etale_isLocalAtTarget_fpqc :
    MorphismProperty.IsLocalAtTarget (@Etale : MorphismProperty Scheme.{u})
      Scheme.fpqcPrecoverage := by
  have _ : MorphismProperty.IsLocalAtTarget
      (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u})
      Scheme.fpqcPrecoverage := MorphismProperty.IsLocalAtTarget.inf _ _
  rw [etale_eq_flat_inf_locallyOfFinitePresentation_inf_unramified]
  exact MorphismProperty.IsLocalAtTarget.inf _ _

/-- Étale morphisms of schemes are fppf local on the target. -/
@[stacks 02WH "etale"]
instance etale_isLocalAtTarget_fppf :
    MorphismProperty.IsLocalAtTarget (@Etale : MorphismProperty Scheme.{u})
      Scheme.fppfPrecoverage :=
  MorphismProperty.IsLocalAtTarget.of_le Scheme.fppfPrecoverage_le_fpqcPrecoverage

end AlgebraicGeometry
