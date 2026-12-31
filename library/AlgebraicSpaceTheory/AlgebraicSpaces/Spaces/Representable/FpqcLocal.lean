/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Representable/FpqcLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.Descent.FpqcLocalAtTarget
public import SchemeTheory.Descent.SchemeProperty.FpqcLocal

/-!
# Morphism properties that are fppf local on the target

Monomorphisms, surjective morphisms and universally injective morphisms of schemes are fppf local
on the target.  Universally injective morphisms are fpqc local on the target.

## Main results

* `AlgebraicGeometry.instIsLocalAtTargetFppfMonomorphisms`: monomorphisms.
* `AlgebraicGeometry.surjective_isLocalAtTarget_fppf`: surjective morphisms.
* `AlgebraicGeometry.universallyInjective_isLocalAtTarget_fpqc`: universally injective morphisms.

## References

* [Stacks Project, Tag 02KW](https://stacks.math.columbia.edu/tag/02KW)
* [Stacks Project, Tag 02WH](https://stacks.math.columbia.edu/tag/02WH)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-! ### Monomorphisms -/

add_to_stacks 02WH "monomorphism" MorphismProperty.IsStableUnderBaseChange.monomorphisms

add_to_stacks 02WH "monomorphism" AlgebraicGeometry.isLocalAtTarget_monomorphisms_fpqc

/-- Monomorphisms of schemes are fppf local on the target. See also [SGA, 4 IV 8.5.5]. -/
@[stacks 02WH "monomorphism"]
instance instIsLocalAtTargetFppfMonomorphisms :
    (MorphismProperty.monomorphisms Scheme).IsLocalAtTarget Scheme.fppfPrecoverage :=
  .of_le Scheme.fppfPrecoverage_le_fpqcPrecoverage

/-! ### Surjective morphisms -/

add_to_stacks 02WH "surjective" AlgebraicGeometry.Surjective.instIsStableUnderBaseChangeScheme

add_to_stacks 02WH "surjective" DCAG.Descent.surjective_isLocalAtTarget_fpqc

/-- Surjective morphisms of schemes are fppf local on the target. See also [SGA, 4 IV 8.5.5]. -/
@[stacks 02WH "surjective"]
instance surjective_isLocalAtTarget_fppf :
    MorphismProperty.IsLocalAtTarget (@Surjective.{u}) Scheme.fppfPrecoverage :=
  MorphismProperty.IsLocalAtTarget.of_le
    Scheme.fppfPrecoverage_le_fpqcPrecoverage

/-! ### Universally injective morphisms -/

/-- If a property `P` descends along every covering of a precoverage `K` stable under base change,
then the property that every base change has `P` is local on the target for `K`. -/
private theorem universally_isLocalAtTarget_of_descending
    (K : Precoverage Scheme.{u}) (P : MorphismProperty Scheme.{u})
    [K.IsStableUnderBaseChange]
    [P.RespectsIso]
    (hdesc : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y)
      (𝒰 : Precoverage.ZeroHypercover.{u + 1} K Y),
      (∀ i, P (pullback.snd f (𝒰.f i))) → P f) :
    P.universally.IsLocalAtTarget K := by
  refine MorphismProperty.IsLocalAtTarget.mk_of_isStableUnderBaseChange ?_
  intro X Y f 𝒰 hf
  refine MorphismProperty.universally_mk' _ _ fun {T} g _ ↦
    hdesc (pullback.fst g f) (𝒰.pullback₁ g) fun i ↦ ?_
  have h := (IsPullback.of_hasPullback (pullback.fst g f) (pullback.fst g (𝒰.f i))).paste_horiz
    (IsPullback.of_hasPullback g f).flip
  rw [pullback.condition] at h
  exact hf i _ _ _ (h.of_right' (IsPullback.of_hasPullback f (𝒰.f i))).flip

/-- Let `𝒰` be a jointly surjective family of morphisms to `Y`. If the base change of `f : X ⟶ Y`
along every member is injective on points, then so is `f`. -/
private theorem injective_of_jointly_surjective_cover
    {X Y : Scheme.{u}} (f : X ⟶ Y) (𝒰 : Precoverage.ZeroHypercover.{u + 1}
      Scheme.fpqcPrecoverage Y)
    (hcover : ∀ y, ∃ i z, (𝒰.f i) z = y)
    (h : ∀ i, Function.Injective (pullback.snd f (𝒰.f i))) :
    Function.Injective f := by
  intro x₁ x₂ h₁₂
  obtain ⟨i, y, hy⟩ := hcover (f x₁)
  obtain ⟨z₁, hz₁x, hz₁y⟩ :=
    Scheme.Pullback.exists_preimage_pullback x₁ y hy.symm
  have h₂y : f x₂ = (𝒰.f i) y := h₁₂.symm.trans hy.symm
  obtain ⟨z₂, hz₂x, hz₂y⟩ :=
    Scheme.Pullback.exists_preimage_pullback x₂ y h₂y
  have hz : z₁ = z₂ := h i (hz₁y.trans hz₂y.symm)
  rw [← hz₁x, hz, hz₂x]

add_to_stacks 02WH "universally_injective"
  AlgebraicGeometry.UniversallyInjective.isStableUnderBaseChange

/-- Universally injective morphisms of schemes are fpqc local on the target. -/
@[stacks 02WH "universally_injective"]
instance universallyInjective_isLocalAtTarget_fpqc :
    MorphismProperty.IsLocalAtTarget
      (@UniversallyInjective : MorphismProperty Scheme.{u}) Scheme.fpqcPrecoverage := by
  rw [universallyInjective_eq]
  refine universally_isLocalAtTarget_of_descending Scheme.fpqcPrecoverage
    (topologically (Function.Injective ·)) ?_
  intro X Y f 𝒰 h
  apply injective_of_jointly_surjective_cover f 𝒰 ?_ h
  intro y
  have _ : Scheme.JointlySurjective (Scheme.precoverage (@Flat.{u})) :=
    Scheme.instJointlySurjectivePrecoverage
  obtain ⟨Z, g, ⟨i⟩, z, hz⟩ := Scheme.JointlySurjective.exists_eq
    (K := Scheme.precoverage (@Flat.{u})) 𝒰.toPreZeroHypercover.presieve₀
    (Scheme.propQCPrecoverage_le_precoverage _ 𝒰.mem₀) y
  exact ⟨i, z, hz⟩

add_to_stacks 02KW "universal injectivity is fpqc local on the target"
  AlgebraicGeometry.universallyInjective_isLocalAtTarget_fpqc

/-- Universally injective morphisms of schemes are fppf local on the target. -/
@[stacks 02WH "universally_injective"]
instance universallyInjective_isLocalAtTarget_fppf :
    MorphismProperty.IsLocalAtTarget
      (@UniversallyInjective : MorphismProperty Scheme.{u}) Scheme.fppfPrecoverage :=
  MorphismProperty.IsLocalAtTarget.of_le Scheme.fppfPrecoverage_le_fpqcPrecoverage

end AlgebraicGeometry
