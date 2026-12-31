/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/Transform/FlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.ClassifyingMorphism

/-!
# Blowing up commutes with flat base change

Let `g : X₁ ⟶ X₂` be a flat morphism of schemes and `I` a quasi-coherent ideal on `X₂`. The blowup
of `X₁` in the inverse image of `I` is the base change of the blowup of `X₂` in `I`.

## Main results

* `AlgebraicGeometry.exists_isPullback_blowUpToBase_comap`

## References

* [Stacks Project, Tag 0805](https://stacks.math.columbia.edu/tag/0805)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Let `I` become an effective Cartier divisor along `b`. It does so along the base change of `b`
by a flat morphism. -/
private theorem isEffectiveCartierDivisor_comap_pullback_snd {X₁ X₂ Y : Scheme.{u}} (g : X₁ ⟶ X₂)
    [Flat g] (b : Y ⟶ X₂) {I : X₂.IdealSheafData}
    (h : DCAG.Divisors.IsEffectiveCartierDivisor (I.comap b)) :
    DCAG.Divisors.IsEffectiveCartierDivisor (I.comap (pullback.snd g b ≫ b)) := by
  rw [Scheme.IdealSheafData.comap_comp]
  exact DCAG.Divisors.isPullbackDefined_of_flat _ (I.comap b) h

/-- Let `g : X₁ ⟶ X₂` be flat and `I` a quasi-coherent ideal on `X₂`. The blowups of `X₂` in `I` and
of `X₁` in the inverse image of `I` form a cartesian square with `g`. -/
@[stacks 0805]
theorem exists_isPullback_blowUpToBase_comap {X₁ X₂ : Scheme.{u}} (g : X₁ ⟶ X₂) [Flat g]
    (I : X₂.IdealSheafData) :
    ∃ h : blowUp (I.comap g) ⟶ blowUp I,
      IsPullback (blowUpToBase (I.comap g)) h g (blowUpToBase I) := by
  have h₁ : DCAG.Blowup.IsCartierOver (I.comap g) (Over.mk (blowUpToBase (I.comap g))) :=
    DCAG.Blowup.isEffectiveCartierDivisor_exceptionalIdeal (I.comap g)
  have h₂ : DCAG.Blowup.IsCartierOver I (Over.mk (blowUpToBase (I.comap g) ≫ g)) := by
    change DCAG.Divisors.IsEffectiveCartierDivisor (I.comap (blowUpToBase (I.comap g) ≫ g))
    rwa [Scheme.IdealSheafData.comap_comp]
  have hP₂ := isEffectiveCartierDivisor_comap_pullback_snd g (blowUpToBase I)
    (DCAG.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I)
  have hP₁ : DCAG.Divisors.IsEffectiveCartierDivisor
      ((I.comap g).comap (pullback.fst g (blowUpToBase I))) := by
    rwa [← Scheme.IdealSheafData.comap_comp, pullback.condition]
  let f := blowUpLift I _ h₂
  have hf : f ≫ blowUpToBase I = blowUpToBase (I.comap g) ≫ g := blowUpLift_comp I _ h₂
  let k := blowUpLift (I.comap g) (pullback.fst g (blowUpToBase I)) hP₁
  have hk : k ≫ blowUpToBase (I.comap g) = pullback.fst g (blowUpToBase I) :=
    blowUpLift_comp _ _ hP₁
  have hkf : k ≫ f = pullback.snd g (blowUpToBase I) :=
    blowUp_hom_ext hP₂ (by rw [Category.assoc, hf, reassoc_of% hk, pullback.condition]) rfl
  let h : blowUp (I.comap g) ⟶ pullback g (blowUpToBase I) := pullback.lift _ f hf.symm
  have hfst : h ≫ pullback.fst g (blowUpToBase I) = blowUpToBase (I.comap g) :=
    pullback.lift_fst _ _ _
  have hsnd : h ≫ pullback.snd g (blowUpToBase I) = f := pullback.lift_snd _ _ _
  have hkh : k ≫ h = 𝟙 _ := pullback.hom_ext (by rw [Category.assoc, hfst, hk, Category.id_comp])
    (by rw [Category.assoc, hsnd, hkf, Category.id_comp])
  have hhk : h ≫ k = 𝟙 _ :=
    blowUp_hom_ext h₁ (by rw [Category.assoc, hk, hfst]) (Category.id_comp _)
  exact ⟨f, IsPullback.iff_exists_over_iso.2 ⟨Over.isoMk ⟨h, k, hhk, hkh⟩ hfst, hsnd.symm⟩⟩

end AlgebraicGeometry

end
