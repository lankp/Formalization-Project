/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SubfunctorSectionLifting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ModificationExcisionFull
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvariantSubspace

/-!
# Lifting sections along a morphism which is an isomorphism over a subfunctor

Let `g : F ⟶ W` be a morphism of presheaves on the big fppf site of `S` and `W₀` a subfunctor of `W`
such that `g` restricts to an isomorphism `g⁻¹W₀ ⟶ W₀`. Then every section of `W₀` lifts to a
section of `F`.

## Main results

* `AlgebraicGeometry.Space.isIso_pullback_snd_of_isIso_fromPreimage`: if a morphism restricts to an
  isomorphism from the preimage of a subfunctor onto that subfunctor, then its base change to the
  subfunctor is an isomorphism.
* `AlgebraicGeometry.Space.exists_app_eq_of_mem`: if a morphism restricts to an isomorphism from the
  preimage of a subfunctor onto that subfunctor, then every section in the subfunctor has a
  preimage.

## References

* [Stacks Project, Tag 0BGY](https://stacks.math.columbia.edu/tag/0BGY)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {F W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- If a morphism restricts to an isomorphism from the preimage of a subfunctor onto that
subfunctor, then its base change to the subfunctor is an isomorphism. -/
theorem isIso_pullback_snd_of_isIso_fromPreimage (g : F ⟶ W) (W₀ : Subfunctor W)
    (h : IsIso (W₀.fromPreimage g)) : IsIso (pullback.snd g W₀.ι) := by
  have hp : IsPullback ((W₀.preimage g).ι) (W₀.fromPreimage g) g W₀.ι :=
    (Subfunctor.isPullback_fromPreimage W₀ g).flip
  have he : hp.isoPullback.hom ≫ pullback.snd g W₀.ι = W₀.fromPreimage g :=
    hp.isoPullback_hom_snd
  have _ := h
  have _ : IsIso (hp.isoPullback.hom ≫ pullback.snd g W₀.ι) := by rw [he]; infer_instance
  exact IsIso.of_isIso_comp_left hp.isoPullback.hom _

/-- If a morphism restricts to an isomorphism from the preimage of a subfunctor onto that
subfunctor, then every section in the subfunctor has a preimage. -/
theorem exists_app_eq_of_mem (g : F ⟶ W) (W₀ : Subfunctor W) (hiso : IsIso (W₀.fromPreimage g))
    {A : (BigFppfOver B S hS)ᵒᵖ} {w : W.obj A} (hw : w ∈ W₀.obj A) :
    ∃ x : F.obj A, g.app A x = w := by
  have _ := hiso
  refine ⟨((inv (W₀.fromPreimage g)).app A ⟨w, hw⟩).val, ?_⟩
  have hid := ConcreteCategory.congr_hom
    (NatTrans.congr_app (IsIso.inv_hom_id (W₀.fromPreimage g)) A) (⟨w, hw⟩ : W₀.toFunctor.obj A)
  simp only [NatTrans.comp_app, NatTrans.id_app] at hid
  exact congrArg Subtype.val hid

/-- If a morphism restricts to an isomorphism from the preimage of a subfunctor onto that
subfunctor, then every section in the subfunctor has exactly one preimage. -/
theorem existsUnique_app_eq_of_mem (g : F ⟶ W) (W₀ : Subfunctor W)
    (hiso : IsIso (W₀.fromPreimage g)) {A : (BigFppfOver B S hS)ᵒᵖ} {w : W.obj A}
    (hw : w ∈ W₀.obj A) : ∃! x : F.obj A, g.app A x = w := by
  obtain ⟨x, hx⟩ := exists_app_eq_of_mem B S hS g W₀ hiso hw
  refine ⟨x, hx, fun x' hx' ↦ ?_⟩
  refine eq_of_app_eq_of_mem B S hS g W₀ hiso (hx'.trans hx.symm) ?_
  rw [hx']; exact hw

end AlgebraicGeometry.Space

end
