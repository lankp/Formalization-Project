/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LimitDescentGlueing/GlueingAux4.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.Limits

/-!
# The pushout of two open immersions out of a common scheme

Let `f₁ : Z ⟶ X` and `f₂ : Z ⟶ Y` be open immersions of schemes. The two legs of their pushout cover
it, and they meet exactly in the image of `Z`.

## Main results

* `AlgebraicGeometry.opensRange_pushout_inl_sup_inr`: The two legs of the pushout of two open
  immersions cover it.
* `AlgebraicGeometry.opensRange_pushout_inl_inf_inr`: The two legs of the pushout of two open
  immersions meet exactly in the image of the common source.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

/-- The two legs of the pushout of two open immersions cover it. -/
lemma opensRange_pushout_inl_sup_inr {Z X Y : Scheme.{u}} (f₁ : Z ⟶ X) (f₂ : Z ⟶ Y)
    [IsOpenImmersion f₁] [IsOpenImmersion f₂] :
    (pushout.inl f₁ f₂).opensRange ⊔ (pushout.inr f₁ f₂).opensRange = ⊤ := by
  apply Opens.ext
  rw [Opens.coe_sup, Opens.coe_top, Set.eq_univ_iff_forall]
  intro x
  obtain ⟨i, xi, hxi⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (span f₁ f₂) x
  rw [Set.mem_union]
  match i, xi, hxi with
  | WalkingSpan.left, xi, hxi => exact Or.inl ⟨xi, hxi⟩
  | WalkingSpan.right, xi, hxi => exact Or.inr ⟨xi, hxi⟩
  | WalkingSpan.zero, xi, hxi =>
    -- The central object maps to the pushout through the left leg, by `f₁`.
    have h : f₁ ≫ pushout.inl f₁ f₂ = colimit.ι (span f₁ f₂) WalkingSpan.zero :=
      colimit.w (span f₁ f₂) WalkingSpan.Hom.fst
    exact Or.inl ⟨f₁ xi, by rw [← hxi, ← h, Scheme.Hom.comp_apply]⟩

/-- The two legs of the pushout of two open immersions meet exactly in the image of the common
source. -/
lemma opensRange_pushout_inl_inf_inr {Z X Y : Scheme.{u}} (f₁ : Z ⟶ X) (f₂ : Z ⟶ Y)
    [IsOpenImmersion f₁] [IsOpenImmersion f₂] :
    (pushout.inl f₁ f₂).opensRange ⊓ (pushout.inr f₁ f₂).opensRange
      = (f₁ ≫ pushout.inl f₁ f₂).opensRange := by
  apply Opens.ext
  rw [Opens.coe_inf]
  apply Set.Subset.antisymm
  · rintro x ⟨⟨xi, hxi⟩, ⟨xj, hxj⟩⟩
    have h : colimit.ι (span f₁ f₂) WalkingSpan.left xi
        = colimit.ι (span f₁ f₂) WalkingSpan.right xj := hxi.trans hxj.symm
    obtain ⟨k, fi, fj, z, hzi, -⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff (span f₁ f₂)).mp h
    -- The only object of `WalkingSpan` admitting morphisms to both outer objects is the central
    -- one, and the morphism from it to the left object is `f₁`.
    match k, fi, fj with
    | WalkingSpan.zero, WalkingSpan.Hom.fst, _ =>
      exact ⟨z, by rw [Scheme.Hom.comp_apply]; exact (congrArg _ hzi).trans hxi⟩
    | WalkingSpan.left, _, fj => cases fj
    | WalkingSpan.right, fi, _ => cases fi
  · rintro x ⟨z, rfl⟩
    refine ⟨⟨f₁ z, ?_⟩, ⟨f₂ z, ?_⟩⟩
    · rw [Scheme.Hom.comp_apply]
    · rw [← Scheme.Hom.comp_apply, ← pushout.condition, Scheme.Hom.comp_apply]

end AlgebraicGeometry
