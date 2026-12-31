/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/OpenImmersionPushout.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Limits

/-!
# The pushout of a span of open immersions

The pushout of a span `X ⟵ W ⟶ Y` of open immersions of schemes is covered by `X` and `Y`, and these
meet in `W`.

## Main results

* `AlgebraicGeometry.isPullback_pushout_inl_inr`: the pushout square is cartesian.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

section Span

variable {W X Y : Scheme.{u}} (f : W ⟶ X) (g : W ⟶ Y)
  [IsOpenImmersion f] [IsOpenImmersion g]

/-- `X` and `Y` cover the pushout of a span of open immersions. -/
theorem opensRange_pushout_inl_sup_opensRange_pushout_inr :
    (pushout.inl f g).opensRange ⊔ (pushout.inr f g).opensRange = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨i, xi, hxi⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (span f g) x
  obtain (_ | (_ | _)) := i
  · refine Or.inl ⟨f xi, ?_⟩
    have hw : f ≫ pushout.inl f g = colimit.ι (span f g) WalkingSpan.zero := by
      simpa using colimit.w (span f g) WalkingSpan.Hom.fst
    rw [← hxi, ← Scheme.Hom.comp_apply, hw]
  · exact Or.inl ⟨xi, hxi⟩
  · exact Or.inr ⟨xi, hxi⟩

/-- The inverse image in `Y` of `X` in the pushout is the image of `W`. -/
theorem preimage_opensRange_pushout_inl :
    (pushout.inr f g) ⁻¹ᵁ (pushout.inl f g).opensRange = g.opensRange := by
  ext y
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨k, fi, fj, z, hz₁, hz₂⟩ :=
      (Scheme.IsLocallyDirected.ι_eq_ι_iff (span f g)).mp hx
    cases fi with
    | id => cases fj
    | init j => cases fj with
      | init j' => exact ⟨z, by simpa using hz₂⟩
  · rintro ⟨z, rfl⟩
    exact ⟨f z, by rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pushout.condition]⟩

/-- The pushout square of a span of open immersions of schemes is cartesian. -/
theorem isPullback_pushout_inl_inr :
    IsPullback f g (pushout.inl f g) (pushout.inr f g) :=
  IsOpenImmersion.isPullback f g (pushout.inl f g) (pushout.inr f g)
    pushout.condition.symm (preimage_opensRange_pushout_inl f g)

end Span

end AlgebraicGeometry
