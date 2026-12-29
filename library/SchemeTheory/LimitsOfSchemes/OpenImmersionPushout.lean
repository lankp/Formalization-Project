/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/OpenImmersionPushout.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Restrict
public import Preliminaries.Tags.StacksAttribute

/-!
# Glueing two schemes along an open: the pushout of a span of open immersions

A glueing datum with two charts is the same thing as a span of open immersions
`X ⟵ W ⟶ Y`: the prescribed overlap is the image of `W` in either chart and the prescribed
transition isomorphism is the one induced by the span. This file describes the resulting scheme,
its two charts and the universal property.

The scheme itself is `CategoryTheory.Limits.pushout f g`, which exists because
`AlgebraicGeometry.Scheme.IsLocallyDirected` makes `CategoryTheory.Limits.span f g` a locally
directed diagram of open immersions, whence `HasPushout f g` and `IsOpenImmersion` for each of
the two legs. Conversely, a scheme covered by *two* opens is the pushout of the span formed by
their intersection.

## Main results

* `AlgebraicGeometry.opensRange_pushout_inl_sup_opensRange_pushout_inr`: the two charts of the
  pushout of a span of open immersions cover it.
* `AlgebraicGeometry.preimage_opensRange_pushout_inl`: inside the second chart, the overlap of
  the two charts is exactly the image of the span's vertex.
* `AlgebraicGeometry.isPullback_pushout_inl_inr`: equivalently, the pushout square of a span of
  open immersions is also cartesian.

## Implementation notes

The translation between the two shapes is
`AlgebraicGeometry.pullback_ι_ι_comp_eq_of_homOfLE_comp_eq` and its flip: the compatibility
condition that `AlgebraicGeometry.Scheme.Cover.glueMorphisms` asks for is phrased over
`pullback U.ι V.ι`, whereas a span of opens of a single scheme has the honest intersection
`U ⊓ V` as its vertex. Mathlib's `AlgebraicGeometry.isPullback_opens_inf` identifies the two,
and `CategoryTheory.IsPullback.isoPullback` turns that identification into the isomorphism that
cancels.

## References

* [Stacks Project, Tag 01JA](https://stacks.math.columbia.edu/tag/01JA)
* [Stacks Project, Tag 07RN](https://stacks.math.columbia.edu/tag/07RN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

section Span

variable {W X Y : Scheme.{u}} (f : W ⟶ X) (g : W ⟶ Y)
  [IsOpenImmersion f] [IsOpenImmersion g]

/-- The two charts of the scheme obtained by glueing `X` and `Y` along a span of open immersions
cover it. -/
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

/-- Inside the second chart of the scheme obtained by glueing `X` and `Y` along a span of open
immersions, the overlap with the first chart is exactly the image of the span's vertex. -/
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

/-- The pushout square of a span of open immersions of schemes is also cartesian: the span's
vertex is the intersection of the two charts of the glued scheme. -/
theorem isPullback_pushout_inl_inr :
    IsPullback f g (pushout.inl f g) (pushout.inr f g) :=
  IsOpenImmersion.isPullback f g (pushout.inl f g) (pushout.inr f g)
    pushout.condition.symm (preimage_opensRange_pushout_inl f g)

end Span

end AlgebraicGeometry

end
