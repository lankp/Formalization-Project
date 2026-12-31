/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/OpenImmersionCriteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions

/-!
# Open subspaces and monomorphisms

## Main results

* `CategoryTheory.MorphismProperty.presheaf_of_comp_mono`: if the composite of `f` with a
  monomorphism is representable with `P`, then so is `f`.
* `AlgebraicGeometry.Space.isOpenSubspace_range_of_open`: the image of an open immersion is an open
  subspace.
* `AlgebraicGeometry.Space.isOpenSubspace_of_le`: an open subspace of `F` which is contained in a
  subfunctor `F₂` of `F` is an open subspace of `F₂`.

## References

* [Stacks Project, Tag 02YX](https://stacks.math.columbia.edu/tag/02YX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C] (P : MorphismProperty C)
    {A B D : Cᵒᵖ ⥤ Type v}

/-- If the composite of a morphism `f` of presheaves with a monomorphism is representable with `P`,
then so is `f`. -/
theorem presheaf_of_comp_mono {f : A ⟶ B} {m : B ⟶ D} [Mono m]
    (hfm : P.presheaf (f ≫ m)) : P.presheaf f :=
  have h : IsPullback (𝟙 A) f (f ≫ m) m := .of_isLimit' ⟨by simp⟩
    (PullbackCone.IsLimit.mk (by simp) (fun c ↦ c.fst) (by simp)
      (fun c ↦ by simp [← cancel_mono m, c.condition]) (fun c k h _ ↦ by simpa using h))
  (relative_isStableUnderBaseChange P).of_isPullback h hfm

end CategoryTheory.MorphismProperty

namespace AlgebraicGeometry

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

namespace Space

variable {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The image of a monomorphism from an algebraic space over `S` which is an open immersion is an
open subspace. -/
theorem isOpenSubspace_range_of_open {A G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (p : A ⟶ G) [Mono p]
    (hA : IsAlgebraicSpace B S hS A) (hp : IsOpenImmersion B S hS p) :
    IsOpenSubspace B S hS (Subfunctor.range p) :=
  ⟨hA.of_iso (asIso (Subfunctor.toRange p)),
    (MorphismProperty.cancel_left_of_respectsIso _ (asIso (Subfunctor.toRange p)).hom _).1
      (by simpa using hp)⟩

/-- Let `F₁` be an open subspace of `F` which is contained in a subfunctor `F₂` of `F`. Then `F₁`
is an open subspace of `F₂`. -/
@[stacks 02YX "open subspaces"]
theorem isOpenSubspace_of_le (F₁ F₂ : Subfunctor F) (hF₁ : IsOpenSubspace B S hS F₁)
    (h : F₁ ≤ F₂) :
    IsOpenSubspace B S hS (Subfunctor.range (Subfunctor.homOfLe h)) :=
  have : Mono (Subfunctor.homOfLe h) := mono_of_mono_fac (Subfunctor.homOfLe_ι h)
  isOpenSubspace_range_of_open B S hS _ hF₁.1
    (MorphismProperty.presheaf_of_comp_mono _ (m := F₂.ι) (by simpa using hF₁.2))

end Space

end AlgebraicGeometry
