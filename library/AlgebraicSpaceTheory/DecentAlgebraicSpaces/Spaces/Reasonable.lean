/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Reasonable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.UniversallyBoundedFibres

/-!
# Reasonable and very reasonable algebraic spaces and morphisms

## Main definitions

* `AlgebraicGeometry.Space.IsReasonableSpace`: every étale chart of an algebraic space by an affine
  scheme has universally bounded fibres
* `AlgebraicGeometry.Space.IsVeryReasonableSpace`: an algebraic space has a jointly surjective
  family of étale charts `U_i` such that both projections of `U_i ×_X U_i` are quasi-compact
* `AlgebraicGeometry.Space.IsReasonable`, `AlgebraicGeometry.Space.IsVeryReasonable`: every base
  change of a morphism to a scheme is a reasonable, respectively very reasonable, space

## Implementation notes

The two conditions on a space are condition (2) of [Stacks, Tag 03JT] and condition (2) of
[Stacks, Tag 03IH]. The suffix `Space` separates them from the conditions on a morphism.

## References

* [Stacks Project, Tag 03I8](https://stacks.math.columbia.edu/tag/03I8)
* [Stacks Project, Tag 03IH](https://stacks.math.columbia.edu/tag/03IH)
* [Stacks Project, Tag 03JT](https://stacks.math.columbia.edu/tag/03JT)
* [Stacks Project, Tag 03KZ](https://stacks.math.columbia.edu/tag/03KZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The absolute conditions -/

section Absolute

variable (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- An algebraic space over `S` is *reasonable* if each of its étale charts by an affine scheme has
universally bounded fibres ([Stacks, Tag 03I8], with condition (2) of [Stacks, Tag 03JT]). -/
@[stacks 03I8 "reasonable"]
abbrev IsReasonableSpace : Prop :=
  ∀ U : BigFppfOver B S hS,
    IsAffine ((BigFppfOver.toScheme B S hS).obj U) →
    ∀ φ : yoneda.obj U ⟶ X,
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) φ →
      HasUniversallyBoundedFibers B S hS U φ

/-- An algebraic space `X` over `S` is *very reasonable* if it has a jointly surjective family of
étale charts `U_i ⟶ X` such that both projections of `U_i ×_X U_i` are quasi-compact ([Stacks, Tag
03I8], with condition (2) of [Stacks, Tag 03IH]). -/
@[stacks 03I8 "very_reasonable"]
abbrev IsVeryReasonableSpace : Prop :=
  ∃ (I : Type u) (U : I → BigFppfOver B S hS) (φ : ∀ i, yoneda.obj (U i) ⟶ X),
    Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (Sigma.desc φ) ∧
    ∀ i, IsEtale B S hS (φ i) ∧
      IsQuasiCompact B S hS (pullback.fst (φ i) (φ i)) ∧
      IsQuasiCompact B S hS (pullback.snd (φ i) (φ i))

end Absolute

/-! ### The relative conditions -/

section Relative

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A morphism `X ⟶ Y` of algebraic spaces over `S` is *reasonable* if `T ×_Y X` is reasonable for
every morphism `T ⟶ Y` from a scheme ([Stacks, Tag 03KZ]). -/
@[stacks 03KZ "reasonable morphism"]
abbrev IsReasonable (f : X ⟶ Y) : Prop :=
  ∀ (T : BigFppfOver B S hS) (g : yoneda.obj T ⟶ Y),
    IsReasonableSpace B S hS (pullback g f)

/-- A morphism `X ⟶ Y` of algebraic spaces over `S` is *very reasonable* if `T ×_Y X` is very
reasonable for every morphism `T ⟶ Y` from a scheme ([Stacks, Tag 03KZ]). -/
@[stacks 03KZ "very reasonable morphism"]
abbrev IsVeryReasonable (f : X ⟶ Y) : Prop :=
  ∀ (T : BigFppfOver B S hS) (g : yoneda.obj T ⟶ Y),
    IsVeryReasonableSpace B S hS (pullback g f)

end Relative

end AlgebraicGeometry.Space

end
