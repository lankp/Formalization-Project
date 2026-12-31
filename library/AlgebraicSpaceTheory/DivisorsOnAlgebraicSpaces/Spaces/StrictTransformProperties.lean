/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/StrictTransformProperties.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransform
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso

/-!
# Strict transforms and morphisms of algebraic spaces

Let `b : A' ⟶ A` be a morphism of algebraic spaces and `E ⊆ A'` a subspace. This file has the base
changes and morphisms by which strict transforms with respect to `(b, E)` are compared along a
morphism `X ⟶ Y` over `A` and along a second morphism `A'' ⟶ A'`.

## Main definitions

* `AlgebraicGeometry.Space.strictTransformSheafQuotient`: the quotient map from the inverse image of
  a module onto its strict transform.
* `AlgebraicGeometry.Space.strictTransformPullbackMap`: the base change `X ×_A A' ⟶ Y ×_A A'` of a
  morphism `X ⟶ Y` over `A`.
* `AlgebraicGeometry.Space.iteratedStrictTransformPullbackIso`: the isomorphism
  `(X ×_A A') ×_{A'} A'' ≅ X ×_A A''`.
* `AlgebraicGeometry.Space.strictTransformSpace`: the strict transform of `X` as an algebraic space.
* `AlgebraicGeometry.Space.iteratedStrictTransformSpaceMap`: the morphism
  `X' ×_{A'} A'' ⟶ X ×_A A''` for the strict transform `X'` of `X`.
* `AlgebraicGeometry.Space.IsCompositeCentre`: the condition on the centre of the composite of two
  blowups.

## References

* [Stacks Project, Tag 0862](https://stacks.math.columbia.edu/tag/0862)
* [Stacks Project, Tag 0865](https://stacks.math.columbia.edu/tag/0865)
* [Stacks Project, Tag 0866](https://stacks.math.columbia.edu/tag/0866)
* [Stacks Project, Tag 0868](https://stacks.math.columbia.edu/tag/0868)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The quotient map onto the strict transform -/

section Quotient

variable {A X A' : AlgebraicSpaces B S hS} (f : X ⟶ A) (b : A' ⟶ A)

/-- The sections of the inverse image of `F` on `X ×_A A'` that are supported on the inverse image
of `E`. -/
abbrev strictTransformSupportedSections (E : Subfunctor A'.1)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    ((modulePullback B S hS (strictTransformPullbackToSource B S hS f b)).obj F).Submodule :=
  supportedSectionsSubmodule B S hS (strictTransformPullback B S hS f b).1
    (strictTransformPullback B S hS f b).2 (exceptionalPreimageSet B S hS f b E)
    ((modulePullback B S hS (strictTransformPullbackToSource B S hS f b)).obj F)

/-- The quotient map from the inverse image of `F` on `X ×_A A'` onto the strict transform of
`F`. -/
abbrev strictTransformSheafQuotient (E : Subfunctor A'.1) (F : Modules.{u, u} B S hS X.1 X.2) :
    (modulePullback B S hS (strictTransformPullbackToSource B S hS f b)).obj F ⟶
      strictTransformSheaf B S hS f b E F :=
  cokernel.π (strictTransformSupportedSections B S hS f b E F).ι

end Quotient

/-! ### Base change of a morphism over `A` -/

section BaseChange

variable {A X Y A' : AlgebraicSpaces B S hS} (g : X ⟶ Y) (f : Y ⟶ A) (b : A' ⟶ A)

/-- The base change `X ×_A A' ⟶ Y ×_A A'` of a morphism `g : X ⟶ Y` over `A`. -/
def strictTransformPullbackMap :
    strictTransformPullback B S hS (g ≫ f) b ⟶ strictTransformPullback B S hS f b :=
  (AlgebraicSpaces.isPullback_fiberProduct B S hS f b).lift
    (strictTransformPullbackToSource B S hS (g ≫ f) b ≫ g)
    (strictTransformPullbackToBlowUp B S hS (g ≫ f) b)
    (by
      rw [Category.assoc]
      exact (AlgebraicSpaces.isPullback_fiberProduct B S hS (g ≫ f) b).w)

/-- The base change of `g` followed by the projection to `Y` is the projection to `X` followed by
`g`. -/
@[simp]
theorem strictTransformPullbackMap_toSource :
    strictTransformPullbackMap B S hS g f b ≫ strictTransformPullbackToSource B S hS f b =
      strictTransformPullbackToSource B S hS (g ≫ f) b ≫ g :=
  (AlgebraicSpaces.isPullback_fiberProduct B S hS f b).lift_fst _ _ _

/-- The base change of `g` is a morphism over `A'`. -/
@[simp]
theorem strictTransformPullbackMap_toBlowUp :
    strictTransformPullbackMap B S hS g f b ≫ strictTransformPullbackToBlowUp B S hS f b =
      strictTransformPullbackToBlowUp B S hS (g ≫ f) b :=
  (AlgebraicSpaces.isPullback_fiberProduct B S hS f b).lift_snd _ _ _

/-- The square of `g`, its base change and the projections to `X` and `Y` is cartesian. -/
theorem isPullback_strictTransformPullbackMap :
    IsPullback (strictTransformPullbackToSource B S hS (g ≫ f) b)
      (strictTransformPullbackMap B S hS g f b) g
      (strictTransformPullbackToSource B S hS f b) := by
  refine IsPullback.of_bot ?_ (strictTransformPullbackMap_toSource B S hS g f b).symm
    (AlgebraicSpaces.isPullback_fiberProduct B S hS f b)
  rw [strictTransformPullbackMap_toBlowUp]
  exact AlgebraicSpaces.isPullback_fiberProduct B S hS (g ≫ f) b

end BaseChange

/-! ### A composite of two morphisms to `A` -/

section Composition

variable {A X A' A'' : AlgebraicSpaces B S hS} (f : X ⟶ A) (b : A' ⟶ A) (c : A'' ⟶ A')

/-- The isomorphism `(X ×_A A') ×_{A'} A'' ≅ X ×_A A''`. -/
def iteratedStrictTransformPullbackIso :
    strictTransformPullback B S hS (strictTransformPullbackToBlowUp B S hS f b) c ≅
      strictTransformPullback B S hS f (c ≫ b) :=
  (IsPullback.paste_horiz
      (AlgebraicSpaces.isPullback_fiberProduct B S hS
        (strictTransformPullbackToBlowUp B S hS f b) c)
      (AlgebraicSpaces.isPullback_fiberProduct B S hS f b)).isoIsPullback _ _
    (AlgebraicSpaces.isPullback_fiberProduct B S hS f (c ≫ b))

/-- The isomorphism `iteratedStrictTransformPullbackIso` is compatible with the projections to
`X`. -/
@[simp]
theorem iteratedStrictTransformPullbackIso_hom_toSource :
    (iteratedStrictTransformPullbackIso B S hS f b c).hom ≫
        strictTransformPullbackToSource B S hS f (c ≫ b) =
      strictTransformPullbackToSource B S hS
          (strictTransformPullbackToBlowUp B S hS f b) c ≫
        strictTransformPullbackToSource B S hS f b :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

/-- The isomorphism `iteratedStrictTransformPullbackIso` is compatible with the projections to
`A''`. -/
@[simp]
theorem iteratedStrictTransformPullbackIso_hom_toBlowUp :
    (iteratedStrictTransformPullbackIso B S hS f b c).hom ≫
        strictTransformPullbackToBlowUp B S hS f (c ≫ b) =
      strictTransformPullbackToBlowUp B S hS
        (strictTransformPullbackToBlowUp B S hS f b) c :=
  IsPullback.isoIsPullback_hom_snd _ _ _ _

variable (E : Subfunctor A'.1)

/-- The strict transform of `X` as an algebraic space. -/
abbrev strictTransformSpace : AlgebraicSpaces B S hS :=
  ⟨(strictTransform B S hS f b E).1.toFunctor, (strictTransform B S hS f b E).2.1⟩

/-- The closed immersion of the strict transform of `X` into `X ×_A A'`. -/
abbrev strictTransformSpaceι :
    strictTransformSpace B S hS f b E ⟶ strictTransformPullback B S hS f b :=
  ObjectProperty.homMk (strictTransform B S hS f b E).1.ι

/-- The projection of the strict transform of `X` to `A'`. -/
abbrev strictTransformSpaceToBlowUp : strictTransformSpace B S hS f b E ⟶ A' :=
  strictTransformSpaceι B S hS f b E ≫ strictTransformPullbackToBlowUp B S hS f b

/-- The morphism `X' ×_{A'} A'' ⟶ X ×_A A''` given by the closed immersion of the strict transform
`X'` of `X` into `X ×_A A'`. -/
def iteratedStrictTransformSpaceMap :
    strictTransformPullback B S hS (strictTransformSpaceToBlowUp B S hS f b E) c ⟶
      strictTransformPullback B S hS f (c ≫ b) :=
  (AlgebraicSpaces.isPullback_fiberProduct B S hS f (c ≫ b)).lift
    (strictTransformPullbackToSource B S hS (strictTransformSpaceToBlowUp B S hS f b E) c ≫
      strictTransformSpaceι B S hS f b E ≫ strictTransformPullbackToSource B S hS f b)
    (strictTransformPullbackToBlowUp B S hS (strictTransformSpaceToBlowUp B S hS f b E) c)
    (by
      have h1 := (AlgebraicSpaces.isPullback_fiberProduct B S hS f b).w
      have h2 := (AlgebraicSpaces.isPullback_fiberProduct B S hS
        (strictTransformSpaceToBlowUp B S hS f b E) c).w
      simp only [Category.assoc] at h1 h2 ⊢
      rw [← Category.assoc] at h2
      rw [h1, ← Category.assoc, ← Category.assoc, h2, Category.assoc])

/-- The morphism `iteratedStrictTransformSpaceMap` is compatible with the projections to `X`. -/
@[simp]
theorem iteratedStrictTransformSpaceMap_toSource :
    iteratedStrictTransformSpaceMap B S hS f b c E ≫
        strictTransformPullbackToSource B S hS f (c ≫ b) =
      strictTransformPullbackToSource B S hS (strictTransformSpaceToBlowUp B S hS f b E) c ≫
        strictTransformSpaceι B S hS f b E ≫ strictTransformPullbackToSource B S hS f b :=
  (AlgebraicSpaces.isPullback_fiberProduct B S hS f (c ≫ b)).lift_fst _ _ _

/-- The morphism `iteratedStrictTransformSpaceMap` is compatible with the projections to `A''`. -/
@[simp]
theorem iteratedStrictTransformSpaceMap_toBlowUp :
    iteratedStrictTransformSpaceMap B S hS f b c E ≫
        strictTransformPullbackToBlowUp B S hS f (c ≫ b) =
      strictTransformPullbackToBlowUp B S hS (strictTransformSpaceToBlowUp B S hS f b E) c :=
  (AlgebraicSpaces.isPullback_fiberProduct B S hS f (c ≫ b)).lift_snd _ _ _

/-- The points of `Y ⊆ A` are the points of `Z` and the images under `b` of the points of `Z' ⊆ A'`.
This is the condition on the centre of the composite of the blowups in `Z` and `Z'` in Stacks
0868. -/
abbrev IsCompositeCentre (Z : ClosedSubspaces B S hS A.1) (Z' : ClosedSubspaces B S hS A'.1)
    (Y : ClosedSubspaces B S hS A.1) : Prop :=
  Set.range (pointsMap B S hS Y.1.toFunctor Y.1.ι) =
    Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι) ∪
      pointsMap B S hS A'.1 b.hom '' Set.range (pointsMap B S hS Z'.1.toFunctor Z'.1.ι)

end Composition

end AlgebraicGeometry.Space

end
