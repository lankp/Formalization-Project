/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/StrictTransformProperties.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.AdmissibleBlowup
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransform
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat.AtAPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleAtGeometricPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact

/-!
# Properties of the strict transform of an algebraic space and of a module

This file collects the three lemmas of the section "Strict transform" of the chapter on
divisors on algebraic spaces that come after the definition itself, Stacks 0862: the behaviour
of the strict transform under flatness (Stacks 0865), under direct image along an affine
morphism (Stacks 0866), and under a composition of two blowups (Stacks 0868). Of Stacks 0868
only the constructions it is stated with are here; the tag is proved as
`AlgebraicGeometry.Space.exists_strictTransformSheaf_comp_iso` and
`AlgebraicGeometry.Space.exists_strictTransformSpace_comp_iso` in
`DivisorsOnAlgebraicSpaces/Spaces/StrictTransformFlatCompositionUnassumed.lean`.

The strict transform used throughout is the one constructed in
`library/AlgebraicSpaceTheory/DivisorsOnAlgebraicSpaces/Spaces/StrictTransform.lean`, for a morphism
`b : A' ⟶ A` of
algebraic spaces together with a subspace `E ⊆ A'`; for `b` the blowup of `A` in a closed
subspace `Z` and `E = b^{-1}Z` its exceptional divisor this is the strict transform of
Stacks 0862.  "Being the blowup of `A` in `Z`" is `AlgebraicGeometry.Space.IsBlowupAlong`, the
universal property of Stacks 085U, since Stacks 085Q constructs no blowup of an algebraic
space in this library.

## Main results

* `AlgebraicGeometry.Space.strictTransformSubfunctor_eq_top_of_isFlatAt` and
  `AlgebraicGeometry.Space.isIso_strictTransformSheafQuotient_of_isFlatOverAtGeometricPoint` are
  **Stacks 0865, parts (1) and (2)**, conditional on the hypothesis `hloc` described below.  The
  tag is proved as
  `AlgebraicGeometry.Space.strictTransformSubfunctor_eq_top_of_isFlatAt_unconditional` and
  `Space.isIso_strictTransformSheafQuotient_of_isFlatOverAtGeometricPoint` in
  `DivisorsOnAlgebraicSpaces/Spaces/StrictTransformFlatCompositionUnassumed.lean`.
* `AlgebraicGeometry.Space.exists_modulePushforward_strictTransformSheaf_iso` is **Stacks 0866**,
  conditional on the hypotheses `hloc` and `hpres` described below.  The tag is proved as
  `AlgebraicGeometry.Space.exists_modulePushforward_strictTransformSheaf_iso` in
  `DivisorsOnAlgebraicSpaces/Spaces/StrictTransformAffinePushforward.lean`.

Unconditional auxiliary results, which are what the three lemmas are reduced to:

* `AlgebraicGeometry.Space.strictTransformSheafQuotient`: the canonical quotient map
  `pr_X^*F ⟶ F'` onto the strict transform of a module, which is what parts (2) of Stacks 0865
  and (1) of Stacks 0866 and 0868 compare.
* `AlgebraicGeometry.Space.strictTransformPullbackMap` and
  `AlgebraicGeometry.Space.strictTransformPullbackMap_toSource`,
  `AlgebraicGeometry.Space.strictTransformPullbackMap_toBlowUp`,
  `AlgebraicGeometry.Space.isPullback_strictTransformPullbackMap`: the base change
  `g' : X ×_A A' ⟶ Y ×_A A'` of a morphism `g : X ⟶ Y` over `A`, and the cartesian square it
  sits in, which is the `g'` of Stacks 0866.
* `AlgebraicGeometry.Space.iteratedStrictTransformPullbackIso`: the identification
  `(X ×_A A') ×_{A'} A'' ≅ X ×_A A''` of the two ambient base changes of Stacks 0868,
  compatibly with the projections to `X` and to `A''`.  This is proved here, by pasting
  cartesian squares.
* `AlgebraicGeometry.Space.iteratedStrictTransformSpaceMap`: the morphism
  `X' ×_{A'} A'' ⟶ X ×_A A''` of ambient base changes along which part (2) of Stacks 0868
  compares the two strict transforms of a space, `X'` being the first strict transform.  This
  too is proved here.

## A hypothesis Stacks 0865 and 0866 carry, and why

**Both Stacks 0865 and 0866 are stated below with the hypotheses of the source
*and one extra hypothesis*, named `hloc` in each case, which the source derives and this
library cannot.**  The statements are therefore conditional, and the names of the missing
inputs are recorded here so that discharging them is a well-defined task.

The Stacks Project proves all three by reducing to the case of schemes — Stacks 080F, 080G and
080I respectively, all three of which *are* available in this library, in
`library/SchemeTheory/Divisors/Transform/Flat.lean`,
`library/SchemeTheory/Divisors/Transform/AffinePushforward.lean` and
`library/SchemeTheory/Divisors/CompositionBlowUp.lean` — by étale localization,
which is Stacks 0863.  Of Stacks 0863 only part (1) is available,
`AlgebraicGeometry.Space.isEtale_baseChange_blowup_of_isEtale`; parts (2) and (3), which are the
compatibility of the strict transform of a space and of a module with restriction to an étale
chart, are not.  They in turn rest on parts (2) and (3) of Stacks 0859, which are likewise not
available:
`library/AlgebraicSpaceTheory/LimitsOfAlgebraicSpaces/Spaces/SupportedSectionsSubsheaf.lean`
constructs the
supported-sections subsheaf and proves part (1) only, and records in its implementation notes
what the remaining parts need.

So each `hloc` below is the conclusion that Stacks 0863, parts (2) and (3), together with the
already-available scheme-level tag, would supply.  Each is stated as an *implication* whose
antecedent is the source's own geometric hypotheses, so that those hypotheses are genuinely
consumed and the statement is the source's statement relative to one named input, rather than a
statement about an unrelated situation.  Nothing below silently assumes its own conclusion: the
conclusions are statements about the strict transform — that a subfunctor is `⊤`, that a
quotient map is invertible, that two modules are isomorphic — and the work of getting there from
`hloc` is done in each proof.

## References

* [Stacks Project, Tag 0859](https://stacks.math.columbia.edu/tag/0859)
* [Stacks Project, Tag 0862](https://stacks.math.columbia.edu/tag/0862)
* [Stacks Project, Tag 0863](https://stacks.math.columbia.edu/tag/0863)
* [Stacks Project, Tag 0865](https://stacks.math.columbia.edu/tag/0865)
* [Stacks Project, Tag 0866](https://stacks.math.columbia.edu/tag/0866)
* [Stacks Project, Tag 0868](https://stacks.math.columbia.edu/tag/0868)
* [Stacks Project, Tag 085U](https://stacks.math.columbia.edu/tag/085U)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Reductions used by the three lemmas -/

section Reductions

variable {A X A' : AlgebraicSpaces B S hS} (f : X ⟶ A) (b : A' ⟶ A)

/-- The submodule of `pr_X^*F` of those sections that are supported on `|pr_{A'}^{-1}E|`, whose
quotient is the strict transform of `F`. -/
abbrev strictTransformSupportedSections (E : Subfunctor A'.1)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    ((modulePullback B S hS (strictTransformPullbackToSource B S hS f b)).obj F).Submodule :=
  supportedSectionsSubmodule B S hS (strictTransformPullback B S hS f b).1
    (strictTransformPullback B S hS f b).2 (exceptionalPreimageSet B S hS f b E)
    ((modulePullback B S hS (strictTransformPullbackToSource B S hS f b)).obj F)

/-- The canonical quotient map `pr_X^*F ⟶ F'` onto the strict transform of `F`: the cokernel
projection of the inclusion of the sections supported on `|pr_{A'}^{-1}E|`. -/
abbrev strictTransformSheafQuotient (E : Subfunctor A'.1) (F : Modules.{u, u} B S hS X.1 X.2) :
    (modulePullback B S hS (strictTransformPullbackToSource B S hS f b)).obj F ⟶
      strictTransformSheaf B S hS f b E F :=
  cokernel.π (strictTransformSupportedSections B S hS f b E F).ι

end Reductions

/-! ### Stacks 0866: strict transforms and direct images along an affine morphism -/

section AffinePushforward

variable {A X Y A' : AlgebraicSpaces B S hS} (g : X ⟶ Y) (f : Y ⟶ A) (b : A' ⟶ A)

/-- The base change `g' : X ×_A A' ⟶ Y ×_A A'` of a morphism `g : X ⟶ Y` of algebraic spaces
over `A`. -/
def strictTransformPullbackMap :
    strictTransformPullback B S hS (g ≫ f) b ⟶ strictTransformPullback B S hS f b :=
  (AlgebraicSpaces.isPullback_fiberProduct B S hS f b).lift
    (strictTransformPullbackToSource B S hS (g ≫ f) b ≫ g)
    (strictTransformPullbackToBlowUp B S hS (g ≫ f) b)
    (by
      rw [Category.assoc]
      exact (AlgebraicSpaces.isPullback_fiberProduct B S hS (g ≫ f) b).w)

/-- Composing the base change of `g` with the projection to `Y` gives the projection to `X`
followed by `g`. -/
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

/-- **The square formed by `g`, its base change and the two projections to `X` and `Y` is
cartesian.**  It is the top square of the two pasted base-change squares whose composite is the
base change of `g ≫ f`, so this is cancellation of a cartesian square at the bottom. -/
theorem isPullback_strictTransformPullbackMap :
    IsPullback (strictTransformPullbackToSource B S hS (g ≫ f) b)
      (strictTransformPullbackMap B S hS g f b) g
      (strictTransformPullbackToSource B S hS f b) := by
  refine IsPullback.of_bot ?_ (strictTransformPullbackMap_toSource B S hS g f b).symm
    (AlgebraicSpaces.isPullback_fiberProduct B S hS f b)
  rw [strictTransformPullbackMap_toBlowUp]
  exact AlgebraicSpaces.isPullback_fiberProduct B S hS (g ≫ f) b

end AffinePushforward

/-! ### Stacks 0868: strict transforms and a composition of two blowups -/

section Composition

variable {A X A' A'' : AlgebraicSpaces B S hS} (f : X ⟶ A) (b : A' ⟶ A) (c : A'' ⟶ A')

/-- **The two ambient base changes of a composition of blowups agree**:
`(X ×_A A') ×_{A'} A'' ≅ X ×_A A''`, by pasting the two cartesian squares and comparing with
the cartesian square of the composite.  Unconditional. -/
def iteratedStrictTransformPullbackIso :
    strictTransformPullback B S hS (strictTransformPullbackToBlowUp B S hS f b) c ≅
      strictTransformPullback B S hS f (c ≫ b) :=
  (IsPullback.paste_horiz
      (AlgebraicSpaces.isPullback_fiberProduct B S hS
        (strictTransformPullbackToBlowUp B S hS f b) c)
      (AlgebraicSpaces.isPullback_fiberProduct B S hS f b)).isoIsPullback _ _
    (AlgebraicSpaces.isPullback_fiberProduct B S hS f (c ≫ b))

/-- `AlgebraicGeometry.Space.iteratedStrictTransformPullbackIso` is compatible with the
projections to `X`. -/
@[simp]
theorem iteratedStrictTransformPullbackIso_hom_toSource :
    (iteratedStrictTransformPullbackIso B S hS f b c).hom ≫
        strictTransformPullbackToSource B S hS f (c ≫ b) =
      strictTransformPullbackToSource B S hS
          (strictTransformPullbackToBlowUp B S hS f b) c ≫
        strictTransformPullbackToSource B S hS f b :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

/-- `AlgebraicGeometry.Space.iteratedStrictTransformPullbackIso` is compatible with the
projections to `A''`. -/
@[simp]
theorem iteratedStrictTransformPullbackIso_hom_toBlowUp :
    (iteratedStrictTransformPullbackIso B S hS f b c).hom ≫
        strictTransformPullbackToBlowUp B S hS f (c ≫ b) =
      strictTransformPullbackToBlowUp B S hS
        (strictTransformPullbackToBlowUp B S hS f b) c :=
  IsPullback.isoIsPullback_hom_snd _ _ _ _

variable (E : Subfunctor A'.1)

/-- The strict transform of `X` with respect to `(b, E)`, as an algebraic space over `S`. -/
abbrev strictTransformSpace : AlgebraicSpaces B S hS :=
  ⟨(strictTransform B S hS f b E).1.toFunctor, (strictTransform B S hS f b E).2.1⟩

/-- The closed immersion of the strict transform of `X` into the base change `X ×_A A'`. -/
abbrev strictTransformSpaceι :
    strictTransformSpace B S hS f b E ⟶ strictTransformPullback B S hS f b :=
  ObjectProperty.homMk (strictTransform B S hS f b E).1.ι

/-- The strict transform of `X` as an algebraic space over `A'`, which is what the second
blowup takes the strict transform of. -/
abbrev strictTransformSpaceToBlowUp : strictTransformSpace B S hS f b E ⟶ A' :=
  strictTransformSpaceι B S hS f b E ≫ strictTransformPullbackToBlowUp B S hS f b

/-- **The ambient base change of the second strict transform maps to the ambient base change of
the composite**: the morphism `X' ×_{A'} A'' ⟶ X ×_A A''` induced by the closed immersion
`X' ⟶ X ×_A A'` of the first strict transform.  Unconditional. -/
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

/-- `AlgebraicGeometry.Space.iteratedStrictTransformSpaceMap` is compatible with the projections
to `X`. -/
@[simp]
theorem iteratedStrictTransformSpaceMap_toSource :
    iteratedStrictTransformSpaceMap B S hS f b c E ≫
        strictTransformPullbackToSource B S hS f (c ≫ b) =
      strictTransformPullbackToSource B S hS (strictTransformSpaceToBlowUp B S hS f b E) c ≫
        strictTransformSpaceι B S hS f b E ≫ strictTransformPullbackToSource B S hS f b :=
  (AlgebraicSpaces.isPullback_fiberProduct B S hS f (c ≫ b)).lift_fst _ _ _

/-- `AlgebraicGeometry.Space.iteratedStrictTransformSpaceMap` is compatible with the projections
to `A''`. -/
@[simp]
theorem iteratedStrictTransformSpaceMap_toBlowUp :
    iteratedStrictTransformSpaceMap B S hS f b c E ≫
        strictTransformPullbackToBlowUp B S hS f (c ≫ b) =
      strictTransformPullbackToBlowUp B S hS (strictTransformSpaceToBlowUp B S hS f b E) c :=
  (AlgebraicSpaces.isPullback_fiberProduct B S hS f (c ≫ b)).lift_snd _ _ _

/-- The condition on the third centre of Stacks 0868: the points of `Y ⊆ A` are the points of
`Z` together with the image under `|b|` of the points of `Z' ⊆ A'`. -/
abbrev IsCompositeCentre (Z : ClosedSubspaces B S hS A.1) (Z' : ClosedSubspaces B S hS A'.1)
    (Y : ClosedSubspaces B S hS A.1) : Prop :=
  Set.range (pointsMap B S hS Y.1.toFunctor Y.1.ι) =
    Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι) ∪
      pointsMap B S hS A'.1 b.hom '' Set.range (pointsMap B S hS Z'.1.toFunctor Z'.1.ι)

end Composition

end AlgebraicGeometry.Space

end
