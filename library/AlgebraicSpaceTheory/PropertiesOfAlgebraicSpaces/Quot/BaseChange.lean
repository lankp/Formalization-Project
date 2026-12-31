/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/RelativeHom.lean and
StacksFrontier/AlgebraicGeometry/Quot/CoherentStackIsoInvariance.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSite

/-!
# The base change of a morphism of algebraic spaces along schemes

Let $f \colon X \to Y$ be a morphism of algebraic spaces over `S`.  A scheme `T` with a morphism to
`Y` gives the base change $X_T = X \times_Y T$, a functor of `T` with values in the algebraic spaces
over `X`.

## Main definitions

* `AlgebraicGeometry.Space.SchemesOver`: the schemes of the site with a morphism to `Y`.
* `AlgebraicGeometry.Space.baseChangeSpace`: the base change, with the projections
  `AlgebraicGeometry.Space.baseChangeProjection` to `X` and
  `AlgebraicGeometry.Space.baseChangeInclusion` to `T`.
* `AlgebraicGeometry.Space.baseChangeMap`, `AlgebraicGeometry.Space.baseChangeOver`: its
  functoriality.

## Main results

* `AlgebraicGeometry.Space.isPullback_baseChangeMap`: the square of $X_U \to X_T$ over $U \to T$ is
  cartesian.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- The schemes of the big fppf site with a morphism to the algebraic space `Y`. -/
abbrev SchemesOver (Y : AlgebraicSpaces B S hS) :=
  CostructuredArrow (schemeSpaceFunctor B S hS) Y

/-- The base change $X_T = X \times_Y T$ of $f \colon X \to Y$ along a scheme `T` over `Y`. -/
def baseChangeSpace (f : X ⟶ Y) (T : SchemesOver Y) : AlgebraicSpaces B S hS :=
  AlgebraicSpaces.fiberProduct B S hS f T.hom

/-- The projection $X_T \to X$. -/
def baseChangeProjection (f : X ⟶ Y) (T : SchemesOver Y) : baseChangeSpace f T ⟶ X :=
  ObjectProperty.homMk (pullback.fst f.hom T.hom.hom)

/-- The projection $X_T \to T$. -/
def baseChangeInclusion (f : X ⟶ Y) (T : SchemesOver Y) :
    baseChangeSpace f T ⟶ (schemeSpaceFunctor B S hS).obj T.left :=
  ObjectProperty.homMk (pullback.snd f.hom T.hom.hom)

/-- The base change is a fibre product. -/
theorem isPullback_baseChangeSpace (f : X ⟶ Y) (T : SchemesOver Y) :
    IsPullback (baseChangeProjection f T) (baseChangeInclusion f T) f T.hom :=
  AlgebraicSpaces.isPullback_fiberProduct B S hS f T.hom

/-- The morphism $X_U \to X_T$ induced by a morphism $U \to T$ of schemes over `Y`. -/
def baseChangeMap (f : X ⟶ Y) {U T : SchemesOver Y} (g : U ⟶ T) :
    baseChangeSpace f U ⟶ baseChangeSpace f T :=
  (isPullback_baseChangeSpace f T).lift (baseChangeProjection f U)
    (baseChangeInclusion f U ≫ (schemeSpaceFunctor B S hS).map g.left) (by
      rw [Category.assoc, CostructuredArrow.w g]
      exact (isPullback_baseChangeSpace f U).w)

/-- The induced morphisms commute with the projections to `X`. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_comp_projection (f : X ⟶ Y) {U T : SchemesOver Y} (g : U ⟶ T) :
    baseChangeMap f g ≫ baseChangeProjection f T = baseChangeProjection f U :=
  (isPullback_baseChangeSpace f T).lift_fst _ _ _

/-- The induced morphisms commute with the projections to the schemes. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_comp_inclusion (f : X ⟶ Y) {U T : SchemesOver Y} (g : U ⟶ T) :
    baseChangeMap f g ≫ baseChangeInclusion f T =
      baseChangeInclusion f U ≫ (schemeSpaceFunctor B S hS).map g.left :=
  (isPullback_baseChangeSpace f T).lift_snd _ _ _

/-- The morphism induced by the identity is the identity. -/
@[simp]
theorem baseChangeMap_id (f : X ⟶ Y) (T : SchemesOver Y) :
    baseChangeMap f (𝟙 T) = 𝟙 (baseChangeSpace f T) :=
  (isPullback_baseChangeSpace f T).hom_ext (by simp) (by simp)

/-- The morphism induced by a composite is the composite of the induced morphisms. -/
theorem baseChangeMap_comp (f : X ⟶ Y) {V U T : SchemesOver Y} (g : V ⟶ U) (h : U ⟶ T) :
    baseChangeMap f (g ≫ h) = baseChangeMap f g ≫ baseChangeMap f h :=
  (isPullback_baseChangeSpace f T).hom_ext (by simp) (by simp)

/-- The square of $X_U \to X_T$ over $U \to T$ is cartesian. -/
theorem isPullback_baseChangeMap (f : X ⟶ Y) {U T : SchemesOver Y} (g : U ⟶ T) :
    IsPullback (baseChangeMap f g) (baseChangeInclusion f U) (baseChangeInclusion f T)
      ((schemeSpaceFunctor B S hS).map g.left) := by
  refine .of_right ?_ (baseChangeMap_comp_inclusion f g) (isPullback_baseChangeSpace f T)
  rw [baseChangeMap_comp_projection, CostructuredArrow.w g]
  exact isPullback_baseChangeSpace f U

/-- The base change of $f \colon X \to Y$ along the schemes over `Y`, as a functor to the algebraic
spaces over `X`. -/
def baseChangeOver (f : X ⟶ Y) : SchemesOver Y ⥤ Over X where
  obj T := Over.mk (baseChangeProjection f T)
  map g := Over.homMk (baseChangeMap f g) (baseChangeMap_comp_projection f g)
  map_id T := by
    ext
    simp
  map_comp g h := by
    ext
    simp [baseChangeMap_comp]

end AlgebraicGeometry.Space
