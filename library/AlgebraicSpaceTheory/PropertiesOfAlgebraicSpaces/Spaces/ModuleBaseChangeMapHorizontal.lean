/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleBaseChangeMapHorizontal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleBaseChangeHorizontal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleBaseChangeMate
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleEtaleBaseChangeUnitSquare
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleHigherPushforwardEtaleBaseChange
public import Preliminaries.Categories.Adjunction.MateOfUnitSquare
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.BaseChangeMatePasting

/-!
# The base change map in degree zero as a mate

Let `g' ≫ f = f' ≫ g` be a commutative square of algebraic spaces with `f : X ⟶ Y` and `g : Y' ⟶ Y`.

## Main definitions

* `AlgebraicGeometry.Space.modulePushforwardSquareComparisonIso`: the isomorphism
  `g'_* ∘ f_* ≅ f'_* ∘ g_*` of the two composite direct images around the square.

## Main results

* `AlgebraicGeometry.Space.moduleBaseChangeMap_eq_mate`: the base change map is the mate of
  `modulePushforwardSquareComparisonIso`.

## References

* [Stacks Project, Tag 0E47](https://stacks.math.columbia.edu/tag/0E47)
* [Stacks Project, Tag 073K](https://stacks.math.columbia.edu/tag/073K)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Square

variable {X Y X' Y' : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y')
    (g' : X' ⟶ X)

/-- The comparison `g'_* ∘ f_* ≅ f'_* ∘ g_*` of the two composite direct images around a commutative
square of algebraic spaces: both composites are the direct image along the common composite
`g' ≫ f = f' ≫ g` of the square (Stacks 03LU). -/
def modulePushforwardSquareComparisonIso (comm : g' ≫ f = f' ≫ g) :
    modulePushforward B S hS g' ⋙ modulePushforward B S hS f ≅
      modulePushforward B S hS f' ⋙ modulePushforward B S hS g :=
  modulePushforwardCompIso B S hS g' f ≪≫
    eqToIso (congrArg (fun k : X' ⟶ Y ↦ modulePushforward B S hS k) comm) ≪≫
    (modulePushforwardCompIso B S hS f' g).symm

/-- The forward direction of `AlgebraicGeometry.Space.modulePushforwardSquareComparisonIso` is the
comparison morphism `AlgebraicGeometry.Space.modulePushforwardSquareComparison`. -/
theorem modulePushforwardSquareComparisonIso_hom (comm : g' ≫ f = f' ≫ g) :
    (modulePushforwardSquareComparisonIso f g f' g' comm).hom =
      modulePushforwardSquareComparison B S hS g' f' f g comm := rfl

/-- The comparison `AlgebraicGeometry.Space.modulePushforwardSquareComparisonIso` of the two
composite direct images around a square is the conjugate of the comparison of the two composite
inverse images. -/
theorem conjugateEquiv_modulePullbackSquareComparison_inv_eq (comm : g' ≫ f = f' ≫ g) :
    conjugateEquiv ((modulePullbackAdjunction B S hS f).comp
          (modulePullbackAdjunction B S hS g'))
        ((modulePullbackAdjunction B S hS g).comp (modulePullbackAdjunction B S hS f'))
        (modulePullbackSquareComparison f g f' g' comm).inv =
      (modulePushforwardSquareComparisonIso f g f' g' comm).hom :=
  conjugateEquiv_modulePullbackSquareComparison_inv f g f' g' comm

/-- The degree-zero base change map is the base change mate `DCAG.Cohomology.BaseChange.mate` of the
comparison of the two composite direct images around the square. -/
theorem moduleBaseChangeMap_eq_mate (comm : g' ≫ f = f' ≫ g) :
    moduleBaseChangeMap f g f' g' comm =
      DCAG.Cohomology.BaseChange.mate (modulePullbackAdjunction B S hS g)
        (modulePullbackAdjunction B S hS g') (modulePushforward B S hS f)
        (modulePushforward B S hS f') (modulePushforwardSquareComparisonIso f g f' g' comm) := by
  rw [DCAG.Cohomology.BaseChange.mate_eq_mateEquiv_vertical
    (modulePullbackAdjunction B S hS g) (modulePullbackAdjunction B S hS g')
    (modulePushforwardSquareComparisonIso f g f' g' comm)
    (modulePullbackAdjunction B S hS f) (modulePullbackAdjunction B S hS f')
    (TwoSquare.mk (modulePullback B S hS g) (modulePullback B S hS f)
      (modulePullback B S hS f') (modulePullback B S hS g')
      (modulePullbackSquareComparison f g f' g' comm).inv)
    (conjugateEquiv_modulePullbackSquareComparison_inv_eq f g f' g' comm)]
  exact moduleBaseChangeMap_eq_mateEquiv f g f' g' comm

end Square

end AlgebraicGeometry.Space
