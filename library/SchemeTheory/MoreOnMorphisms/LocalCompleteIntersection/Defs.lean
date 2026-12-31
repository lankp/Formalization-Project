/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/LocalCompleteIntersection/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import SchemeTheory.Divisors.Immersion
public import SchemeTheory.MorphismsOfSchemes.FiniteTypePoint

/-!
# Local complete intersection morphisms

A morphism of schemes `f : X ⟶ S` is Koszul at a point `x` if it is of finite type at `x` and, on an
open neighbourhood `U` of `x`, factors as a Koszul-regular immersion `U ⟶ P` followed by a smooth
morphism `P ⟶ S`. It is a local complete intersection morphism if it is Koszul at every point.

## Main definitions

* `AlgebraicGeometry.KoszulAt`
* `AlgebraicGeometry.IsLocalCompleteIntersectionMorphism`

## References

* [Stacks Project, Definition 37.62.2 (Tag 069F)](https://stacks.math.columbia.edu/tag/069F)
* [Stacks Project, Definition 29.15.1 (Tag 01T1)](https://stacks.math.columbia.edu/tag/01T1)
* [Stacks Project, Definition 31.22.1 (Tag 063J)](https://stacks.math.columbia.edu/tag/063J)
-/

@[expose] public section

open CategoryTheory
open DCAG.AlgebraicGeometry.RegularIdealSheaf

universe u

namespace AlgebraicGeometry

/-- A morphism of schemes `f : X ⟶ S` is *Koszul at* `x : X` if it is of finite type at `x` and
there are an open neighbourhood `U` of `x`, a scheme `P` smooth over `S` and a Koszul-regular
immersion `i : U ⟶ P` through which the restriction of `f` to `U` factors. -/
@[stacks 069F, sga "6 VIII 1.1" "at a point"]
def KoszulAt {X S : Scheme.{u}} (f : X ⟶ S) (x : X) : Prop :=
  finiteTypeAt f x ∧
    ∃ (U : X.Opens) (_ : x ∈ U) (P : Scheme.{u}) (i : U.toScheme ⟶ P) (π : P ⟶ S)
      (hi : IsImmersion i),
      have : IsImmersion i := hi
      IsKoszulRegularImmersion i ∧ Smooth π ∧ U.ι ≫ f = i ≫ π

/-- A *local complete intersection morphism*, also called a *Koszul morphism*, is a morphism of
schemes that is Koszul at every point of its source. -/
@[stacks 069F, sga "6 VIII 1.1"]
def IsLocalCompleteIntersectionMorphism {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  ∀ x : X, KoszulAt f x

end AlgebraicGeometry
