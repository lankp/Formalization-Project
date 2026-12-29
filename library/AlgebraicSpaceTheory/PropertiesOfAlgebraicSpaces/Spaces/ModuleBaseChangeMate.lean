/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleBaseChangeMate.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardCompIsoAssoc
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.Pushouts.FormalGlueingModulesAdjunction
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.Pushouts.FormalGlueingModulesFlatBaseChange
public import Preliminaries.Categories.Adjunction.BaseChangeSquare
public import Preliminaries.CohomologyOnSites.DerivedPushforward.BaseChangePastingOnRingedTopoi

/-!
# The degree-zero base change map of a square of algebraic spaces, characterized

Let

```
X' --g'--> X
|f'         |f
v           v
Y' --g-->  Y
```

be a commutative square of algebraic spaces over a scheme `S` contained in a big fppf site `B`.
`AlgebraicGeometry.Space.moduleBaseChangeMap` is the degree-zero base change map
`g^*f_* ⟶ f'_*(g')^*` of the square, defined as the mate, under the two adjunctions of
**Stacks 03LU** for the two *horizontal* morphisms, of the comparison of the two composite direct
images around the square.  This file identifies it with the mate under the two adjunctions of the
*vertical* morphisms of the comparison of the two composite inverse images, and derives from that
identification the adjoint characterization the source gives the map by:  under `(f')^* ⊣ f'_*`
it is the inverse image along `g'` of the counit of `f^* ⊣ f_*`, transported across the
comparison of the two composite inverse images.

The invertibility of this map for a cartesian square with `g` flat and `f` quasi-compact and
quasi-separated is the degree-zero clause of **Stacks 073K**, part (1), which this development
does not prove;  what is established here is the characterization of the map whose invertibility
that clause asserts.

## Main results

* `AlgebraicGeometry.Space.conjugateEquiv_modulePullbackCompIso_inv` and
  `AlgebraicGeometry.Space.conjugateEquiv_modulePullbackCompIso_hom`: the comparison of direct
  images along a composite of **Stacks 03LU** is the conjugate of the comparison of inverse
  images, in both directions.
* `AlgebraicGeometry.Space.conjugateEquiv_modulePullbackSquareComparison_inv`: the same for the
  two comparisons attached to a commutative square.  Its third ingredient, that the transport of
  inverse images along an equality of morphisms is the mate of the transport of direct images, is
  `AlgebraicGeometry.Space.conjugateEquiv_eqToHom_modulePullback`.
* `AlgebraicGeometry.Space.moduleBaseChangeMap_eq_mateEquiv`: **the base change map is the mate,
  under the two adjunctions of the vertical morphisms, of the comparison of the two composite
  inverse images.**  The two mates agree by `CategoryTheory.iterated_mateEquiv_conjugateEquiv`,
  which applies because all four functors of the square of inverse images are left adjoints.
* `AlgebraicGeometry.Space.pasteBaseComm`: two commutative squares stacked along the base paste
  to a commutative rectangle.

## What is not proved

**The pasting law is not proved here.**  The degree-zero shape of **Stacks 0E47** — that the base
change map of a rectangle obtained by stacking two squares along the base is the composite of the
two base change maps, read through the comparisons of **Stacks 03LU** for the two composite
horizontal legs — is exactly the instantiation of the two lemmas
`DCAG.Cohomology.DerivedBaseChangePasting.squareComparison_horizontal` and
`DCAG.Cohomology.DerivedBaseChangePasting.baseChangeMate_horizontal` at the inverse and direct
images of `𝒪`-modules on algebraic spaces, and every input those two lemmas ask for is available:
the associativity coherence `AlgebraicGeometry.Space.modulePullbackCompIsoAssoc`, the two
compatibilities `AlgebraicGeometry.Space.modulePullbackCompIso_congr_left` and
`AlgebraicGeometry.Space.modulePullbackCompIso_congr_right` of the comparison with an equality of
either of its two morphisms, and the adjoint characterization above.  The instantiation elaborates
and is rejected by the kernel, which runs out of its budget on it:  the comparison of iterated
inverse images around a rectangle is a twenty-fold application at the module categories of six
algebraic spaces, and checking it reaches into
`AlgebraicGeometry.Space.modulePullback`.  Splitting the argument into the abstract lemma plus a
single instantiation, which is what those two lemmas exist for, is not by itself enough here.

## References

* [Stacks Project, Tag 073K](https://stacks.math.columbia.edu/tag/073K)
* [Stacks Project, Tag 0E47](https://stacks.math.columbia.edu/tag/0E47)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedBaseChangePasting (transportNatTrans)

universe u

namespace AlgebraicGeometry.Space

/-- The transport along an equality of functors, componentwise, is the canonical identification
of the two functors.  The componentwise form is a projection out of an explicit structure and so
reduces, which the canonical identification does not while the equality is a variable. -/
theorem eqToHom_eq_transportNatTrans {A C : Type*} [Category A] [Category C] {F G : A ⥤ C}
    (e : F = G) : eqToHom e = transportNatTrans e := by
  subst e
  ext M
  simp [transportNatTrans]

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Conjugate

variable {X Y Z : AlgebraicSpaces B S hS}

/-- **The comparison of direct images along a composite is the conjugate of the comparison of
inverse images.**  The inverse image comparison of **Stacks 03LU** is the comparison of left
adjoints induced by the direct image comparison, and the conjugate of such a comparison is the
morphism it was induced by. -/
theorem conjugateEquiv_modulePullbackCompIso_inv (f : X ⟶ Y) (g : Y ⟶ Z) :
    conjugateEquiv ((modulePullbackAdjunction B S hS g).comp (modulePullbackAdjunction B S hS f))
        (modulePullbackAdjunction B S hS (f ≫ g)) (modulePullbackCompIso B S hS f g).inv =
      (modulePushforwardCompIso B S hS f g).hom := by
  rw [modulePullbackCompIso_eq_leftAdjointCompIso]
  exact Adjunction.conjugateEquiv_leftAdjointCompIso_inv _ _ _ _

/-- The conjugate of the forward direction of the comparison of inverse images along a composite
is the inverse of the comparison of direct images. -/
theorem conjugateEquiv_modulePullbackCompIso_hom (f : X ⟶ Y) (g : Y ⟶ Z) :
    conjugateEquiv (modulePullbackAdjunction B S hS (f ≫ g))
        ((modulePullbackAdjunction B S hS g).comp (modulePullbackAdjunction B S hS f))
        (modulePullbackCompIso B S hS f g).hom =
      (modulePushforwardCompIso B S hS f g).inv := by
  refine (Iso.comp_hom_eq_id (modulePushforwardCompIso B S hS f g)).1 ?_
  rw [← conjugateEquiv_modulePullbackCompIso_inv f g, conjugateEquiv_comp]
  simp

end Conjugate

section Square

variable {X Y X' Y' : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y')
    (g' : X' ⟶ X)

/-- The comparison of the two composite direct images around a commutative square is the
conjugate of the comparison of the two composite inverse images. -/
theorem conjugateEquiv_modulePullbackSquareComparison_inv (comm : g' ≫ f = f' ≫ g) :
    conjugateEquiv ((modulePullbackAdjunction B S hS f).comp
          (modulePullbackAdjunction B S hS g'))
        ((modulePullbackAdjunction B S hS g).comp (modulePullbackAdjunction B S hS f'))
        (modulePullbackSquareComparison f g f' g' comm).inv =
      (modulePushforwardCompIso B S hS g' f).hom ≫
        eqToHom (congrArg (fun k : X' ⟶ Y => modulePushforward B S hS k) comm) ≫
        (modulePushforwardCompIso B S hS f' g).inv := by
  have hα : (modulePullbackSquareComparison f g f' g' comm).inv =
      (modulePullbackCompIso B S hS f' g).hom ≫
        eqToHom (congrArg (fun k : X' ⟶ Y => modulePullback B S hS k) comm).symm ≫
        (modulePullbackCompIso B S hS g' f).inv := by
    rw [modulePullbackSquareComparison]
    simp
  rw [hα, ← conjugateEquiv_comp _ (modulePullbackAdjunction B S hS (f' ≫ g)),
    ← conjugateEquiv_comp _ (modulePullbackAdjunction B S hS (g' ≫ f)),
    conjugateEquiv_modulePullbackCompIso_inv, conjugateEquiv_eqToHom_modulePullback comm,
    conjugateEquiv_modulePullbackCompIso_hom, Category.assoc]

/-- **The base change map is the mate of the comparison of the two composite inverse images**
around the square, under the two adjunctions of the vertical morphisms.  It is defined as the
mate of the comparison of the two composite direct images under the two adjunctions of the
horizontal morphisms, and the two descriptions agree because iterating the mates operation on a
square all of whose four functors are left adjoints gives the conjugate. -/
theorem moduleBaseChangeMap_eq_mateEquiv (comm : g' ≫ f = f' ≫ g) :
    moduleBaseChangeMap f g f' g' comm =
      mateEquiv (modulePullbackAdjunction B S hS f) (modulePullbackAdjunction B S hS f')
        (TwoSquare.mk (modulePullback B S hS g) (modulePullback B S hS f)
          (modulePullback B S hS f') (modulePullback B S hS g')
          (modulePullbackSquareComparison f g f' g' comm).inv) := by
  refine (mateEquiv (modulePullbackAdjunction B S hS g')
    (modulePullbackAdjunction B S hS g)).injective ?_
  rw [moduleBaseChangeMap, Equiv.apply_symm_apply]
  exact ((iterated_mateEquiv_conjugateEquiv (modulePullbackAdjunction B S hS f)
        (modulePullbackAdjunction B S hS f') (modulePullbackAdjunction B S hS g)
        (modulePullbackAdjunction B S hS g') _).trans
      (conjugateEquiv_modulePullbackSquareComparison_inv f g f' g' comm)).symm

/-- The comparison of the two composite inverse images around a square, backwards, written out as
its three factors. -/
theorem modulePullbackSquareComparison_inv_eq (comm : g' ≫ f = f' ≫ g) :
    (modulePullbackSquareComparison f g f' g' comm).inv =
      (modulePullbackCompIso B S hS f' g).hom ≫
        transportNatTrans (congrArg (fun k : X' ⟶ Y => modulePullback B S hS k) comm).symm ≫
        (modulePullbackCompIso B S hS g' f).inv := by
  rw [modulePullbackSquareComparison, ← eqToHom_eq_transportNatTrans]
  simp

end Square

section Paste

variable {X X' X'' Y Y' Y'' : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y')
    (g' : X' ⟶ X) (h : Y'' ⟶ Y') (f'' : X'' ⟶ Y'') (h' : X'' ⟶ X')

/-- **Stacking two commutative squares along the base**: the outer rectangle commutes. -/
theorem pasteBaseComm (comm₁ : g' ≫ f = f' ≫ g) (comm₂ : h' ≫ f' = f'' ≫ h) :
    (h' ≫ g') ≫ f = f'' ≫ (h ≫ g) := by
  rw [Category.assoc, comm₁, ← Category.assoc, comm₂, Category.assoc]

end Paste

end AlgebraicGeometry.Space

end
