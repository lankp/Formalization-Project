/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Pushouts/FormalGlueingModulesFlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import Mathlib.CategoryTheory.Comma.Basic
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat.AtAPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenComplement
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SubspacePreimage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackQuasicoherence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentFiniteProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentKernelsOnSite

/-!
# Flat base change in the formal glueing situation for quasi-coherent modules

Let `f : Y ⟶ X`, `Z ⊆ X` be the formal glueing situation of Stacks 0AEV, with `U = X ∖ Z`,
`V = Y ∖ f⁻¹(Z)` and with `j : U ⟶ X`, `j' : V ⟶ Y` the two open immersions.  Let `X' ⟶ X` be a
flat morphism of algebraic spaces and set `Z' = X' ×_X Z` and `Y' = X' ×_X Y`.  Stacks 0AEZ
asserts that the two pullbacks `QCoh(𝒪_X) ⟶ QCoh(𝒪_{X'})` and
`QCoh(Y → X, Z) ⟶ QCoh(Y' → X', Z')` are compatible with the functors of Stacks 0AEW and of
Stacks 0AEX.

This file supplies the base change itself: the data of the pulled-back situation, the
identification of `U'` and `V'` with the base changes of `U` and of `V`, the four comparisons of
inverse images attached to the four faces of the resulting cube, and the pullback of glueing
triples, which underlies the second of the two pullbacks the tag speaks about.  The
compatibility with the functor of Stacks 0AEW is then proved on the two module components of a
glueing triple; the overlap-isomorphism component, and the compatibility with the functor of
Stacks 0AEX, are not proved here, and the section on what is not proved says why.

## Main definitions

* `AlgebraicGeometry.Space.modulePullbackSquareComparison`: for a commutative square of
  algebraic spaces, the comparison `(g')^* ∘ f^* ≅ (f')^* ∘ g^*` of the two ways of transporting
  an `𝒪`-module around it, from the inverse-image composition law of Stacks 03LU.
* `AlgebraicGeometry.Space.moduleBaseChangeMap`: the base change map `g^*f_* ⟶ f'_*(g')^*` of a
  commutative square, as the mate of the comparison of the two composite direct images.

## Main results

* `AlgebraicGeometry.Space.openComplement_preimage`: the inverse image of an open complement is
  the open complement of the inverse image.  This is the generic form of
  `AlgebraicGeometry.Space.FormalGlueingSituation.V_eq_openComplement_preimage`.

## What is not proved

The tag asserts two compatibilities.  The one with the functor of Stacks 0AEW is established on
the two module components of a glueing triple and on no more; the one with the functor of
Stacks 0AEX is not established at all.  Each gap is a separate missing input.

* Compatibility with the functor of **Stacks 0AEX** needs that flat pullback commutes with the
  direct image along a quasi-compact and quasi-separated morphism, which is **Stacks 073K**,
  part (1).  That tag is not proved in this development: what carries it is
  `AlgebraicGeometry.Space.BaseChangeDiagram.baseChangeMap`, which *constructs* the derived base
  change map of Stacks 0736 for a cartesian square of algebraic spaces and characterizes it, and
  which records that neither part (1) nor part (2) of Stacks 073K is proved.  The degree-zero
  shape in which this file would consume it is `HasModuleFlatBaseChange` below, which is
  therefore available only as a hypothesis.
* Compatibility with the functor of **Stacks 0AEW** needs no flatness, only
  "pullback commutes with pullback".  On the two module components of a glueing triple that is
  all it needs, and the two comparisons below supply it.  What is left is the third component,
  the isomorphism over the overlap, and for that the comparison is needed *coherently*.
  Written out, the square to
  be checked is an identity between two composites of the comparison
  `AlgebraicGeometry.Space.modulePullbackCompIso` of Stacks 03LU along three-fold composites
  `V' ⟶ U' ⟶ X' ⟶ X` and `V' ⟶ V ⟶ U ⟶ X`, so it is an instance of the associativity coherence
  of that comparison.  That coherence is **not** proved in this development: the "What is not
  done" section of
  `PropertiesOfAlgebraicSpaces/Spaces/SmallEtaleModulePullbackComp.lean` records it as
  missing, together with the reason — the compatibility of
  `CategoryTheory.Adjunction.leftAdjointUniq` with whiskering, which Mathlib does not have.
  The four faces of the cube are supplied below, so what is missing is exactly the coherence
  between them and nothing else.

A third, smaller thing is left undone, and it is a measurement rather than a missing input.  The
restriction of `pullbackGlueingComma` to the glueing data of Stacks 0AEW is not assembled as a
functor `QCoh(Y → X, Z) ⥤ QCoh(Y' → X', Z')`.  The application of
`CategoryTheory.ObjectProperty.lift` that would do it exhausts the heartbeat budget at `whnf`,
with the property given explicitly as a named `CategoryTheory.ObjectProperty` and the
inclusion's type pinned; the cost is in the invertibility conjunct of the property, read through
the inclusion — merely *stating* `IsIso ((P.ι ⋙ pullbackGlueingComma).obj t).hom` for a
`t` in the glueing data already exhausts it, although the same statement with
`pullbackGlueingComma.obj t.obj` in place of the composite is cheap, and that is how
`pullbackGlueingComma_obj_property` is phrased.  Assembling the functor by hand instead, with
its two functor laws inherited from those of `pullbackGlueingComma` through
`CategoryTheory.ObjectProperty.hom_ext`, elaborates but exhausts the memory of the kernel on
those two laws.  Everything the lift consumes is proved — `pullbackGlueingComma_obj_property` is
exactly its hypothesis — so nothing mathematical is missing.  This is the same measurement that
the implementation notes of
`PushoutsOfAlgebraicSpaces/Spaces/Pushouts/FormalGlueingModulesAdjunction.lean` record for
whole-functor identities at these concrete categories of modules.

## Implementation notes

The pulled-back situation is **given** rather than constructed.  Producing a
`AlgebraicGeometry.Space.FormalGlueingSituation` over `X'` from one over `X` would ask for the
stability under base change of quasi-compactness, quasi-separatedness, closedness, finite
presentation of the closed part, the isomorphism over the closed part, and flatness along its
inverse image; none of that is the content of Stacks 0AEZ, and the tag itself only says
"set `Z' = X' ×_X Z` and `Y' = X' ×_X Y`".  `FlatBaseChange` accordingly records the second
situation together with the cartesian identifications, which is what the two pullback functors
and the comparisons consume.  Of the open parts only the morphisms `U' ⟶ U` and `V' ⟶ V` are
carried; that they are base changes is proved, not assumed, from `Z' = X' ×_X Z` by
`U_eq` and `V_eq`.

The four comparisons are all instances of one construction,
`AlgebraicGeometry.Space.modulePullbackSquareComparison`, which is the pattern that
`AlgebraicGeometry.Space.FormalGlueingSituation.overlapPullbackComparison` already follows for
the glueing square itself: the inverse-image composition law of Stacks 03LU on each of the two
legs, interpolated by the transport along the equality of the two composites.

The pullback on glueing triples is `CategoryTheory.Comma.map` for the two comparisons over the
overlap, so its functoriality is a functoriality of comma categories and no functor law is
proved at the concrete categories of modules.  This is the discipline the files for
Stacks 0AEW, Stacks 0AEX and Stacks 0AEY record, for the reason given there.  The statement that
it restricts to the glueing data of Stacks 0AEW carries the inverse-image factor of Stacks 03DO
for `U' ⟶ U` and for `Y' ⟶ Y`, in exactly the shape in which
`AlgebraicGeometry.Space.HasLocalInverseImagePresentations` provides it, because the two outer
components of a glueing triple are required to be quasi-coherent and Stacks 03GA is conditional
here; the pullback `QCoh(𝒪_X) ⥤ QCoh(𝒪_{X'})` of the tag is
`AlgebraicGeometry.Space.quasicoherentPullback` for `X' ⟶ X`, under the same hypothesis, and is
not restated.

The module universe is the universe `u` of the schemes, because
`AlgebraicGeometry.Space.modulePullback` exists only there.

## References

* [Stacks Project, Tag 0AEZ](https://stacks.math.columbia.edu/tag/0AEZ)
* [Stacks Project, Tag 0AEV](https://stacks.math.columbia.edu/tag/0AEV)
* [Stacks Project, Tag 0AEW](https://stacks.math.columbia.edu/tag/0AEW)
* [Stacks Project, Tag 0AEX](https://stacks.math.columbia.edu/tag/0AEX)
* [Stacks Project, Tag 073K](https://stacks.math.columbia.edu/tag/073K)
* [Stacks Project, Tag 0736](https://stacks.math.columbia.edu/tag/0736)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03GA](https://stacks.math.columbia.edu/tag/03GA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Open complements and inverse images -/

/-- The inverse image of the open complement of a subfunctor is the open complement of its
inverse image: a section of the source lies in the first exactly when every restriction of its
image which factors through the subfunctor is over an empty scheme, and naturality turns that
into the defining condition of the second.

This is the generic form of
`AlgebraicGeometry.Space.FormalGlueingSituation.V_eq_openComplement_preimage`, which is the case
of the closed part of a formal glueing situation and the morphism glued along. -/
theorem openComplement_preimage {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (T : Subfunctor G)
    (g : F ⟶ G) :
    (openComplement B S hS T).preimage g = openComplement B S hS (T.preimage g) := by
  ext A x
  simp only [openComplement, Subfunctor.preimage_obj, Set.mem_preimage]
  constructor <;> intro hx A' a ha <;> apply hx A' a <;>
    simpa only [NatTrans.naturality_apply] using ha

/-! ### The two comparisons attached to a commutative square -/

variable {B S hS}

section Square

variable {X Y X' Y' : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y')
    (g' : X' ⟶ X)

/-- **The comparison `(g')^* ∘ f^* ≅ (f')^* ∘ g^*` of inverse images around a commutative
square** of algebraic spaces: both composites are the inverse image along the common composite
`X' ⟶ Y` of the square, by the inverse-image half of Stacks 03LU.

This is the construction that
`AlgebraicGeometry.Space.FormalGlueingSituation.overlapPullbackComparison` performs for the
glueing square of Stacks 0AEV. -/
def modulePullbackSquareComparison (comm : g' ≫ f = f' ≫ g) :
    modulePullback B S hS f ⋙ modulePullback B S hS g' ≅
      modulePullback B S hS g ⋙ modulePullback B S hS f' :=
  modulePullbackCompIso B S hS g' f ≪≫
    eqToIso (congrArg (fun k : X' ⟶ Y => modulePullback B S hS k) comm) ≪≫
    (modulePullbackCompIso B S hS f' g).symm

/-- **The base change map `g^*f_* ⟶ f'_*(g')^*`** attached to a commutative square of algebraic
spaces: the mate, under the two adjunctions of Stacks 03LU for the two horizontal morphisms, of
the comparison `(g')_* ∘ f_* ≅ (f')_* ∘ g_*` of the two composite direct images around the
square.

No flatness is used: the map exists for every commutative square.  Flatness of `g` is what makes
it invertible, which is `AlgebraicGeometry.Space.HasModuleFlatBaseChange`. -/
def moduleBaseChangeMap (comm : g' ≫ f = f' ≫ g) :
    modulePushforward B S hS f ⋙ modulePullback B S hS g ⟶
      modulePullback B S hS g' ⋙ modulePushforward B S hS f' :=
  (mateEquiv (modulePullbackAdjunction B S hS g')
      (modulePullbackAdjunction B S hS g)).symm
    (TwoSquare.mk _ _ _ _
      ((modulePushforwardCompIso B S hS g' f).hom ≫
        eqToHom (congrArg (fun k : X' ⟶ Y => modulePushforward B S hS k) comm) ≫
        (modulePushforwardCompIso B S hS f' g).inv))

end Square

end AlgebraicGeometry.Space

end
