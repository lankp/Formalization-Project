/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/FibreOfOpenRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.GenericFibre.DenseOpenGeometricallyIrreducible
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The fibres of an open subscheme of the source

Let `f : X ⟶ Y` be a morphism of schemes and let `U` be an open subscheme of `X`. The fibre of
`U ⟶ Y` over a point `y` is the trace of `U` on the fibre of `f` over `y`.

## Main results

* `AlgebraicGeometry.isPullback_fiberι_fiberToSpecResidueField`: the cartesian square of a fibre.
* `AlgebraicGeometry.fiberOpensIso`: the isomorphism of the fibre of `U` with the trace.
* `AlgebraicGeometry.geometricallyIrreducible_opens_fiber_iff`: one is geometrically irreducible
  over `κ(y)` if and only if the other is.
* `AlgebraicGeometry.geometricallyIrreducible_fiberToSpecResidueField_of_dense_opens_comp`: a fibre
  is geometrically irreducible if the fibre of a dense open is.

## References

* [Stacks Project, Lemma 37.27.5 (Tag 0559)](https://stacks.math.columbia.edu/tag/0559)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (y : Y) (U : X.Opens)

/-- The defining pullback square of the scheme-theoretic fibre of `f` at `y`: the embedding of the
fibre into `X` and the map to `Spec κ(y)` are the two legs of the pullback of `f` along
`Y.fromSpecResidueField y`. -/
@[ega "III 4.7.1" "X_y = X ×_Y Spec(κ(y))",
  ega "IV 11.2.8" "partial",
  ega "IV 9.4.1" "X_s = X ×_S Spec κ(s)"]
theorem isPullback_fiberι_fiberToSpecResidueField :
    IsPullback (f.fiberι y) (f.fiberToSpecResidueField y) f (Y.fromSpecResidueField y) :=
  IsPullback.of_hasPullback f (Y.fromSpecResidueField y)

/-- The trace of an open subscheme `U ⊆ X` on the fibre of `f` at `y`, mapped to `Spec κ(y)`, is the
fibre at `y` of the restriction `U.ι ≫ f : U ⟶ Y`. -/
theorem isPullback_fiberToSpecResidueField_comp_opens :
    IsPullback (f.fiberι y ∣_ U)
      ((f.fiberι y ⁻¹ᵁ U).ι ≫ f.fiberToSpecResidueField y) (U.ι ≫ f)
      (Y.fromSpecResidueField y) :=
  (isPullback_morphismRestrict (f.fiberι y) U).paste_vert
    (isPullback_fiberι_fiberToSpecResidueField f y)

/-- The trace of an open subscheme `U ⊆ X` on the fibre of `f` at `y` is isomorphic to the fibre at
`y` of the restriction `U.ι ≫ f : U ⟶ Y`. -/
noncomputable def fiberOpensIso :
    (f.fiberι y ⁻¹ᵁ U).toScheme ≅ (U.ι ≫ f).fiber y :=
  (isPullback_fiberToSpecResidueField_comp_opens f y U).isoPullback

/-- The isomorphism `AlgebraicGeometry.fiberOpensIso` is compatible with the maps to `Spec κ(y)`. -/
@[reassoc (attr := simp)]
theorem fiberOpensIso_hom_fiberToSpecResidueField :
    (fiberOpensIso f y U).hom ≫ (U.ι ≫ f).fiberToSpecResidueField y =
      (f.fiberι y ⁻¹ᵁ U).ι ≫ f.fiberToSpecResidueField y :=
  (isPullback_fiberToSpecResidueField_comp_opens f y U).isoPullback_hom_snd

/-- The fibre at `y` of the restriction of `f` to an open subscheme `U` of its source is
geometrically irreducible exactly when the trace of `U` on the fibre of `f` at `y` is geometrically
irreducible over `κ(y)`. -/
theorem geometricallyIrreducible_opens_fiber_iff :
    GeometricallyIrreducible ((f.fiberι y ⁻¹ᵁ U).ι ≫ f.fiberToSpecResidueField y) ↔
      GeometricallyIrreducible ((U.ι ≫ f).fiberToSpecResidueField y) := by
  have : MorphismProperty.RespectsIso @GeometricallyIrreducible.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  rw [← fiberOpensIso_hom_fiberToSpecResidueField f y U]
  exact MorphismProperty.cancel_left_of_respectsIso (P := @GeometricallyIrreducible) _ _

/-- If an open subscheme `U` of the source of `f` is dense in the fibre of `f` at `y`, and the fibre
at `y` of the restriction `U ⟶ Y` of `f` is geometrically irreducible, then the fibre of `f` at `y`
is geometrically irreducible. -/
theorem geometricallyIrreducible_fiberToSpecResidueField_of_dense_opens_comp
    (hU : Dense ((f.fiberι y ⁻¹ᵁ U : (f.fiber y).Opens) : Set ↥(f.fiber y)))
    (h : GeometricallyIrreducible ((U.ι ≫ f).fiberToSpecResidueField y)) :
    GeometricallyIrreducible (f.fiberToSpecResidueField y) :=
  geometricallyIrreducible_fiberToSpecResidueField_of_dense_open f y U hU
    ((geometricallyIrreducible_opens_fiber_iff f y U).mpr h)

end AlgebraicGeometry
