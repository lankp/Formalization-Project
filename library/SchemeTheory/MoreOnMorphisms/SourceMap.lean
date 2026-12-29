/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/SourceMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Functoriality of the scheme-theoretic fibre in the source

Mathlib's `AlgebraicGeometry.Scheme.Hom.fiber` is functorial in the target variable only: there
is no comparison morphism between `(i ≫ f).fiber y` and `f.fiber y` for a morphism `i : Z ⟶ X`
of sources. This file supplies it, together with the structural fact that makes it useful: the
comparison morphism is the base change of `i` along `f.fiberι y`, so every property stable under
base change transfers to it, and its set-theoretic image is the preimage of the image of `i`.

The intended consumer is a closed subscheme `Z ⊆ X` cut out by an ideal sheaf `I`. There the
comparison identifies the fibre of `Z` over `y` with the part of the fibre of `X` over `y` that
lies in the support of `I`, which is the form in which Stacks 053R speaks about `Z_s`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.fiberMap`: the morphism `(i ≫ f).fiber y ⟶ f.fiber y` induced by
  `i : Z ⟶ X`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isPullback_fiberMap`: `fiberMap` is the base change of `i` along
  the fibre inclusion `f.fiberι y`.

## Implementation notes

`fiberMap` takes the ambient morphism first, so that it reads `f.fiberMap i y`; the top-level
name `AlgebraicGeometry.fiberMap` is already taken by the comparison morphism of fibres over two
different bases.

The two morphisms out of `(i ≫ f).fiber y` to `Spec (Y.residueField y)` agree with each other
through `fiberMap` by `fiberMap_fiberToSpecResidueField`, so the comparison is a morphism of
`Spec (Y.residueField y)`-schemes; this is recorded at the level of morphisms rather than of
points, which is strictly stronger than the compatibility a consumer of the homeomorphism needs.

`range_fiberMap` is proved by transporting `AlgebraicGeometry.Scheme.Pullback.range_snd` along
`CategoryTheory.IsPullback.isoPullback`, since the range of a pullback projection is a genuine
fact about the carrier of a fibre product of schemes and not a formal consequence of the
universal property.

## References

* [Stacks Project, Tag 053R](https://stacks.math.columbia.edu/tag/053R)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {X Y Z : Scheme.{u}}

/-- The morphism of scheme-theoretic fibres induced by precomposition: for `i : Z ⟶ X` and
`f : X ⟶ Y`, a morphism `(i ≫ f).fiber y ⟶ f.fiber y` over `Spec (Y.residueField y)` whose
composite with the fibre inclusion of `f` is the fibre inclusion of `i ≫ f` followed by `i`. -/
public noncomputable def Scheme.Hom.fiberMap (f : X ⟶ Y) (i : Z ⟶ X) (y : Y) :
    (i ≫ f).fiber y ⟶ f.fiber y :=
  pullback.lift ((i ≫ f).fiberι y ≫ i) ((i ≫ f).fiberToSpecResidueField y)
    (by rw [Category.assoc]; exact (i ≫ f).fiber_fac y)

/-- Following the comparison morphism by the fibre inclusion of `f` is the fibre inclusion of
`i ≫ f` followed by `i`. -/
@[reassoc (attr := simp)]
public lemma Scheme.Hom.fiberMap_fiberι (f : X ⟶ Y) (i : Z ⟶ X) (y : Y) :
    f.fiberMap i y ≫ f.fiberι y = (i ≫ f).fiberι y ≫ i :=
  pullback.lift_fst _ _ _

/-- The comparison morphism of fibres is a morphism over `Spec (Y.residueField y)`. -/
@[reassoc (attr := simp)]
public lemma Scheme.Hom.fiberMap_fiberToSpecResidueField (f : X ⟶ Y) (i : Z ⟶ X) (y : Y) :
    f.fiberMap i y ≫ f.fiberToSpecResidueField y = (i ≫ f).fiberToSpecResidueField y :=
  pullback.lift_snd _ _ _

/-- The comparison morphism of fibres is the base change of `i` along the fibre inclusion. -/
public theorem Scheme.Hom.isPullback_fiberMap (f : X ⟶ Y) (i : Z ⟶ X) (y : Y) :
    IsPullback (f.fiberMap i y) ((i ≫ f).fiberι y) (f.fiberι y) i := by
  have houter : IsPullback ((i ≫ f).fiberToSpecResidueField y) ((i ≫ f).fiberι y)
      (Y.fromSpecResidueField y) (i ≫ f) :=
    (IsPullback.of_hasPullback (i ≫ f) (Y.fromSpecResidueField y)).flip
  rw [← f.fiberMap_fiberToSpecResidueField i y] at houter
  exact IsPullback.of_right houter (f.fiberMap_fiberι i y)
    ((IsPullback.of_hasPullback f (Y.fromSpecResidueField y)).flip)

/-- The comparison morphism of fibres induced by a preimmersion is a preimmersion. -/
public instance Scheme.Hom.isPreimmersion_fiberMap (f : X ⟶ Y) (i : Z ⟶ X) [IsPreimmersion i]
    (y : Y) : IsPreimmersion (f.fiberMap i y) :=
  MorphismProperty.of_isPullback (f.isPullback_fiberMap i y).flip inferInstance

/-- The comparison morphism of fibres induced by a closed immersion is a closed immersion. -/
public instance Scheme.Hom.isClosedImmersion_fiberMap (f : X ⟶ Y) (i : Z ⟶ X)
    [IsClosedImmersion i] (y : Y) : IsClosedImmersion (f.fiberMap i y) :=
  MorphismProperty.of_isPullback (f.isPullback_fiberMap i y).flip inferInstance

/-- The comparison morphism of fibres induced by an open immersion is an open immersion. -/
public instance Scheme.Hom.isOpenImmersion_fiberMap (f : X ⟶ Y) (i : Z ⟶ X) [IsOpenImmersion i]
    (y : Y) : IsOpenImmersion (f.fiberMap i y) :=
  MorphismProperty.of_isPullback (f.isPullback_fiberMap i y).flip inferInstance

/-- Pointwise form of `AlgebraicGeometry.Scheme.Hom.fiberMap_fiberι`. -/
@[simp]
public lemma Scheme.Hom.fiberι_fiberMap (f : X ⟶ Y) (i : Z ⟶ X) (y : Y)
    (z : (i ≫ f).fiber y) : f.fiberι y (f.fiberMap i y z) = i ((i ≫ f).fiberι y z) := by
  rw [← Scheme.Hom.comp_apply, f.fiberMap_fiberι i y, Scheme.Hom.comp_apply]

end AlgebraicGeometry

end
