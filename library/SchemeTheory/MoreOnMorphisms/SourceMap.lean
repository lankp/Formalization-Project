/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/SourceMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# The fibres of a composition

A morphism `i : Z ⟶ X` induces a morphism from the fibre of `i ≫ f` over `y` to the fibre of `f`.
It is the base change of `i`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.fiberMap`: the morphism `(i ≫ f).fiber y ⟶ f.fiber y`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isPullback_fiberMap`: it is the base change of `i` along the
  inclusion of the fibre of `f`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {X Y Z : Scheme.{u}}

/-- The morphism from the fibre of `i ≫ f` over `y` to the fibre of `f` over `y` induced by `i`. -/
public noncomputable def Scheme.Hom.fiberMap (f : X ⟶ Y) (i : Z ⟶ X) (y : Y) :
    (i ≫ f).fiber y ⟶ f.fiber y :=
  pullback.lift ((i ≫ f).fiberι y ≫ i) ((i ≫ f).fiberToSpecResidueField y)
    (by rw [Category.assoc]; exact (i ≫ f).fiber_fac y)

/-- The morphism `f.fiberMap i y` commutes with `i` and the inclusions of the fibres. -/
@[reassoc (attr := simp)]
public lemma Scheme.Hom.fiberMap_fiberι (f : X ⟶ Y) (i : Z ⟶ X) (y : Y) :
    f.fiberMap i y ≫ f.fiberι y = (i ≫ f).fiberι y ≫ i :=
  pullback.lift_fst _ _ _

/-- The morphism `f.fiberMap i y` is a morphism over the residue field of `y`. -/
@[reassoc (attr := simp)]
public lemma Scheme.Hom.fiberMap_fiberToSpecResidueField (f : X ⟶ Y) (i : Z ⟶ X) (y : Y) :
    f.fiberMap i y ≫ f.fiberToSpecResidueField y = (i ≫ f).fiberToSpecResidueField y :=
  pullback.lift_snd _ _ _

/-- The morphism `f.fiberMap i y` is the base change of `i` along the inclusion of the fibre of `f`.
-/
public theorem Scheme.Hom.isPullback_fiberMap (f : X ⟶ Y) (i : Z ⟶ X) (y : Y) :
    IsPullback (f.fiberMap i y) ((i ≫ f).fiberι y) (f.fiberι y) i := by
  have houter : IsPullback ((i ≫ f).fiberToSpecResidueField y) ((i ≫ f).fiberι y)
      (Y.fromSpecResidueField y) (i ≫ f) :=
    (IsPullback.of_hasPullback (i ≫ f) (Y.fromSpecResidueField y)).flip
  rw [← f.fiberMap_fiberToSpecResidueField i y] at houter
  exact IsPullback.of_right houter (f.fiberMap_fiberι i y)
    ((IsPullback.of_hasPullback f (Y.fromSpecResidueField y)).flip)

/-- If `i` is a preimmersion, then so is `f.fiberMap i y`. -/
public instance Scheme.Hom.isPreimmersion_fiberMap (f : X ⟶ Y) (i : Z ⟶ X) [IsPreimmersion i]
    (y : Y) : IsPreimmersion (f.fiberMap i y) :=
  MorphismProperty.of_isPullback (f.isPullback_fiberMap i y).flip inferInstance

/-- If `i` is a closed immersion, then so is `f.fiberMap i y`. -/
public instance Scheme.Hom.isClosedImmersion_fiberMap (f : X ⟶ Y) (i : Z ⟶ X)
    [IsClosedImmersion i] (y : Y) : IsClosedImmersion (f.fiberMap i y) :=
  MorphismProperty.of_isPullback (f.isPullback_fiberMap i y).flip inferInstance

/-- If `i` is an open immersion, then so is `f.fiberMap i y`. -/
public instance Scheme.Hom.isOpenImmersion_fiberMap (f : X ⟶ Y) (i : Z ⟶ X) [IsOpenImmersion i]
    (y : Y) : IsOpenImmersion (f.fiberMap i y) :=
  MorphismProperty.of_isPullback (f.isPullback_fiberMap i y).flip inferInstance

/-- The morphism `f.fiberMap i y` commutes with `i` and the inclusions of the fibres, on points. -/
@[simp]
public lemma Scheme.Hom.fiberι_fiberMap (f : X ⟶ Y) (i : Z ⟶ X) (y : Y)
    (z : (i ≫ f).fiber y) : f.fiberι y (f.fiberMap i y z) = i ((i ≫ f).fiberι y z) := by
  rw [← Scheme.Hom.comp_apply, f.fiberMap_fiberι i y, Scheme.Hom.comp_apply]

end AlgebraicGeometry
