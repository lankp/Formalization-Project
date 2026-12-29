/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Affine/Fiber.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.RingTheory.Localization.BaseChange
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The fibre of an affine morphism

For an affine morphism of schemes `f : X ⟶ Y` and a point `y : Y`, this file identifies the
scheme-theoretic fibre `f.fiber y` with the spectrum of `κ(y) ⊗_{𝒪_{Y,y}} (f_* 𝒪_X)_y`.

Mathlib has this description only for a morphism of the form `Spec S ⟶ Spec R`
(`AlgebraicGeometry.Spec.fiberToSpecResidueFieldIso`); for a general affine morphism it records
only that the fibre is affine.  The missing ingredient, supplied here, is the ring-level
description of the stalk of the pushforward: over an affine open `V ∋ y` with preimage
`f⁻¹V` (affine, because `f` is), the stalk `(f_* 𝒪_X)_y` is the localization of `Γ(X, f⁻¹V)`
at the image of the prime complement of `y`.  Everything else is formal: that localization
statement makes the square

```
  Γ(Y, V) ⟶ Γ(X, f⁻¹V)
     ↓            ↓
  𝒪_{Y,y} ⟶ (f_* 𝒪_X)_y
```

a pushout of commutative rings, hence its spectrum a pullback of schemes, which pastes against
the affine square `Spec Γ(X, f⁻¹V) ⟶ X` over `Spec Γ(Y, V) ⟶ Y` to give
`Spec ((f_* 𝒪_X)_y) ≅ X ×_Y Spec 𝒪_{Y,y}`; one further base change along
`Spec κ(y) ⟶ Spec 𝒪_{Y,y}` is the fibre.

## Implementation notes

The scheme universe `u` is the only universe here and it is forced: `Spec` and the tensor
product of `CommRingCat.{u}` objects both stay in `Type u`, and `Scheme.Hom.fiber` is a pullback
in `Scheme.{u}`.  Nothing is narrowed.

`pushforwardStalk` is a `def` and not an `abbrev` on purpose, so that the `𝒪_{Y,y}`-algebra
instance on it is found at one spelling only; the lemmas about `pushforwardGerm` are stated at
that pinned spelling for the same reason.

The `Algebra Γ(X, f⁻¹V) ((f_* 𝒪_X)_y)` structure used by
`isLocalization_pushforwardStalk` depends on the proof `y ∈ V`, so it cannot be a global
instance; it is supplied by a `letI` in the statement, exactly as Mathlib does for
`AlgebraicGeometry.IsAffineOpen.isLocalization_stalk'`.

The map `Spec ((f_* 𝒪_X)_y) ⟶ X` depends on a choice of affine open neighbourhood of `y`
(Mathlib's `AlgebraicGeometry.IsAffineOpen.fromSpecStalk_eq` is the corresponding independence
statement for the structure sheaf, which has no analogue here yet), so
`exists_isPullback_fiberTensor` produces it existentially.  The leg to `Spec κ(y)` is canonical,
which is what makes the fibre comparison itself independent of all choices.

This module carries no Stacks tag.  The statement it proves is used by the Stacks Project
inside the proof of Tag 0C3B and in the fibre description of a normalization, but it is not
itself the content of a numbered Stacks result, and no tag was invented for it.

## References

* [Stacks Project, Tag 01S8](https://stacks.math.columbia.edu/tag/01S8), affine morphisms.
* [Stacks Project, Tag 0C3B](https://stacks.math.columbia.edu/tag/0C3B), the stalk of the
  pushforward along a normalization, which is the intended consumer.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite TopCat
open scoped TensorProduct

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}}

namespace Scheme.Hom

/-! ### The stalk of the pushforward of the structure sheaf -/

/-- The residue field at `y` as an algebra over the local ring at `y`. -/
instance _root_.AlgebraicGeometry.Scheme.algebra_stalk_residueField (y : Y) :
    Algebra (Y.presheaf.stalk y) (Y.residueField y) :=
  (Y.residue y).hom.toAlgebra

end Scheme.Hom

end AlgebraicGeometry
