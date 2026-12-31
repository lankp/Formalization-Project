/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/GorensteinMorphisms/Fibres.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import SchemeTheory.MoreOnMorphisms.Basic
public import SchemeTheory.MoreOnMorphisms.Duality.GorensteinMorphisms.Basic
public import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.Basic

/-!
# Gorenstein morphisms and their fibres

## Main results

* `AlgebraicGeometry.Scheme.Hom.isGorenstein_iff_flat_and_isGorenstein_fiber`: a morphism with
  locally Noetherian fibres is Gorenstein if and only if it is flat and its fibres are Gorenstein.

## References

* [Stacks Project, Tag 0C05](https://stacks.math.columbia.edu/tag/0C05)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The fibres of a Gorenstein morphism are Gorenstein schemes. -/
public theorem isGorenstein_fiber_of_isGorenstein
    (hf : ∀ y : Y, IsLocallyNoetherian (f.fiber y)) (h : IsGorenstein f hf) (y : Y) :
    AlgebraicGeometry.IsGorenstein (f.fiber y) where
  toIsLocallyNoetherian := hf y
  isGorensteinLocalRing z := by
    have := hf y
    have key : ∀ (x : X) (_ : f x = y), f.fiberι y z = x →
        Dualizing.IsGorensteinLocalRing ((f.fiber y).presheaf.stalk z) := by
      rintro x rfl hz
      obtain rfl : z = f.asFiber x :=
        (f.fiberι (f x)).isEmbedding.injective (hz.trans (f.fiberι_asFiber x).symm)
      exact (h x).2
    exact key _ (f.apply_fiberι y z) rfl

/-- A flat morphism with Gorenstein fibres is Gorenstein at every point of its source. -/
public theorem isGorensteinAt_of_flat_of_isGorenstein_fiber
    (hf : ∀ y : Y, IsLocallyNoetherian (f.fiber y)) [Flat f]
    (hG : ∀ y : Y, AlgebraicGeometry.IsGorenstein (f.fiber y)) (x : X) :
    IsGorensteinAt f hf x :=
  ⟨AlgebraicGeometry.Flat.stalkMap f x, (hG (f x)).isGorensteinLocalRing (f.asFiber x)⟩

/-- A morphism with locally Noetherian fibres is Gorenstein if and only if it is flat and its fibres
are Gorenstein schemes. -/
@[stacks 0C05,
  stacks 0C16 "(1) iff (2)"]
public theorem isGorenstein_iff_flat_and_isGorenstein_fiber
    (hf : ∀ y : Y, IsLocallyNoetherian (f.fiber y)) :
    IsGorenstein f hf ↔ Flat f ∧ ∀ y : Y, AlgebraicGeometry.IsGorenstein (f.fiber y) :=
  ⟨fun h ↦ ⟨AlgebraicGeometry.Flat.of_stalkMap f fun x ↦ (h x).1,
      isGorenstein_fiber_of_isGorenstein f hf h⟩,
    fun ⟨_, hG⟩ ↦ isGorensteinAt_of_flat_of_isGorenstein_fiber f hf hG⟩

end AlgebraicGeometry.Scheme.Hom
