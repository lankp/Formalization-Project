/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/SmoothSourceLocality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.LocalOnSourceTopologies.AffineCriteria
public import SchemeTheory.Descent.Morphisms.SyntomicScheme
public import SchemeTheory.Descent.SmoothDescent

/-!
# Smoothness is local on the source for the smooth topology

Smoothness of morphisms of schemes is local on the source for the smooth precoverage
(**Stacks 036U**): a morphism is smooth exactly when its composites with the members of a smooth
covering of its source are smooth.

## Main results

* `AlgebraicGeometry.Smooth.isLocalAtSource_smoothPrecoverage`: **Stacks 036U**.

## References

* [Stacks Project, Tag 02KM](https://stacks.math.columbia.edu/tag/02KM)
* [Stacks Project, Tag 036U](https://stacks.math.columbia.edu/tag/036U)
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry

/-- **Stacks 036U.** Smoothness of morphisms of schemes is local on the source for the smooth
topology: a morphism is smooth exactly when its composites with the members of a smooth covering
of its source are smooth.

The affine descent hypothesis of the smooth case of Stacks 036H is the smooth case of
Stacks 02KM, which holds without any affineness assumption. -/
@[stacks 036U, sga "4 IV 8.5.5" "special case"]
instance Smooth.isLocalAtSource_smoothPrecoverage :
    MorphismProperty.IsLocalAtSource (@Smooth : MorphismProperty Scheme.{u})
      (Scheme.precoverage (@Smooth : MorphismProperty Scheme.{u})) :=
  letI : MorphismProperty.RespectsLeft (@Smooth.{u}) (@Smooth.{u}) :=
    { precomp := fun i hi f hf => by
        have : Smooth i := hi
        have : Smooth f := hf
        exact inferInstance }
  letI : IsZariskiLocalAtSource (@Smooth.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  letI : IsZariskiLocalAtTarget (@Smooth.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Smooth.{u}) (Q := RingHom.Smooth)
  isLocalAtSource_smooth_of_affine_descent (@Smooth.{u}) fun g f hg hg' hcomp =>
    have : Surjective g := hg
    have : Smooth g := hg'
    have : Smooth (g ≫ f) := hcomp
    DCAG.Smooth.smooth_of_comp_surjective_smooth g f

end AlgebraicGeometry

end
