/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/SmoothSourceLocality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import SchemeTheory.Descent.LocalOnSourceTopologies.AffineCriteria
public import SchemeTheory.Descent.SmoothDescent

/-!
# Smoothness is smooth local on the source

## Main results

* `AlgebraicGeometry.Smooth.isLocalAtSource_smoothPrecoverage`: the statement in the title.

## References

* [Stacks Project, Tag 02KM](https://stacks.math.columbia.edu/tag/02KM)
* [Stacks Project, Tag 036U](https://stacks.math.columbia.edu/tag/036U)
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry

/-- A morphism of schemes is smooth if and only if its composites with the members of a smooth
covering of its source are smooth. See also [SGA, 4 IV 8.5.5]. -/
@[stacks 036U]
instance Smooth.isLocalAtSource_smoothPrecoverage :
    MorphismProperty.IsLocalAtSource (@Smooth : MorphismProperty Scheme.{u})
      (Scheme.precoverage (@Smooth : MorphismProperty Scheme.{u})) :=
  letI : MorphismProperty.RespectsLeft (@Smooth.{u}) (@Smooth.{u}) :=
    { precomp := fun i hi f hf ↦ by
        have : Smooth i := hi
        have : Smooth f := hf
        exact inferInstance }
  letI : IsZariskiLocalAtSource (@Smooth.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  letI : IsZariskiLocalAtTarget (@Smooth.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Smooth.{u}) (Q := RingHom.Smooth)
  isLocalAtSource_smooth_of_affine_descent (@Smooth.{u}) fun g f hg hg' hcomp ↦
    have : Surjective g := hg
    have : Smooth g := hg'
    have : Smooth (g ≫ f) := hcomp
    DCAG.Smooth.smooth_of_comp_surjective_smooth g f

end AlgebraicGeometry
