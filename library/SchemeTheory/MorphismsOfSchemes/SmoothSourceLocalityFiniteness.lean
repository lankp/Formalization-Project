/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/SmoothSourceLocalityFiniteness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Syntomic.Comp
public import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import SchemeTheory.Descent.MorphismProperty.FaithfullyFlatRing
public import SchemeTheory.Descent.Morphisms.SmoothSourceLocality
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Finiteness conditions are smooth local on the source

## Main results

* `AlgebraicGeometry.LocallyOfFiniteType.isLocalAtSource_smoothPrecoverage`: being locally of finite
  type is local on the source for the smooth topology of schemes.
* `AlgebraicGeometry.LocallyOfFinitePresentation.isLocalAtSource_smoothPrecoverage`: so is being
  locally of finite presentation.

## References

* [Stacks Project, Tag 036N](https://stacks.math.columbia.edu/tag/036N)
* [Stacks Project, Tag 036O](https://stacks.math.columbia.edu/tag/036O)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- Being locally of finite type is local on the source for the smooth topology of schemes. -/
@[sga "3 V 9.1" "special case"]
instance LocallyOfFiniteType.isLocalAtSource_smoothPrecoverage :
    MorphismProperty.IsLocalAtSource
      (@LocallyOfFiniteType : MorphismProperty Scheme.{u})
      (Scheme.precoverage (@Smooth.{u})) :=
  letI : MorphismProperty.RespectsLeft
      (@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u})
      (@Smooth.{u} : MorphismProperty Scheme.{u}) :=
    { precomp := fun i hi f hf => by
        have : Smooth i := hi
        have : LocallyOfFiniteType f := hf
        exact inferInstance }
  letI : IsZariskiLocalAtSource (@LocallyOfFiniteType.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FiniteType)
  letI : IsZariskiLocalAtTarget (@LocallyOfFiniteType.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget
      (P := @LocallyOfFiniteType.{u}) (Q := RingHom.FiniteType)
  isLocalAtSource_smooth_of_affine_descent (@LocallyOfFiniteType.{u})
    fun {_X' _X _Y} _ _ _ g f hg hg' hcomp => by
      have : Surjective g := hg
      have : Smooth g := hg'
      have : LocallyOfFiniteType (g ≫ f) := hcomp
      rw [HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)]
      refine RingHom.finiteType_of_comp_of_faithfullyFlat_of_finitePresentation
        (f := f.appTop.hom) (g := g.appTop.hom) ?_ ?_
        (Scheme.Hom.finitePresentation_appTop g)
      · simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp] using
          HasRingHomProperty.appTop (@LocallyOfFiniteType.{u}) (g ≫ f) hcomp
      · exact (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine g).mp
          ⟨inferInstance, inferInstance⟩

/-- Being locally of finite presentation is local on the source for the smooth topology of schemes.
-/
@[sga "3 V 9.1" "special case", sga "3 VIB 10.8" "special case"]
instance LocallyOfFinitePresentation.isLocalAtSource_smoothPrecoverage :
    MorphismProperty.IsLocalAtSource
      (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u})
      (Scheme.precoverage (@Smooth.{u})) :=
  letI : MorphismProperty.RespectsLeft
      (@LocallyOfFinitePresentation.{u} : MorphismProperty Scheme.{u})
      (@Smooth.{u} : MorphismProperty Scheme.{u}) :=
    { precomp := fun i hi f hf => by
        have : Smooth i := hi
        have : LocallyOfFinitePresentation f := hf
        exact inferInstance }
  letI : IsZariskiLocalAtSource (@LocallyOfFinitePresentation.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FinitePresentation)
  letI : IsZariskiLocalAtTarget (@LocallyOfFinitePresentation.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget
      (P := @LocallyOfFinitePresentation.{u}) (Q := RingHom.FinitePresentation)
  isLocalAtSource_smooth_of_affine_descent (@LocallyOfFinitePresentation.{u})
    fun {_X' _X _Y} _ _ _ g f hg hg' hcomp => by
      have : Surjective g := hg
      have : Smooth g := hg'
      have : LocallyOfFinitePresentation (g ≫ f) := hcomp
      rw [HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFinitePresentation)]
      refine RingHom.finitePresentation_of_comp_of_faithfullyFlat
        f.appTop.hom g.appTop.hom ?_ ?_ (Scheme.Hom.finitePresentation_appTop g)
      · simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp] using
          Scheme.Hom.finitePresentation_appTop (g ≫ f)
      · exact (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine g).mp
          ⟨inferInstance, inferInstance⟩

end AlgebraicGeometry

end
