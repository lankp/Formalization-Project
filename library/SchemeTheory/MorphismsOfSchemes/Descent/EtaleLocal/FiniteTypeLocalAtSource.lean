/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/EtaleLocal/FiniteTypeLocalAtSource.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Comp
public import Preliminaries.CommutativeAlgebra.FinitePresentation.ColimitsII.QuasiFiniteFactorization
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.MorphismProperty.FaithfullyFlatRing
public import SchemeTheory.Descent.Morphisms.EtaleSourceLocality
public import SchemeTheory.Descent.EtaleLocal.FromLocalAtSource

/-!
# Local finite type is étale local

Being locally of finite type is local on the source for the étale topology, and étale local on the
source and target.

## Main results

* `AlgebraicGeometry.LocallyOfFiniteType.isLocalAtSource_etalePrecoverage`: locality on the source.
* `AlgebraicGeometry.LocallyOfFiniteType.respectsRight_etale`: postcomposition with an étale
  morphism preserves local finite type.
* `AlgebraicGeometry.LocallyOfFiniteType.isEtaleLocalOnSourceAndTarget`: locality on the source and
  target.

## References

* [Stacks Project, Tag 036O](https://stacks.math.columbia.edu/tag/036O)
* [Stacks Project, Tag 04QV](https://stacks.math.columbia.edu/tag/04QV)
* [Stacks Project, Tag 04R3](https://stacks.math.columbia.edu/tag/04R3)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

add_to_stacks 01T8 AlgebraicGeometry.locallyOfFiniteType_of_comp

/-- Being locally of finite type is local on the source for the étale topology. -/
instance LocallyOfFiniteType.isLocalAtSource_etalePrecoverage :
    MorphismProperty.IsLocalAtSource
      (@LocallyOfFiniteType : MorphismProperty Scheme.{u}) Scheme.etalePrecoverage :=
  letI : MorphismProperty.RespectsLeft
      (@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u})
      (@Etale.{u} : MorphismProperty Scheme.{u}) :=
    { precomp := fun i hi f hf => by
        have : Etale i := hi
        have : LocallyOfFiniteType f := hf
        exact inferInstance }
  letI : IsZariskiLocalAtSource (@LocallyOfFiniteType.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FiniteType)
  letI : IsZariskiLocalAtTarget (@LocallyOfFiniteType.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget
      (P := @LocallyOfFiniteType.{u}) (Q := RingHom.FiniteType)
  isLocalAtSource_etale_of_affine_descent (@LocallyOfFiniteType.{u})
    fun {_X' _X _Y} _ _ _ g f hg hg' hcomp => by
      have : Surjective g := hg
      have : Etale g := hg'
      have : LocallyOfFiniteType (g ≫ f) := hcomp
      rw [HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)]
      refine RingHom.finiteType_of_comp_of_faithfullyFlat_of_finitePresentation
        (f := f.appTop.hom) (g := g.appTop.hom) ?_ ?_
        (Scheme.Hom.finitePresentation_appTop g)
      · simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp] using
          HasRingHomProperty.appTop (@LocallyOfFiniteType.{u}) (g ≫ f) hcomp
      · exact (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine g).mp
          ⟨inferInstance, inferInstance⟩

/-- Postcomposition with an étale morphism preserves local finite type. -/
@[ega "IV 1.3.4" "(ii), special case"]
theorem LocallyOfFiniteType.respectsRight_etale :
    MorphismProperty.RespectsRight
      (@LocallyOfFiniteType : MorphismProperty Scheme.{u})
      (@Etale : MorphismProperty Scheme.{u}) where
  postcomp i hi f hf := by
    have : Etale i := hi
    have : LocallyOfFiniteType f := hf
    exact inferInstance

/-- **Stacks 04R3, local finite type.** Being locally of finite type is étale local on the source
and target. -/
@[stacks 04R3 "locally finite type"]
theorem LocallyOfFiniteType.isEtaleLocalOnSourceAndTarget :
    IsEtaleLocalOnSourceAndTarget
      (@LocallyOfFiniteType : MorphismProperty Scheme.{u}) :=
  let := LocallyOfFiniteType.respectsRight_etale.{u}
  IsEtaleLocalOnSourceAndTarget.of_isLocalAtSource _

end AlgebraicGeometry

end
