/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/EtaleLocal/FinitePresentationLocalAtSource.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.EtaleLocal.FromLocalAtSource
public import SchemeTheory.Descent.MorphismProperty.FaithfullyFlatRing
public import SchemeTheory.Descent.Morphisms.EtaleSourceLocality

/-!
# Local finite presentation is étale local on source and target

## Main results

* `AlgebraicGeometry.LocallyOfFinitePresentation.isLocalAtSource_etalePrecoverage`: it is étale
  local on the source.
* `AlgebraicGeometry.LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget`: it is étale local
  on source and target.

## References

* [Stacks Project, Tag 036H](https://stacks.math.columbia.edu/tag/036H)
* [Stacks Project, Tag 04R3](https://stacks.math.columbia.edu/tag/04R3)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- Being locally of finite presentation is étale local on the source. -/
instance LocallyOfFinitePresentation.isLocalAtSource_etalePrecoverage :
    MorphismProperty.IsLocalAtSource
      (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) Scheme.etalePrecoverage :=
  letI : MorphismProperty.RespectsLeft
      (@LocallyOfFinitePresentation.{u} : MorphismProperty Scheme.{u})
      (@Etale.{u} : MorphismProperty Scheme.{u}) :=
    { precomp := fun i hi f hf ↦ by
        have : Etale i := hi
        have : LocallyOfFinitePresentation f := hf
        exact inferInstance }
  letI : IsZariskiLocalAtSource (@LocallyOfFinitePresentation.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FinitePresentation)
  letI : IsZariskiLocalAtTarget (@LocallyOfFinitePresentation.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget
      (P := @LocallyOfFinitePresentation.{u}) (Q := RingHom.FinitePresentation)
  isLocalAtSource_etale_of_affine_descent (@LocallyOfFinitePresentation.{u})
    fun {_X' _X _Y} _ _ _ g f hg hg' hcomp ↦ by
      have : Surjective g := hg
      have : Etale g := hg'
      have : LocallyOfFinitePresentation (g ≫ f) := hcomp
      rw [HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFinitePresentation)]
      refine RingHom.finitePresentation_of_comp_of_faithfullyFlat
        f.appTop.hom g.appTop.hom ?_ ?_ (Scheme.Hom.finitePresentation_appTop g)
      · simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp] using
          Scheme.Hom.finitePresentation_appTop (g ≫ f)
      · exact (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine g).mp
          ⟨inferInstance, inferInstance⟩

/-- Being locally of finite presentation is preserved by postcomposition with étale morphisms. -/
@[ega "IV 1.4.3" "(ii)"]
theorem LocallyOfFinitePresentation.respectsRight_etale :
    MorphismProperty.RespectsRight
      (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u})
      (@Etale : MorphismProperty Scheme.{u}) where
  postcomp i hi f hf := by
    have : Etale i := hi
    have : LocallyOfFinitePresentation f := hf
    exact inferInstance

/-- Being locally of finite presentation is étale local on source and target. -/
@[stacks 04R3 "locally_finite_presentation"]
theorem LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget :
    IsEtaleLocalOnSourceAndTarget
      (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
  let := LocallyOfFinitePresentation.respectsRight_etale.{u}
  IsEtaleLocalOnSourceAndTarget.of_isLocalAtSource _

end AlgebraicGeometry
