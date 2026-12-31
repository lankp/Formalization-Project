/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/EtaleLocal/UnramifiedLocalAtSource.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Mathlib.Topology.Sheaves.Abelian
public import SchemeTheory.Descent.EtaleLocal.FromLocalAtSource
public import SchemeTheory.Descent.MorphismProperty.FaithfullyFlatRing
public import SchemeTheory.Descent.Morphisms.EtaleSourceLocality
public import SchemeTheory.MorphismsOfSchemes.Differentials.EtaleDescent
public import SchemeTheory.MorphismsOfSchemes.Limits.DescendingMorphisms.EtaleUnramified
public import SchemeTheory.MorphismsOfSchemes.Unramified.Differentials

/-!
# Unramifiedness is étale local on source and target

## Main results

* `AlgebraicGeometry.Unramified.isLocalAtSource_etalePrecoverage`: unramifiedness is étale local on
  the source.
* `AlgebraicGeometry.Unramified.isEtaleLocalOnSourceAndTarget`: it is étale local on source and
  target.

## References

* [Stacks Project, Tag 02G5](https://stacks.math.columbia.edu/tag/02G5)
* [Stacks Project, Tag 036H](https://stacks.math.columbia.edu/tag/036H)
* [Stacks Project, Tag 04R3](https://stacks.math.columbia.edu/tag/04R3)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- Let `g` be a surjective étale morphism of affine schemes and `Y` affine. If `g ≫ f : X' ⟶ Y` is
unramified, then so is `f`. -/
theorem unramified_of_comp_surjective_etale_of_isAffine {X' X Y : Scheme.{u}}
    [IsAffine X'] [IsAffine X] [IsAffine Y] (g : X' ⟶ X) (f : X ⟶ Y)
    (hg : Surjective g) (hg' : Etale g) (hcomp : Unramified (g ≫ f)) : Unramified f := by
  have : Surjective g := hg
  have : Etale g := hg'
  obtain ⟨hcompFT, hcompΩ⟩ :=
    (unramified_iff_locallyOfFiniteType_and_isZero_relativeDifferentials (g ≫ f)).mp hcomp
  refine (unramified_iff_locallyOfFiniteType_and_isZero_relativeDifferentials f).mpr ⟨?_, ?_⟩
  · rw [HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)]
    refine RingHom.finiteType_of_comp_of_faithfullyFlat_of_finitePresentation
      (f := f.appTop.hom) (g := g.appTop.hom) ?_ ?_
      (Scheme.Hom.finitePresentation_appTop g)
    · simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp] using
        HasRingHomProperty.appTop (@LocallyOfFiniteType.{u}) (g ≫ f) hcompFT
    · exact (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine g).mp
        ⟨inferInstance, inferInstance⟩
  · exact isZero_relativeDifferentials_of_surjective_etale f g hcompΩ

/-- Unramifiedness is étale local on the source. -/
@[stacks 03YV "unramified"]
instance Unramified.isLocalAtSource_etalePrecoverage :
    MorphismProperty.IsLocalAtSource (@Unramified : MorphismProperty Scheme.{u})
      Scheme.etalePrecoverage :=
  letI : MorphismProperty.RespectsLeft (@Unramified.{u} : MorphismProperty Scheme.{u})
      (@Etale.{u} : MorphismProperty Scheme.{u}) :=
    { precomp := fun i hi f hf ↦
        have : Etale i := hi
        MorphismProperty.IsStableUnderComposition.comp_mem i f (unramified_of_etale i) hf }
  letI : IsZariskiLocalAtSource (@Unramified.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
      (Q := fun {_R _S : Type u} [CommRing _R] [CommRing _S] (φ : _R →+* _S) ↦
        φ.FormallyUnramified ∧ φ.FiniteType)
  letI : IsZariskiLocalAtTarget (@Unramified.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Unramified.{u})
      (Q := fun {_R _S : Type u} [CommRing _R] [CommRing _S] (φ : _R →+* _S) ↦
        φ.FormallyUnramified ∧ φ.FiniteType)
  isLocalAtSource_etale_of_affine_descent (@Unramified.{u})
    fun {_X' _X _Y} _ _ _ g f hg hg' hcomp ↦
      unramified_of_comp_surjective_etale_of_isAffine g f hg hg' hcomp

/-- Unramifiedness is preserved by postcomposition with étale morphisms. -/
theorem Unramified.respectsRight_etale :
    MorphismProperty.RespectsRight (@Unramified : MorphismProperty Scheme.{u})
      (@Etale : MorphismProperty Scheme.{u}) where
  postcomp i hi f hf :=
    have : Etale i := hi
    MorphismProperty.IsStableUnderComposition.comp_mem f i hf (unramified_of_etale i)

/-- Unramifiedness is étale local on source and target. -/
@[stacks 04R3 "unramified"]
theorem Unramified.isEtaleLocalOnSourceAndTarget :
    IsEtaleLocalOnSourceAndTarget (@Unramified : MorphismProperty Scheme.{u}) :=
  let := Unramified.respectsRight_etale.{u}
  IsEtaleLocalOnSourceAndTarget.of_isLocalAtSource _

end AlgebraicGeometry
