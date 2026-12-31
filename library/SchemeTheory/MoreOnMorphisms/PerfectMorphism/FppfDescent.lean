/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/PerfectMorphism/FppfDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Comp
public import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion
public import SchemeTheory.Descent.LocalOnSourceTopologies.AffineCriteria
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.Composition
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentMorphism.FppfDescent
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings

/-!
# Perfectness is local on the source for the fppf topology

## Main results

* `RingHom.Perfect.of_comp_of_faithfullyFlat`: a pseudo-coherent ring map is perfect if its
  composition with a faithfully flat ring map is.
* `AlgebraicGeometry.Perfect.respectsLeft_flat_inf_locallyOfFinitePresentation`: precomposition with
  a flat morphism locally of finite presentation preserves perfectness.
* `AlgebraicGeometry.perfect_of_comp_surjective_flat_of_isAffine`: for affine schemes, `f` is
  perfect if `g ≫ f` is, where `g` is surjective, flat and locally of finite presentation.
* `AlgebraicGeometry.Perfect.isLocalAtSource_fppfPrecoverage`, and the same for the syntomic and the
  étale topology

## References

* [Stacks Project, Lemma 37.61.14 (Tag 069D)](https://stacks.math.columbia.edu/tag/069D)
* [Stacks Project, Lemma 35.26.4 (Tag 036H)](https://stacks.math.columbia.edu/tag/036H)
* [Stacks Project, Lemma 37.60.13 (Tag 0699)](https://stacks.math.columbia.edu/tag/0699)
* [Stacks Project, Lemma 37.61.5 (Tag 068A)](https://stacks.math.columbia.edu/tag/068A)
* [Stacks Project, Lemma 37.61.4 (Tag 0689)](https://stacks.math.columbia.edu/tag/0689)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- Let `f : R →+* A` and `g : A →+* B` be ring maps with `g` faithfully flat. If `f` is
pseudo-coherent and the composite `g.comp f` is perfect, then `f` is perfect. -/
theorem _root_.RingHom.Perfect.of_comp_of_faithfullyFlat {R A B : Type u} [CommRing R]
    [CommRing A] [CommRing B] (f : R →+* A) (g : A →+* B) (hg : g.FaithfullyFlat)
    (hf : f.PseudoCoherent) (h : (g.comp f).Perfect) : f.Perfect := by
  rw [RingHom.perfect_iff_pseudoCoherent_and_hasFiniteTorDimension] at h ⊢
  exact ⟨hf, finiteTorDimensionRingHom_of_faithfullyFlat f g hg h.2⟩

/-- Precomposition with a flat morphism locally of finite presentation preserves perfectness of
morphisms of schemes. -/
theorem Perfect.respectsLeft_flat_inf_locallyOfFinitePresentation :
    MorphismProperty.RespectsLeft (@Perfect.{u} : MorphismProperty Scheme.{u})
      (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) where
  precomp i hi f hf := by
    have : Flat i := hi.1
    have : LocallyOfFinitePresentation i := hi.2
    have : Perfect f := hf
    infer_instance

/-- If `g : X' ⟶ X` is a surjective flat morphism locally of finite presentation of affine schemes
and `g ≫ f : X' ⟶ Y` is perfect, then `f : X ⟶ Y` is perfect. -/
@[ega "IV 17.7.5" "special case"]
theorem perfect_of_comp_surjective_flat_of_isAffine {X' X Y : Scheme.{u}}
    [IsAffine X'] [IsAffine X] [IsAffine Y] (g : X' ⟶ X) (f : X ⟶ Y)
    (hgsurj : Surjective g) (hgflat : Flat g) (hglfp : LocallyOfFinitePresentation g)
    (hcomp : Perfect (g ≫ f)) : Perfect f := by
  have hpc : PseudoCoherent f := by
    have : Surjective g := hgsurj
    have : Flat g := hgflat
    have : LocallyOfFinitePresentation g := hglfp
    refine MorphismProperty.IsLocalAtSource.of_forall_comp (P := @PseudoCoherent.{u})
      g.singleton_mem_fppfPrecoverage ?_
    rintro U h ⟨⟩
    have : Perfect (g ≫ f) := hcomp
    exact inferInstance
  have hff : (g.appTop).hom.FaithfullyFlat :=
    (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine g).mp ⟨hgflat, hgsurj⟩
  have hcomp' : (g.appTop.hom.comp f.appTop.hom).Perfect := by
    simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp] using
      HasRingHomProperty.appTop (P := @Perfect) (g ≫ f) hcomp
  rw [HasRingHomProperty.iff_of_isAffine (P := @Perfect) (Q := @RingHom.Perfect)]
  exact .of_comp_of_faithfullyFlat _ _ hff (HasRingHomProperty.appTop (P := @PseudoCoherent) f hpc)
    hcomp'

/-- Perfectness of morphisms of schemes is local on the source for the fppf topology: a morphism is
perfect exactly when its composites with the members of an fppf covering of its source are. -/
@[stacks 069D]
instance Perfect.isLocalAtSource_fppfPrecoverage :
    MorphismProperty.IsLocalAtSource (@Perfect.{u} : MorphismProperty Scheme.{u})
      Scheme.fppfPrecoverage :=
  let := Perfect.respectsLeft_flat_inf_locallyOfFinitePresentation.{u}
  isLocalAtSource_fppf_of_affine_descent (@Perfect.{u}) perfect_of_comp_surjective_flat_of_isAffine

/-- Perfectness of morphisms of schemes is local on the source for the syntomic topology. -/
instance Perfect.isLocalAtSource_syntomicPrecoverage :
    MorphismProperty.IsLocalAtSource (@Perfect.{u} : MorphismProperty Scheme.{u})
      (Scheme.precoverage (@Syntomic.{u})) :=
  .of_le (L := Scheme.fppfPrecoverage) <| Scheme.precoverage_mono fun _ _ _ hf ↦
    ⟨flat hf, locallyOfFinitePresentation hf⟩

/-- Perfectness of morphisms of schemes is local on the source for the étale topology. -/
instance Perfect.isLocalAtSource_etalePrecoverage :
    MorphismProperty.IsLocalAtSource (@Perfect.{u} : MorphismProperty Scheme.{u})
      Scheme.etalePrecoverage :=
  .of_le Scheme.etalePrecoverage_le_fppfPrecoverage

end AlgebraicGeometry
