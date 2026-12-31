/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/PseudoCoherentMorphism/SyntomicDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.SyntomicDescent
public import SchemeTheory.Descent.Morphisms.SyntomicScheme
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentMap.Quotient
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentMorphism.SyntomicLocalAtSource

/-!
# Pseudo-coherence is local on the source for the syntomic topology

## Main results

* `AlgebraicGeometry.PseudoCoherent.isLocalAtSource_syntomicPrecoverage`: pseudo-coherence of
  morphisms is local on the source for the syntomic topology.

## References

* [Stacks Project, Tag 0698](https://stacks.math.columbia.edu/tag/0698)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- Let `g : X' ⟶ X` be a surjective syntomic morphism of affine schemes, and `Y` affine.  If `g ≫ f
: X' ⟶ Y` is pseudo-coherent, so is `f`. -/
theorem pseudoCoherent_of_comp_surjective_syntomic_of_isAffine {X' X Y : Scheme.{u}}
    [IsAffine X'] [IsAffine X] [IsAffine Y] (g : X' ⟶ X) (f : X ⟶ Y)
    (hgsurj : Surjective g) (hg : Syntomic g) (hcomp : PseudoCoherent (g ≫ f)) :
    PseudoCoherent f := by
  rw [HasRingHomProperty.iff_of_isAffine (P := @PseudoCoherent)]
  algebraize [f.appTop.hom, g.appTop.hom, g.appTop.hom.comp f.appTop.hom]
  have : Module.FaithfullyFlat Γ(X, ⊤) Γ(X', ⊤) :=
    (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine g).mp ⟨flat hg, hgsurj⟩
  have : Algebra.Syntomic Γ(X, ⊤) Γ(X', ⊤) :=
    HasRingHomProperty.appTop (P := @Syntomic) g hg
  have hcomp' : RingHom.PseudoCoherent (g.appTop.hom.comp f.appTop.hom) := by
    simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp] using
      HasRingHomProperty.appTop (P := @PseudoCoherent) (g ≫ f) hcomp
  exact hcomp'.of_syntomic_faithfullyFlat

/-- Pseudo-coherence of morphisms of schemes is local on the source for the syntomic topology. -/
@[stacks 0698]
instance PseudoCoherent.isLocalAtSource_syntomicPrecoverage :
    MorphismProperty.IsLocalAtSource (@PseudoCoherent.{u} : MorphismProperty Scheme.{u})
      (Scheme.precoverage (@Syntomic.{u})) :=
  have := PseudoCoherent.respectsLeft_syntomic.{u}
  have : IsZariskiLocalAtSource (@PseudoCoherent.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.PseudoCoherent)
  isLocalAtSource_syntomic_of_affine_descent (@PseudoCoherent.{u}) fun g f hgsurj hg hcomp ↦
    pseudoCoherent_of_comp_surjective_syntomic_of_isAffine g f hgsurj hg hcomp

end AlgebraicGeometry
