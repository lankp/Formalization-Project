/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/GorensteinMorphisms/Syntomic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.MoreOnMorphisms.Defs
public import SchemeTheory.MoreOnMorphisms.Duality.GorensteinMorphisms.Fibres
public import SchemeTheory.MoreOnMorphisms.Duality.GorensteinSchemes.LocalCompleteIntersection
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.Regular

/-!
# Syntomic morphisms are Gorenstein

## Main results

* `AlgebraicGeometry.isGorenstein_fiber_of_syntomic`: the fibres of a syntomic morphism are
  Gorenstein.
* `AlgebraicGeometry.isGorenstein_of_syntomic`: a syntomic morphism is Gorenstein.

## References

* [Stacks Project, Tag 0C15](https://stacks.math.columbia.edu/tag/0C15)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The spectrum of a residue field of a scheme is a Gorenstein scheme. -/
public theorem isGorenstein_Spec_residueField (S : Scheme.{u}) (s : S) :
    IsGorenstein (Spec (S.residueField s)) := by
  refine isGorenstein_of_isRegular _ fun _ ↦ ⟨⟨⊤, isAffineOpen_top _⟩, trivial, ?_⟩
  exact IsRegularRing.of_ringEquiv
    (Scheme.ΓSpecIso (S.residueField s)).symm.commRingCatIsoToRingEquiv

/-- The fibres of a syntomic morphism are locally Noetherian. -/
public theorem isLocallyNoetherian_fiber_of_syntomic {X S : Scheme.{u}} {f : X ⟶ S}
    (hf : Syntomic f) (s : S) : IsLocallyNoetherian (f.fiber s) :=
  have : LocallyOfFinitePresentation f := locallyOfFinitePresentation hf
  isLocallyNoetherian_fiber_of_locallyOfFinitePresentation f s

/-- The fibres of a syntomic morphism are Gorenstein schemes. -/
public theorem isGorenstein_fiber_of_syntomic {X S : Scheme.{u}} {f : X ⟶ S} (hf : Syntomic f)
    (s : S) : IsGorenstein (f.fiber s) := by
  have hfs : Syntomic (f.fiberToSpecResidueField s) :=
    syntomic_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback f (S.fromSpecResidueField s)) hf
  exact isGorenstein_of_isLocalCompleteIntersectionMorphism (f.fiberToSpecResidueField s)
    ((syntomic_iff_flat_and_isLocalCompleteIntersectionMorphism _).mp hfs).2
    (isGorenstein_Spec_residueField S s)

/-- A syntomic morphism is Gorenstein. -/
@[stacks 0C15 "a syntomic morphism is Gorenstein"]
public theorem isGorenstein_of_syntomic {X S : Scheme.{u}} (f : X ⟶ S) (hf : Syntomic f) :
    f.IsGorenstein (isLocallyNoetherian_fiber_of_syntomic hf) := by
  have : Flat f := flat hf
  exact Scheme.Hom.isGorensteinAt_of_flat_of_isGorenstein_fiber f
    (isLocallyNoetherian_fiber_of_syntomic hf) (isGorenstein_fiber_of_syntomic hf)

end AlgebraicGeometry
