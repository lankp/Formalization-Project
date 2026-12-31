/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleDegreeCriterion/CurveAmple.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Varieties.AmpleDegreeCriterion.CurveSection
public import SchemeTheory.Varieties.SectionPowerCohomology.CurveVanishing

/-!
# Ampleness on a proper curve

An invertible module on a proper curve over a field is ample if and only if its degree is positive.
A module of positive degree has a tensor power with a section `s` whose nonvanishing open `X_s` is
nonempty and affine, and the existence of such a section implies that the module is ample.

## Main results

The elided prefix is `AlgebraicGeometry`.

* `isAmple_of_isAffineOpen_nonvanishingOpen_of_isCurve`: an invertible module with a section whose
  nonvanishing open is nonempty and affine is ample.
* `isAmple_of_exists_tensorPower_section_of_isCurve`: the same if a positive tensor power of the
  module has such a section.
* `isAmple_iff_invertibleCurveDegree_pos`: an invertible module is ample if and only if its degree
  is positive.

## References

* [Stacks Project, Tag 0B5X](https://stacks.math.columbia.edu/tag/0B5X)
* [Stacks Project, Tag 0B5P](https://stacks.math.columbia.edu/tag/0B5P)
* [Stacks Project, Tag 01PT](https://stacks.math.columbia.edu/tag/01PT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.SheafOfModules (nonvanishingOpen nonvanishingLocus)
open DCAG.SheafOfModules.TensorPower (tensorPower isInvertible_tensorPower)
open DCAG.Cohomology.TwistedGradedModule (twist)

universe u

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- Let `𝒫` be an invertible module on a proper curve over a field. If `𝒫` has a global section
whose nonvanishing open is nonempty and affine, then `𝒫` is ample. -/
theorem isAmple_of_isAffineOpen_nonvanishingOpen_of_isCurve [IsCurve k f] [IsProper f]
    (P : X.Modules)
    [hP : DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property P]
    (s : P.sections)
    (hne : ∃ x : X, x ∈ nonvanishingLocus (X := X.toRingedSpace) P s)
    (hU : IsAffineOpen (nonvanishingOpen (X := X.toRingedSpace) P s)) :
    Scheme.Modules.IsAmple X P := by
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have _ : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  have _ : DCAG.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property P := hP
  have hdim : topologicalKrullDim X ≤ 1 := le_of_eq (IsCurve.topologicalKrullDim_eq_one f)
  refine Scheme.Modules.isAmple_of_forall_isZero_h1_quasicoherentIdeal P
    fun J ι hmono hJ ↦ ?_
  have hJcoh : _root_.SheafOfModules.IsCoherent J :=
    @DCAG.AlgebraicGeometry.CoherentSubquotients.isCoherent_of_mono X _
      (SheafOfModules.unit (structureSheafRing X.toRingedSpace)) J
      (DCAG.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent X) hJ ι hmono
  obtain ⟨N, hN, hz⟩ :=
    exists_isZero_cohomologyOverField_one_twist k f P s hdim hU hne J hJcoh
  exact ⟨N, hN, ModuleCat.isZero_iff_subsingleton.mpr
    (@ModuleCat.subsingleton_of_isZero k _
      (cohomologyOverField k f (twist X P J (N : ℤ)) 1) hz)⟩

/-- Let `𝓛` be an invertible module on a proper curve over a field. If some tensor power `𝓛^{⊗ n}`
with `n ≥ 1` has a global section whose nonvanishing open is nonempty and affine, then `𝓛` is ample.
-/
theorem isAmple_of_exists_tensorPower_section_of_isCurve [IsCurve k f] [IsProper f]
    (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L]
    (h : ∃ n : ℕ, 1 ≤ n ∧ ∃ s : (tensorPower X.toRingedSpace.presheaf
        (structureSheafRing X.toRingedSpace).property L (n : ℤ)).sections,
      (∃ x : X, x ∈ nonvanishingLocus (X := X.toRingedSpace)
          (tensorPower X.toRingedSpace.presheaf
            (structureSheafRing X.toRingedSpace).property L (n : ℤ)) s) ∧
        IsAffineOpen (nonvanishingOpen (X := X.toRingedSpace)
          (tensorPower X.toRingedSpace.presheaf
            (structureSheafRing X.toRingedSpace).property L (n : ℤ)) s)) :
    Scheme.Modules.IsAmple X L := by
  obtain ⟨n, hn, s, hne, hU⟩ := h
  refine (isAmple_iff_tensorPower_isAmple X L n hn).mpr ?_
  exact @isAmple_of_isAffineOpen_nonvanishingOpen_of_isCurve k _ X f _ _ _
    (DCAG.SheafOfModules.TensorPower.isInvertible_tensorPower X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L (n : ℤ)) s hne hU

/-- **[Stacks, Tag 0B5X]** Let `X` be a proper curve over a field and let `𝓛` be an invertible
`𝒪_X`-module. Then `𝓛` is ample if and only if `deg(𝓛) > 0`. -/
@[stacks 0B5X "both directions, for a proper curve over a field"]
theorem isAmple_iff_invertibleCurveDegree_pos [IsCurve k f] [IsProper f]
    (hdim : topologicalKrullDim X ≤ 1) (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    Scheme.Modules.IsAmple X L ↔ 0 < invertibleCurveDegree k f hdim L :=
  ⟨invertibleCurveDegree_pos_of_isAmple_of_isCurve k f hdim L,
    fun hdeg ↦ isAmple_of_exists_tensorPower_section_of_isCurve k f L
      (hasAffinePowerOfDegreePos_of_isCurve k f hdim L hdeg)⟩

end AlgebraicGeometry
