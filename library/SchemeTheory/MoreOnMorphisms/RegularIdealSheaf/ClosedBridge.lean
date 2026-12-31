/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/RegularIdealSheaf/ClosedBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.MoreMorphisms.RegularIdealSheaf.RegularToQuasiRegular
public import SchemeTheory.Divisors.RegularOpenIndependence
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.RingedSpaceComorphism
public import SchemeTheory.Divisors.AlgebraicGeometry.RegularImmersion.Basic
public import SchemeTheory.Divisors.OpenIndependence

/-!
# Quasi-regularity of a closed immersion

## Main results

* `DCAG.AlgebraicGeometry.isQuasiRegularImmersion_of_isQuasiRegularIdealSheaf`: a closed immersion
  whose defining ideal is a quasi-regular ideal sheaf is a quasi-regular immersion.

## References

* [Stacks Project, Lemma 31.21.7 (Tag 063G)](https://stacks.math.columbia.edu/tag/063G)
* [Stacks Project, Definition 31.22.1 (Tag 063J)](https://stacks.math.columbia.edu/tag/063J)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open DCAG.AlgebraicGeometry.RegularIdealSheaf

namespace DCAG.AlgebraicGeometry

universe u

/-- A closed immersion whose defining ideal is a quasi-regular ideal sheaf is a quasi-regular
immersion. -/
theorem isQuasiRegularImmersion_of_isQuasiRegularIdealSheaf {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i]
    (h : IsQuasiRegularIdealSheaf X.toRingedSpace (definingIdealOfHom i)) :
    IsQuasiRegularImmersion i := by
  rw [← i.liftCoborder_ι] at h
  have : IsClosedImmersion (i.liftCoborder ≫ i.coborderRange.ι) :=
    i.liftCoborder_ι.symm ▸ inferInstance
  refine (RegularIdealSheaf.isQuasiRegularIdealSheaf_iff_exists_affine_generators
    i.coborderRange.toScheme _).mpr fun x hx ↦ ?_
  rw [definingIdealQuotient_support_eq_range] at hx
  obtain ⟨z, rfl⟩ := hx
  have hz : i.coborderRange.ι (i.liftCoborder z) ∈
      idealQuotientSupport X.toRingedSpace
        (definingIdealOfHom (i.liftCoborder ≫ i.coborderRange.ι)) := by
    rw [definingIdealQuotient_support_eq_range]
    exact ⟨z, rfl⟩
  obtain ⟨U, hxU, r, s, hgen, hs⟩ :=
    (RegularIdealSheaf.isQuasiRegularIdealSheaf_iff_exists_affine_generators X _).mp h _ hz
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset
    (show i.liftCoborder z ∈ i.coborderRange.ι ⁻¹ᵁ U.1 from hxU)
  refine ⟨⟨V, hV⟩, hxV, r, fun k ↦ i.coborderRange.ι.appLE U.1 V hVU (s k), ?_, ?_⟩
  · have hg := RegularIdealSheaf.isGeneratedByOn_of_le _ _
      (isGeneratedByOn_restriction i.coborderRange.ι _ U.1 s hgen) V hVU
    rwa [definingIdealOfHom_comp_open] at hg
  · have hflat := Koszul.isQuasiRegular_map_of_flat
      (i.coborderRange.ι.appLE U.1 V hVU).hom
      (i.coborderRange.ι.flat_appLE U.2 hV hVU) hs
    simpa only [List.map_ofFn, Function.comp_def] using hflat

end DCAG.AlgebraicGeometry
