/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/FiniteSetInAffineOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.Ample.StructureSheaf
public import SchemeTheory.PropertiesOfSchemes.QuasiAffineNonvanishing.Basic

/-!
# Finite sets of points in an affine open

## Main results

* `AlgebraicGeometry.isAffineOpen_preimage_of_isImmersion`: preimages of affine opens under an
  immersion
* `AlgebraicGeometry.exists_isAffineOpen_of_isImmersion_of_isAffine`: a finite set of points of a
  scheme with an immersion into an affine scheme lies in an affine open.

## References

* [Stacks Project, Tag 01ZY](https://stacks.math.columbia.edu/tag/01ZY)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- Let `i : X ⟶ Y` be an immersion and `W` an affine open of `Y` in `i.coborderRange`, the largest
open in which the image of `X` is closed.  Then `i ⁻¹ᵁ W` is affine. -/
@[ega "II 1.2.2" "more general"]
theorem isAffineOpen_preimage_of_isImmersion {X Y : Scheme.{u}} (i : X ⟶ Y) [IsImmersion i]
    {W : Y.Opens} (hW : IsAffineOpen W) (hWle : W ≤ i.coborderRange) :
    IsAffineOpen (i ⁻¹ᵁ W) := by
  have hW' : IsAffineOpen (i.coborderRange.ι ⁻¹ᵁ W) := by
    rwa [← i.coborderRange.ι.isAffineOpen_iff_of_isOpenImmersion,
      Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr hWle]
  have h := IsAffineHom.isAffine_preimage (f := i.liftCoborder) _ hW'
  rwa [← Scheme.Hom.comp_preimage, i.liftCoborder_ι] at h

/-- If `X` has an immersion into an affine scheme, then every finite set of points of `X` lies in an
affine open. -/
@[stacks 01ZY "case (2)"]
theorem exists_isAffineOpen_of_isImmersion_of_isAffine {X Y : Scheme.{u}} [IsAffine Y]
    (i : X ⟶ Y) [IsImmersion i] {E : Set X} (hE : E.Finite) :
    ∃ U : X.Opens, IsAffineOpen U ∧ E ⊆ (U : Set X) := by
  obtain ⟨r, hr₁, hr₂⟩ := Y.exists_basicOpen_subset_of_finite_of_isQuasiAffine
    (hE.image i.base) i.coborderRange
    (fun _ ⟨e, _, he⟩ ↦ he ▸ subset_coborder (Set.mem_range_self e))
  exact ⟨i ⁻¹ᵁ Y.basicOpen r,
    isAffineOpen_preimage_of_isImmersion i ((isAffineOpen_top Y).basicOpen r) hr₂,
    fun e he ↦ hr₁ ⟨e, he, rfl⟩⟩

end AlgebraicGeometry
