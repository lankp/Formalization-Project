/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/FiniteSetInBasicOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.QuasiAffineNonvanishing.Basic

/-!
# Finite sets in basic opens

## Main results

* `AlgebraicGeometry.IsAffineOpen.exists_basicOpen_subset_of_finite`: a finite set of points of an
  affine open `U` that is contained in an open `V` is contained in a basic open of `U` contained in
  `V`.

## References

* [Stacks Project, Tag 00DS](https://stacks.math.columbia.edu/tag/00DS)
* [Stacks Project, Tag 01P6](https://stacks.math.columbia.edu/tag/01P6)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A finite set of points of an affine open `U` that is contained in an open `V` is contained in
the basic open, contained in `V`, of a section over `U`. -/
theorem IsAffineOpen.exists_basicOpen_subset_of_finite {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) {E : Set X} (hE : E.Finite) (hEU : E ⊆ (U : Set X))
    (V : X.Opens) (hEV : E ⊆ (V : Set X)) :
    ∃ r : Γ(X, U), E ⊆ (X.basicOpen r : Set X) ∧ X.basicOpen r ≤ V := by
  have : IsAffine U.toScheme := hU
  have hE' : (Subtype.val ⁻¹' E : Set U).Finite := hE.preimage Subtype.val_injective.injOn
  obtain ⟨g, hg1, hg2⟩ := U.toScheme.exists_basicOpen_subset_of_finite_of_isQuasiAffine
    hE' (U.ι ⁻¹ᵁ V) (fun x hx ↦ hEV hx)
  have hb : U.ι ''ᵁ U.toScheme.basicOpen g = X.basicOpen (U.topIso.hom g) := by
    rw [← Scheme.Opens.ι_image_basicOpen_topIso_inv (U := U), ← CommRingCat.comp_apply,
      Iso.hom_inv_id, CommRingCat.id_apply]
  refine ⟨U.topIso.hom g, fun e he ↦ ?_, ?_⟩
  · rw [← hb]
    exact ⟨⟨e, hEU he⟩, hg1 he, rfl⟩
  · rw [← hb]
    rintro _ ⟨y, hy, rfl⟩
    exact hg2 hy

end AlgebraicGeometry
