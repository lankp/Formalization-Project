/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ConormalComparison/Factorization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-!
# The largest open over which an immersion is closed

An immersion `i : Z ⟶ X` factors as a closed immersion into an open, the complement of the boundary
of its image. Every open through which `i` factors as a closed immersion is contained in this one.

## Main results

* `DCAG.Conormal.le_coborderRange_of_comp_eq`: such an open is contained in `i.coborderRange`.
* `DCAG.Conormal.comp_homOfLE_eq_liftCoborder`: the factorization through it gives `i.liftCoborder`.

## References

* [Stacks Project, Tag 01R2](https://stacks.math.columbia.edu/tag/01R2)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Conormal

/-- If the closure of `s` meets `u` only in `s`, then `u` is contained in the coborder of `s`. -/
theorem subset_coborder_of_closure_inter_subset {X : Type*} [TopologicalSpace X]
    {s u : Set X} (h : closure s ∩ u ⊆ s) : u ⊆ coborder s := by
  rw [coborder_eq_union_closure_compl]
  exact fun x hx ↦ (em (x ∈ closure s)).imp (fun hc ↦ h ⟨hc, hx⟩) id

/-- If an immersion `i : Z ⟶ X` factors through a closed immersion into an open `U`, then `U ≤
i.coborderRange`. -/
theorem le_coborderRange_of_comp_eq {Z X : Scheme.{u}} (i : Z ⟶ X) [IsImmersion i]
    (U : X.Opens) (i' : Z ⟶ U.toScheme) [IsClosedImmersion i'] (hfac : i' ≫ U.ι = i) :
    U ≤ i.coborderRange := by
  have hrange : Set.range i = U.ι.base '' Set.range i'.base := by
    rw [← hfac]; simp [Scheme.Hom.comp_base, Set.range_comp]
  refine subset_coborder_of_closure_inter_subset ?_
  rw [hrange]
  rintro x ⟨hxc, hxu⟩
  obtain ⟨a, rfl⟩ : x ∈ Set.range U.ι.base := by
    rwa [show Set.range U.ι.base = (U : Set X) from U.range_ι]
  have ha : a ∈ U.ι.base ⁻¹' closure (U.ι.base '' Set.range i'.base) := hxc
  rw [← U.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image,
    i'.isClosedEmbedding.isClosed_range.closure_eq] at ha
  exact ⟨a, ha, rfl⟩

/-- A closed immersion `Z ⟶ U` that factors `i`, followed by the inclusion of `U` in
`i.coborderRange`, is `i.liftCoborder`. -/
theorem comp_homOfLE_eq_liftCoborder {Z X : Scheme.{u}} (i : Z ⟶ X) [IsImmersion i]
    (U : X.Opens) (i' : Z ⟶ U.toScheme) [IsClosedImmersion i'] (hfac : i' ≫ U.ι = i) :
    i' ≫ X.homOfLE (le_coborderRange_of_comp_eq i U i' hfac) = i.liftCoborder :=
  (cancel_mono i.coborderRange.ι).mp <| by
    rw [Category.assoc, Scheme.homOfLE_ι, hfac, i.liftCoborder_ι]

end DCAG.Conormal
