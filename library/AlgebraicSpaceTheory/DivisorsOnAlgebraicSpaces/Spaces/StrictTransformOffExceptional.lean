/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/StrictTransformOffExceptional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupIsomorphismOffCentre
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformIsBlowup
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Thickening

/-!
# The strict transform outside the exceptional divisor

Let `E` be an effective Cartier divisor on `A'`.  The strict transform of `X` contains the part of
`X ×_A A'` over the complement of `E`.

## Main results

* `AlgebraicGeometry.Space.range_le_strictTransformSubfunctor_of_points_notMem`: a morphism to
  `X ×_A A'` whose image does not meet the points over `E` factors through the strict transform.
* `AlgebraicGeometry.Space.preimage_openComplement_le_strictTransformSubfunctor`: the part over the
  complement of `E` lies in the strict transform.

## References

* [Stacks Project, Tag 0862](https://stacks.math.columbia.edu/tag/0862)
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {A X A' : AlgebraicSpaces B S hS} (f : X ⟶ A) (b : A' ⟶ A)
  (E : ClosedSubspaces B S hS A'.1)

/-- Let `E` be an effective Cartier divisor on `A'`.  Then a morphism to `X ×_A A'` whose image does
not meet the points over `E` factors through the strict transform of `X`. -/
theorem range_le_strictTransformSubfunctor_of_points_notMem
    (hE : IsEffectiveCartierDivisor B S hS A' E) {Y : AlgebraicSpaces B S hS}
    (g : Y ⟶ strictTransformPullback B S hS f b)
    (hg : Set.range (pointsMap B S hS Y.1 g.hom) ⊆
      (exceptionalPreimageSet B S hS f b E.1)ᶜ) :
    Subfunctor.range g.hom ≤ strictTransformSubfunctor B S hS f b E.1 := by
  obtain ⟨l, rfl⟩ := exists_comp_eq_strictTransformSpaceι_of_hasNoSectionsSupportedIn B S hS f b
    E hE g fun W s hs ↦ eq_zero_of_supportOfSection_eq_empty
      (F := moduleAddSheaf B S hS Y.1 Y.2 (SheafOfModules.unit (structureRingSheaf B S hS Y))) W s
      (Set.eq_empty_iff_forall_notMem.2 fun y hy ↦ hg ⟨_, rfl⟩ (hs hy))
  exact (Subfunctor.range_comp_le l.hom _).trans (Subfunctor.range_ι _).le

/-- The points of the part of `X ×_A A'` over the complement of `E` are those not over `E`. -/
theorem subspacePointSet_preimage_openComplement :
    subspacePointSet B S hS (strictTransformPullback B S hS f b).1
        ((openComplementOfClosedSubspace B S hS A' E).1.preimage
          (strictTransformPullbackToBlowUp B S hS f b).hom) =
      (exceptionalPreimageSet B S hS f b E.1)ᶜ := by
  rw [exceptionalPreimageSet_eq_preimage, ← Set.preimage_compl]
  exact (range_pointsMap_preimage_ι B S hS _ _).trans
    (congrArg _ (subspacePointSet_openComplement B S hS A' E))

/-- Let `E` be an effective Cartier divisor on `A'`.  Then the strict transform of `X` contains the
part of `X ×_A A'` over the complement of `E`. -/
theorem preimage_openComplement_le_strictTransformSubfunctor
    (hE : IsEffectiveCartierDivisor B S hS A' E) :
    (openComplementOfClosedSubspace B S hS A' E).1.preimage
        (strictTransformPullbackToBlowUp B S hS f b).hom ≤
      strictTransformSubfunctor B S hS f b E.1 := by
  have hopen := isOpenSubspace_preimage B S hS (strictTransformPullbackToBlowUp B S hS f b).hom _
    A'.2 (strictTransformPullback B S hS f b).2 (openComplementOfClosedSubspace B S hS A' E).2
  refine (Subfunctor.range_ι _).ge.trans (range_le_strictTransformSubfunctor_of_points_notMem
    B S hS f b E hE (Y := ⟨_, hopen.1⟩) (ObjectProperty.homMk (Subfunctor.ι _)) ?_)
  exact (subspacePointSet_preimage_openComplement B S hS f b E).le

end AlgebraicGeometry.Space

end
