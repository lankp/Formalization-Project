/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/StrictTransformIsoOverOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.Divisors.StrictTransformOffExceptional
public import SchemeTheory.MoreOnFlatness.Blowup.Separation

/-!
# The strict transform over an open that does not meet the center

Let `f : X ⟶ S` be a morphism of schemes, `I` an ideal sheaf on `S` and `U` an open of `S` that does
not meet the support of `I`. If `f` is an isomorphism over `U`, then the morphism from the strict
transform of `X` to the blowup of `S` is an isomorphism over the inverse image of `U`. It is
separated, of finite type, quasi-compact or quasi-separated if `f` is.

## Main results

* `AlgebraicGeometry.isIso_strictTransformToBlowUp_morphismRestrict`

## References

* [Stacks Project, Tag 080D](https://stacks.math.columbia.edu/tag/080D)
* [Stacks Project, Tag 081S](https://stacks.math.columbia.edu/tag/081S)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The base change of a morphism that is an isomorphism over `U` is an isomorphism over the inverse
image of `U`. -/
theorem isIso_pullbackSnd_morphismRestrict {X S T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S)
    (U : S.Opens) [IsIso (f ∣_ U)] : IsIso (pullback.snd f g ∣_ (g ⁻¹ᵁ U)) := by
  have : IsIso (pullback.snd f U.ι) := by
    rw [← pullbackRestrictIsoRestrict_hom_morphismRestrict f U]
    infer_instance
  have : IsIso (pullback.snd f ((g ⁻¹ᵁ U).ι ≫ g)) := by
    rw [← morphismRestrict_ι, ← isIso_comp_left_iff (pullbackLeftPullbackSndIso f U.ι (g ∣_ U)).hom,
      pullbackLeftPullbackSndIso_hom_snd]
    infer_instance
  rw [← isIso_comp_left_iff (pullbackRestrictIsoRestrict (pullback.snd f g) (g ⁻¹ᵁ U)).hom,
    pullbackRestrictIsoRestrict_hom_morphismRestrict,
    ← pullbackLeftPullbackSndIso_hom_snd f g (g ⁻¹ᵁ U).ι]
  infer_instance

/-- The inverse image in the blowup of an open that does not meet the center does not meet the
exceptional divisor. -/
theorem preimage_le_compl_support_exceptionalIdeal {S : Scheme.{u}} (I : S.IdealSheafData)
    {U : S.Opens} (h : Disjoint (U : Set S) (I.support : Set S)) :
    blowUpToBase I ⁻¹ᵁ U ≤ (exceptionalIdeal I).support.compl := by
  intro y hy hyI
  have h' : y ∈ ((I.comap (blowUpToBase I)).support : Set (blowUp I)) := hyI
  rw [Scheme.IdealSheafData.support_comap] at h'
  exact Set.disjoint_left.mp h hy h'

/-- The inverse image in `X ×_S S'` of an open that does not meet the center does not meet the
inverse image of the exceptional divisor. -/
theorem preimage_le_exceptionalComplement {X S : Scheme.{u}} (f : X ⟶ S)
    (I : S.IdealSheafData) {U : S.Opens}
    (h : Disjoint (U : Set S) (I.support : Set S)) :
    pullback.snd f (blowUpToBase I) ⁻¹ᵁ (blowUpToBase I ⁻¹ᵁ U) ≤
      DCAG.StrictTransform.exceptionalComplement f (blowUpToBase I) (exceptionalIdeal I) :=
  fun _ hx ↦ preimage_le_compl_support_exceptionalIdeal I h hx

/-- If `f` is an isomorphism over an open `U` that does not meet the center, then the morphism from
the strict transform to the blowup is an isomorphism over the inverse image of `U`. -/
theorem isIso_strictTransformToBlowUp_morphismRestrict {X S : Scheme.{u}} (f : X ⟶ S)
    (I : S.IdealSheafData) (U : S.Opens) [IsIso (f ∣_ U)]
    (h : Disjoint (U : Set S) (I.support : Set S)) :
    IsIso (strictTransformToBlowUp f I ∣_ (blowUpToBase I ⁻¹ᵁ U)) := by
  have h1 : IsIso ((DCAG.StrictTransform.ideal f (blowUpToBase I)
      (exceptionalIdeal I)).subschemeι ∣_
      (pullback.snd f (blowUpToBase I) ⁻¹ᵁ (blowUpToBase I ⁻¹ᵁ U))) :=
    DCAG.StrictTransform.isIso_subschemeι_restrict f (blowUpToBase I) (exceptionalIdeal I)
      (preimage_le_exceptionalComplement f I h)
  have h2 : IsIso (pullback.snd f (blowUpToBase I) ∣_ (blowUpToBase I ⁻¹ᵁ U)) :=
    isIso_pullbackSnd_morphismRestrict f (blowUpToBase I) U
  change IsIso (((DCAG.StrictTransform.ideal f (blowUpToBase I)
    (exceptionalIdeal I)).subschemeι ≫ pullback.snd f (blowUpToBase I)) ∣_
      (blowUpToBase I ⁻¹ᵁ U))
  rw [morphismRestrict_comp]
  exact IsIso.comp_isIso' h1 h2

/-- The strict transform of a separated morphism is separated. -/
theorem isSeparated_strictTransformToBlowUp {X S : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]
    (I : S.IdealSheafData) : IsSeparated (strictTransformToBlowUp f I) := by
  change IsSeparated ((DCAG.StrictTransform.ideal f (blowUpToBase I)
    (exceptionalIdeal I)).subschemeι ≫ pullback.snd f (blowUpToBase I))
  infer_instance

/-- The strict transform of a morphism locally of finite type is locally of finite type. -/
theorem locallyOfFiniteType_strictTransformToBlowUp {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (I : S.IdealSheafData) :
    LocallyOfFiniteType (strictTransformToBlowUp f I) := by
  change LocallyOfFiniteType ((DCAG.StrictTransform.ideal f (blowUpToBase I)
    (exceptionalIdeal I)).subschemeι ≫ pullback.snd f (blowUpToBase I))
  infer_instance

/-- The strict transform of a quasi-compact morphism is quasi-compact. -/
theorem quasiCompact_strictTransformToBlowUp {X S : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f]
    (I : S.IdealSheafData) : QuasiCompact (strictTransformToBlowUp f I) := by
  change QuasiCompact ((DCAG.StrictTransform.ideal f (blowUpToBase I)
    (exceptionalIdeal I)).subschemeι ≫ pullback.snd f (blowUpToBase I))
  infer_instance

/-- The strict transform of a quasi-separated morphism is quasi-separated. -/
theorem quasiSeparated_strictTransformToBlowUp {X S : Scheme.{u}} (f : X ⟶ S) [QuasiSeparated f]
    (I : S.IdealSheafData) : QuasiSeparated (strictTransformToBlowUp f I) := by
  change QuasiSeparated ((DCAG.StrictTransform.ideal f (blowUpToBase I)
    (exceptionalIdeal I)).subschemeι ≫ pullback.snd f (blowUpToBase I))
  infer_instance

end AlgebraicGeometry

end
