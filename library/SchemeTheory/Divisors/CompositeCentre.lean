/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/CompositeCentre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import SchemeTheory.Divisors.AdmissibleDominating
public import SchemeTheory.Divisors.CartierCentre
public import SchemeTheory.Divisors.DivisorSum.Basic
public import SchemeTheory.Divisors.Transform.FlatBaseChange
public import SchemeTheory.Divisors.Transform.Product
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic
import Preliminaries.Tags.StacksAttribute

/-!
# The center of a composite of two blowups

Let `X'` be the blowup of `X` in `I`, with exceptional divisor `E`, and `Z'` a center on `X'`. If
the inverse image of an ideal sheaf `J` on `X` is `E ^ d * Z'`, then the blowup of `X'` in `Z'` is
the blowup of `X` in `I * J`. The support of `I * J` is the union of the support of `I` and the
image of the support of `Z'`.

## Main results

* `AlgebraicGeometry.finitePresentation_mul_subschemeι`
* `AlgebraicGeometry.supportSet_mul_eq_union_image`
* `AlgebraicGeometry.nonempty_blowUpCompositionIso`

## References

* [Stacks Project, Tag 080A](https://stacks.math.columbia.edu/tag/080A)
* [Stacks Project, Tag 080B](https://stacks.math.columbia.edu/tag/080B)
* [Stacks Project, Tag 080I](https://stacks.math.columbia.edu/tag/080I)
* [Stacks Project, Tag 01TV](https://stacks.math.columbia.edu/tag/01TV)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- The product of a center of finite presentation and an ideal sheaf of finite type is of finite
presentation. -/
@[stacks 080B "the center is of finite presentation"]
theorem finitePresentation_mul_subschemeι (I J : X.IdealSheafData)
    (hI : FinitePresentation I.subschemeι) (hJ : ∀ U : X.affineOpens, (J.ideal U).FG) :
    FinitePresentation (I * J).subschemeι := by
  rw [finitePresentation_iff_fg_ker, Scheme.IdealSheafData.ker_subschemeι] at hI ⊢
  exact fun U ↦ (hI U).mul (hJ U)

/-- The support of a product of ideal sheaves is the union of their supports. -/
private theorem supportSet_mul_eq_union (I J : X.IdealSheafData) :
    (I * J).supportSet = I.supportSet ∪ J.supportSet :=
  rfl

/-- The support of the inverse image of an ideal sheaf is the inverse image of its support. -/
private theorem supportSet_comap_eq_preimage {Y : Scheme.{u}} (f : Y ⟶ X) (J : X.IdealSheafData) :
    (J.comap f).supportSet = f.base ⁻¹' J.supportSet :=
  congrArg (fun T : TopologicalSpace.Closeds Y ↦ (T : Set Y))
    (Scheme.IdealSheafData.support_comap J f)

/-- The support of `I * J` is the union of the support of `I` and the image of the support of the
inverse image of `J` on the blowup in `I`. -/
theorem supportSet_mul_eq_union_image_comap (I J : X.IdealSheafData) :
    (I * J).supportSet =
      I.supportSet ∪ (blowUpToBase I).base '' (J.comap (blowUpToBase I)).supportSet := by
  have : IsIso (blowUpToBase I ∣_
      (⟨I.supportᶜ, I.support.isClosed.isOpen_compl⟩ : X.Opens)) :=
    isIso_blowUp_restrict_compl_support I
  rw [supportSet_mul_eq_union, supportSet_comap_eq_preimage]
  refine Set.ext fun x ↦ ⟨?_, ?_⟩
  · rintro (hx | hx)
    · exact Or.inl hx
    · by_cases hi : x ∈ I.support
      · exact Or.inl hi
      · obtain ⟨y, hy⟩ := Surjective.surj
          (f := blowUpToBase I ∣_ (⟨I.supportᶜ, I.support.isClosed.isOpen_compl⟩ : X.Opens))
          ⟨x, hi⟩
        have hxy : blowUpToBase I y.val = x := by
          simpa only [morphismRestrict_base_coe] using congrArg Subtype.val hy
        exact Or.inr ⟨y.val, show blowUpToBase I y.val ∈ J.supportSet from hxy.symm ▸ hx, hxy⟩
  · rintro (hx | ⟨y, hy, rfl⟩)
    · exact Or.inl hx
    · exact Or.inr hy

/-- The support of a power of the exceptional ideal lies over the support of the center. -/
theorem supportSet_exceptionalIdeal_pow_subset (I : X.IdealSheafData) (d : ℕ) :
    (exceptionalIdeal I ^ d).supportSet ⊆ (blowUpToBase I).base ⁻¹' I.supportSet := by
  have hE : (exceptionalIdeal I).supportSet = (blowUpToBase I).base ⁻¹' I.supportSet :=
    supportSet_comap_eq_preimage (blowUpToBase I) I
  cases d with
  | zero =>
    rw [show (exceptionalIdeal I ^ 0).supportSet = (∅ : Set (blowUp I)) from rfl]
    exact Set.empty_subset _
  | succ n =>
    refine Eq.trans_le ?_ hE.le
    exact congrArg (fun T : TopologicalSpace.Closeds (blowUp I) ↦ (T : Set (blowUp I)))
      (Scheme.IdealSheafData.support_pow_succ (exceptionalIdeal I) n)

/-- If the inverse image of `J` is `E ^ d * Z'`, then the support of `I * J` is the union of the
support of `I` and the image of the support of `Z'`. -/
theorem supportSet_mul_eq_union_image (I : X.IdealSheafData)
    (Z' : (blowUp I).IdealSheafData) (d : ℕ) (J : X.IdealSheafData)
    (hcomap : J.comap (blowUpToBase I) = exceptionalIdeal I ^ d * Z') :
    (I * J).supportSet = I.supportSet ∪ (blowUpToBase I).base '' Z'.supportSet := by
  have himg : (blowUpToBase I).base '' (exceptionalIdeal I ^ d).supportSet ⊆ I.supportSet := by
    rintro x ⟨z, hz, rfl⟩
    exact supportSet_exceptionalIdeal_pow_subset I d hz
  rw [supportSet_mul_eq_union_image_comap I J, hcomap, supportSet_mul_eq_union, Set.image_union,
    ← Set.union_assoc, Set.union_eq_self_of_subset_right himg]

/-- If the inverse image of `J` is `E ^ d * Z'`, then the composite of the blowups in `Z'` and in
`I` is the blowup of `X` in `I * J`. -/
theorem nonempty_blowUpCompositionIso (I : X.IdealSheafData)
    (Z' : (blowUp I).IdealSheafData) (d : ℕ) (J : X.IdealSheafData)
    (hcomap : J.comap (blowUpToBase I) = exceptionalIdeal I ^ d * Z') :
    Nonempty (Over.mk (blowUpToBase Z' ≫ blowUpToBase I) ≅ Over.mk (blowUpToBase (I * J))) := by
  set K : (blowUp I).IdealSheafData := exceptionalIdeal I ^ d with hKdef
  have hK : DCAG.Divisors.IsEffectiveCartierDivisor K :=
    DCAG.Divisors.isEffectiveCartierDivisor_pow
      (DCAG.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I) d
  have hgiso : IsIso (blowUpToBase K) :=
    DCAG.Blowup.isIso_blowUpToBase_of_isEffectiveCartierDivisor K hK
  obtain ⟨h, hpb⟩ := AlgebraicGeometry.exists_isPullback_blowUpToBase_comap (blowUpToBase K) Z'
  have : IsIso h := hpb.isIso_snd_of_isIso
  -- Transport the center `Z'` across the isomorphism `Bl_K(X') ≅ X'`.
  have eTransport : Over.mk (blowUpToBase (Z'.comap (blowUpToBase K)) ≫ blowUpToBase K) ≅
      Over.mk (blowUpToBase Z') :=
    Over.isoMk (asIso h) hpb.w.symm
  -- Removing the power of the exceptional ideal from the second center.
  have eFactor : Over.mk (blowUpToBase (K * Z')) ≅ Over.mk (blowUpToBase Z') :=
    (blowUpMulIso K Z').symm ≪≫ eTransport
  have eProduct := blowUpMulIso I J
  rw [show J.comap (blowUpToBase I) = K * Z' from hcomap] at eProduct
  exact ⟨((Over.map (blowUpToBase I)).mapIso eFactor).symm ≪≫ eProduct⟩

end AlgebraicGeometry

end
