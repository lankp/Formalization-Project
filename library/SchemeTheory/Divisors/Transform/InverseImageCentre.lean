/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/Transform/InverseImageCentre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.SheavesOfModules.ClosedImmersion.DerivedPushforwardComparison
public import Preliminaries.SheavesOfModules.ClosedPushforward.Basic
import Preliminaries.Tags.EgaSgaAttribute
import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.ClassifyingMorphism
public import SchemeTheory.Divisors.Transform.AffinePushforward
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.DenseOpen

/-!
# Strict transforms and the blowup in the inverse image of the center

Let `S'` be the blowup of `S` in a quasi-coherent ideal `ℐ` and `f : X ⟶ S` a morphism. The strict
transform of `X` in `X ×_S S'` is canonically the blowup `X'` of `X` in the inverse image of `ℐ`.
The strict transform of a sheaf of `𝒪_X`-modules is the direct image, along the closed immersion `X'
⟶ X ×_S S'`, of its strict transform relative to `X'`.

## Main definitions

* `AlgebraicGeometry.strictTransformBlowUpIso`: the isomorphism over `X` of the strict transform of
  `X` with the blowup of `X` in the inverse image of `ℐ`.
* `AlgebraicGeometry.strictTransformBlowUpι`: the closed immersion `X' ⟶ X ×_S S'`, with `X'`
  written as `X ×_X X'`.
* `AlgebraicGeometry.strictTransformSheafBlowUpIso`: the isomorphism of the strict transform of a
  sheaf with the direct image of its strict transform relative to `X'`.

## Main results

* `AlgebraicGeometry.isEffectiveCartierDivisor_comap_imageι_comp`: an effective Cartier divisor that
  an affine morphism avoids pulls back to one on its scheme-theoretic image.
* `AlgebraicGeometry.isCartierOver_strictTransform`: `ℐ` becomes an effective Cartier divisor on the
  strict transform of `X`.
* `AlgebraicGeometry.exists_strictTransformSheafBlowUpIso`: the isomorphism of sheaves is compatible
  with the quotient maps from the pullback.

## References

* [Stacks Project, Tag 080E](https://stacks.math.columbia.edu/tag/080E)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry

/-- Let `K` be an ideal on the scheme-theoretic image of an affine morphism `j` whose inverse image
under `j` is the unit ideal. A generator of `K` on the trace of an affine open is a nonzerodivisor.
-/
private theorem isRegular_of_ideal_eq_span {Z T : Scheme.{u}} (j : Z ⟶ T) [IsAffineHom j]
    (K : j.image.IdealSheafData) (hK : K.comap j.toImage = ⊤) {V : T.Opens} (hV : IsAffineOpen V)
    (a : Γ(j.image, j.imageι ⁻¹ᵁ V))
    (ha : K.ideal ⟨j.imageι ⁻¹ᵁ V, hV.preimage j.imageι⟩ = Ideal.span {a}) : IsRegular a := by
  have hpre : j.toImage ⁻¹ᵁ (j.imageι ⁻¹ᵁ V) = j ⁻¹ᵁ V := by
    rw [← Scheme.Hom.comp_preimage, Scheme.Hom.toImage_imageι]
  have hunit : IsUnit (j.toImage.app (j.imageι ⁻¹ᵁ V) a) := by
    refine Ideal.span_singleton_eq_top.mp ?_
    have h := DCAG.IdealSheaf.ideal_comap_appLE K j.toImage ⟨_, hV.preimage j.imageι⟩
      ⟨j.toImage ⁻¹ᵁ (j.imageι ⁻¹ᵁ V), by rw [hpre]; exact hV.preimage j⟩ le_rfl
    rw [hK, Scheme.IdealSheafData.ideal_top, Pi.top_apply, ha, Ideal.map_span,
      Set.image_singleton, Scheme.Hom.appLE_eq_app] at h
    exact h.symm
  have hinj := j.toImage_app_injective ⟨V, hV⟩
  refine (Commute.isRegular_iff fun z ↦ mul_comm _ z).2 fun b c hbc ↦ hinj (hunit.isRegular.left ?_)
  simpa only [map_mul] using congrArg (j.toImage.app (j.imageι ⁻¹ᵁ V)).hom hbc

/-- Let `D` be an effective Cartier divisor on `S` and `j : Z ⟶ T` an affine morphism over `S` whose
image avoids the support of `D`. The inverse image of `D` on the scheme-theoretic image of `j` is an
effective Cartier divisor. -/
theorem isEffectiveCartierDivisor_comap_imageι_comp {Z T S : Scheme.{u}} (j : Z ⟶ T)
    [IsAffineHom j] (g : T ⟶ S) (D : S.IdealSheafData)
    (hD : DCAG.Divisors.IsEffectiveCartierDivisor D)
    (havoid : ∀ z : Z, g (j z) ∉ D.support) :
    DCAG.Divisors.IsEffectiveCartierDivisor (D.comap (j.imageι ≫ g)) := by
  have hK : (D.comap (j.imageι ≫ g)).comap j.toImage = ⊤ := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Category.assoc, Scheme.Hom.toImage_imageι]
    refine (Scheme.IdealSheafData.support_eq_bot_iff _).mp ?_
    rw [Scheme.IdealSheafData.support_comap]
    exact TopologicalSpace.Closeds.ext (Set.eq_empty_iff_forall_notMem.mpr havoid)
  refine DCAG.Divisors.isEffectiveCartierDivisor_of_forall_exists_affineOpen _ fun x ↦ ?_
  obtain ⟨U, hU, hxU, t, -, ht⟩ :=
    DCAG.Divisors.exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor D hD
      (g (j.imageι x))
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    T.isBasis_affineOpens.exists_subset_of_mem_open
      (show j.imageι x ∈ g ⁻¹ᵁ U from hxU) (g ⁻¹ᵁ U).isOpen
  have hle : j.imageι ⁻¹ᵁ V ≤ (j.imageι ≫ g) ⁻¹ᵁ U := fun y hy ↦ hVU hy
  have ha : (D.comap (j.imageι ≫ g)).ideal ⟨j.imageι ⁻¹ᵁ V, hV.preimage j.imageι⟩ =
      Ideal.span {(j.imageι ≫ g).appLE U (j.imageι ⁻¹ᵁ V) hle t} := by
    rw [DCAG.IdealSheaf.ideal_comap_appLE D (j.imageι ≫ g) ⟨U, hU⟩
      ⟨j.imageι ⁻¹ᵁ V, hV.preimage j.imageι⟩ hle, ht, Ideal.map_span, Set.image_singleton]
  exact ⟨_, hV.preimage j.imageι, hxV, _, isRegular_of_ideal_eq_span j _ hK hV _ ha, ha⟩

section StrictTransform

variable {X S : Scheme.{u}} (f : X ⟶ S) (ℐ : S.IdealSheafData)

/-- The inclusion of the complement of the inverse image of the exceptional divisor into `X ×_S S'`
is affine. -/
instance isAffineHom_exceptionalComplement_ι :
    IsAffineHom
      (DCAG.StrictTransform.exceptionalComplement f (blowUpToBase ℐ)
        (exceptionalIdeal ℐ)).ι :=
  MorphismProperty.of_isPullback
    (isPullback_morphismRestrict (pullback.snd f (blowUpToBase ℐ))
      (exceptionalIdeal ℐ).support.compl)
    (DCAG.Divisors.isAffineHom_compl_of_isEffectiveCartierDivisor (exceptionalIdeal ℐ)
      (DCAG.Blowup.isEffectiveCartierDivisor_exceptionalIdeal ℐ))

/-- The inverse image of `ℐ` on the strict transform of `X` is an effective Cartier divisor. -/
theorem isCartierOver_strictTransform :
    DCAG.Blowup.IsCartierOver (ℐ.comap f)
      (Over.mk ((DCAG.StrictTransform.ideal f (blowUpToBase ℐ)
        (exceptionalIdeal ℐ)).subschemeι ≫ pullback.fst f (blowUpToBase ℐ))) := by
  have hc := isEffectiveCartierDivisor_comap_imageι_comp
    (DCAG.StrictTransform.exceptionalComplement f (blowUpToBase ℐ) (exceptionalIdeal ℐ)).ι
    (pullback.snd f (blowUpToBase ℐ)) (exceptionalIdeal ℐ)
    (DCAG.Blowup.isEffectiveCartierDivisor_exceptionalIdeal ℐ) (fun z ↦ z.property)
  change DCAG.Divisors.IsEffectiveCartierDivisor
    ((ℐ.comap f).comap ((DCAG.StrictTransform.ideal f (blowUpToBase ℐ)
      (exceptionalIdeal ℐ)).subschemeι ≫ pullback.fst f (blowUpToBase ℐ)))
  rw [DCAG.StrictTransform.ideal_eq_ker_ι]
  have heq : (ℐ.comap f).comap
      ((DCAG.StrictTransform.exceptionalComplement f (blowUpToBase ℐ)
        (exceptionalIdeal ℐ)).ι.imageι ≫ pullback.fst f (blowUpToBase ℐ)) =
      (exceptionalIdeal ℐ).comap
        ((DCAG.StrictTransform.exceptionalComplement f (blowUpToBase ℐ)
          (exceptionalIdeal ℐ)).ι.imageι ≫ pullback.snd f (blowUpToBase ℐ)) := by
    rw [exceptionalIdeal, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp]
    congr 1
    simp only [Category.assoc, pullback.condition]
  rwa [heq]

/-- The inverse image of `ℐ` on the blowup of `X` in `ℐ·𝒪_X` is an effective Cartier divisor. -/
theorem isCartierOver_blowUpToBase_comap_comp :
    DCAG.Blowup.IsCartierOver ℐ (Over.mk (blowUpToBase (ℐ.comap f) ≫ f)) := by
  change DCAG.Divisors.IsEffectiveCartierDivisor (ℐ.comap (blowUpToBase (ℐ.comap f) ≫ f))
  rw [Scheme.IdealSheafData.comap_comp]
  exact DCAG.Blowup.isEffectiveCartierDivisor_exceptionalIdeal (ℐ.comap f)

/-- The morphism from the blowup of `X` in `ℐ·𝒪_X` to `X ×_S S'` over `X`. -/
def blowUpComapToBaseChange :
    blowUp (ℐ.comap f) ⟶ Limits.pullback f (blowUpToBase ℐ) :=
  pullback.lift (blowUpToBase (ℐ.comap f))
    (blowUpLift ℐ (blowUpToBase (ℐ.comap f) ≫ f) (isCartierOver_blowUpToBase_comap_comp f ℐ))
    (blowUpLift_comp ℐ _ _).symm

/-- The morphism `blowUpComapToBaseChange f ℐ` lies over `X`. -/
@[simp]
theorem blowUpComapToBaseChange_fst :
    blowUpComapToBaseChange f ℐ ≫ pullback.fst f (blowUpToBase ℐ) =
      blowUpToBase (ℐ.comap f) :=
  pullback.lift_fst _ _ _

/-- The composite of `blowUpComapToBaseChange f ℐ` with the projection to `S'` lies over `S`. -/
theorem blowUpComapToBaseChange_snd_comp :
    (blowUpComapToBaseChange f ℐ ≫ pullback.snd f (blowUpToBase ℐ)) ≫ blowUpToBase ℐ =
      blowUpToBase (ℐ.comap f) ≫ f := by
  rw [Category.assoc, ← pullback.condition, ← Category.assoc, blowUpComapToBaseChange_fst]

/-- The support of the exceptional divisor of the blowup of `X` in `ℐ·𝒪_X` is the inverse image of
that of the blowup of `S` in `ℐ`. -/
private theorem support_exceptionalIdeal_comap :
    ((exceptionalIdeal (ℐ.comap f)).support : Set (blowUp (ℐ.comap f))) =
      (blowUpComapToBaseChange f ℐ ≫ pullback.snd f (blowUpToBase ℐ)).base ⁻¹'
        (exceptionalIdeal ℐ).support := by
  have h : exceptionalIdeal (ℐ.comap f) = (exceptionalIdeal ℐ).comap
      (blowUpComapToBaseChange f ℐ ≫ pullback.snd f (blowUpToBase ℐ)) := by
    rw [exceptionalIdeal, exceptionalIdeal, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, blowUpComapToBaseChange_snd_comp]
  exact congrArg SetLike.coe ((congrArg Scheme.IdealSheafData.support h).trans
    (Scheme.IdealSheafData.support_comap _ _))

/-- The ideal of the strict transform is contained in the kernel of `blowUpComapToBaseChange f ℐ`.
-/
theorem ideal_strictTransform_le_ker_blowUpComapToBaseChange :
    DCAG.StrictTransform.ideal f (blowUpToBase ℐ) (exceptionalIdeal ℐ) ≤
      (blowUpComapToBaseChange f ℐ).ker := by
  let V : (blowUp (ℐ.comap f)).Opens := (exceptionalIdeal (ℐ.comap f)).support.compl
  have : IsSchemeTheoreticallyDominant V.ι :=
    DCAG.SchemeTheoreticImage.isSchemeTheoreticallyDominant_of_dense V
      (DCAG.Divisors.isSchemeTheoreticallyDense_compl_of_isEffectiveCartierDivisor _
        (DCAG.Blowup.isEffectiveCartierDivisor_exceptionalIdeal (ℐ.comap f)))
  have hrange : Set.range (V.ι ≫ blowUpComapToBaseChange f ℐ) ⊆
      Set.range (DCAG.StrictTransform.exceptionalComplement f (blowUpToBase ℐ)
        (exceptionalIdeal ℐ)).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    have hz : V.ι z ∉ ((exceptionalIdeal (ℐ.comap f)).support :
        Set (blowUp (ℐ.comap f))) := z.property
    rwa [support_exceptionalIdeal_comap] at hz
  rw [DCAG.StrictTransform.ideal_eq_ker_ι]
  calc _ ≤ (IsOpenImmersion.lift _ (V.ι ≫ blowUpComapToBaseChange f ℐ) hrange ≫ _).ker :=
        Scheme.Hom.le_ker_comp _ _
    _ = (blowUpComapToBaseChange f ℐ).ker := by
      rw [IsOpenImmersion.lift_fac, Scheme.Hom.ker_comp, V.ι.ker_eq_bot,
        Scheme.IdealSheafData.map_bot]

/-- The morphism from the blowup of `X` in `ℐ·𝒪_X` to the strict transform of `X`. -/
def blowUpComapToStrictTransform :
    blowUp (ℐ.comap f) ⟶
      (DCAG.StrictTransform.ideal f (blowUpToBase ℐ) (exceptionalIdeal ℐ)).subscheme :=
  (blowUpComapToBaseChange f ℐ).toImage ≫ Scheme.IdealSheafData.inclusion
    (ideal_strictTransform_le_ker_blowUpComapToBaseChange f ℐ)

/-- The composite of `blowUpComapToStrictTransform f ℐ` with the inclusion of the strict transform
is `blowUpComapToBaseChange f ℐ`. -/
@[reassoc (attr := simp)]
theorem blowUpComapToStrictTransform_subschemeι :
    blowUpComapToStrictTransform f ℐ ≫
        (DCAG.StrictTransform.ideal f (blowUpToBase ℐ) (exceptionalIdeal ℐ)).subschemeι =
      blowUpComapToBaseChange f ℐ := by
  rw [blowUpComapToStrictTransform, Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι,
    Scheme.Hom.toImage_imageι]

/-- The strict transform of `X` under the blowup of `S` in `ℐ` is canonically isomorphic over `X` to
the blowup of `X` in the inverse image of `ℐ`. -/
@[stacks 080E "scheme", sga "5 VII 9.5" "First clause only"]
def strictTransformBlowUpIso :
    Over.mk ((DCAG.StrictTransform.ideal f (blowUpToBase ℐ) (exceptionalIdeal ℐ)).subschemeι ≫
      pullback.fst f (blowUpToBase ℐ)) ≅ Over.mk (blowUpToBase (ℐ.comap f)) :=
  have hc := isCartierOver_strictTransform f ℐ
  have hq : blowUpComapToStrictTransform f ℐ ≫
      (DCAG.StrictTransform.ideal f (blowUpToBase ℐ) (exceptionalIdeal ℐ)).subschemeι ≫
        pullback.fst f (blowUpToBase ℐ) = blowUpToBase (ℐ.comap f) := by
    rw [blowUpComapToStrictTransform_subschemeι_assoc, blowUpComapToBaseChange_fst]
  { hom := Over.homMk (blowUpLift (ℐ.comap f) _ hc) (blowUpLift_comp _ _ hc)
    inv := Over.homMk (blowUpComapToStrictTransform f ℐ) hq
    hom_inv_id := by
      ext1
      have hc' : DCAG.Blowup.IsCartierOver ℐ (Over.mk ((DCAG.StrictTransform.ideal f
          (blowUpToBase ℐ) (exceptionalIdeal ℐ)).subschemeι ≫ pullback.fst f (blowUpToBase ℐ) ≫
            f)) := by
        change DCAG.Divisors.IsEffectiveCartierDivisor (ℐ.comap (_ ≫ _ ≫ f))
        rw [← Category.assoc, Scheme.IdealSheafData.comap_comp]
        exact hc
      change blowUpLift (ℐ.comap f) _ hc ≫ blowUpComapToStrictTransform f ℐ = 𝟙 _
      refine (cancel_mono (DCAG.StrictTransform.ideal f (blowUpToBase ℐ)
        (exceptionalIdeal ℐ)).subschemeι).mp ?_
      rw [Category.assoc, blowUpComapToStrictTransform_subschemeι, Category.id_comp]
      refine pullback.hom_ext ?_ (blowUp_hom_ext hc' ?_ ?_)
      · rw [Category.assoc, blowUpComapToBaseChange_fst, blowUpLift_comp]
      · rw [Category.assoc, Category.assoc, ← Category.assoc (blowUpComapToBaseChange f ℐ),
          blowUpComapToBaseChange_snd_comp, ← Category.assoc, blowUpLift_comp, Category.assoc]
      · rw [Category.assoc, ← pullback.condition]
    inv_hom_id := by
      ext1
      exact blowUp_hom_ext (DCAG.Blowup.isEffectiveCartierDivisor_exceptionalIdeal (ℐ.comap f))
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (blowUpLift_comp _ _ hc)).trans hq))
        (Category.id_comp _) }

end StrictTransform

section StrictTransformModule

open Scheme.Modules DCAG.StrictTransform

variable {X S : Scheme.{u}} (f : X ⟶ S) (ℐ : S.IdealSheafData)

/-- The isomorphism of `X ×_X X'`, for `X'` the blowup of `X` in `ℐ·𝒪_X`, with the strict transform
of `X`. -/
def strictTransformBlowUpComapIso :
    baseChange (𝟙 X) (blowUpToBase (ℐ.comap f)) ≅
      (ideal f (blowUpToBase ℐ) (exceptionalIdeal ℐ)).subscheme :=
  asIso (pullback.snd (𝟙 X) (blowUpToBase (ℐ.comap f))) ≪≫
    ((Over.forget X).mapIso (strictTransformBlowUpIso f ℐ)).symm

/-- The closed immersion `X' ⟶ X ×_S S'` with image the strict transform of `X`, for `X'` the blowup
of `X` in `ℐ·𝒪_X`, written as `X ×_X X'`. -/
def strictTransformBlowUpι :
    baseChange (𝟙 X) (blowUpToBase (ℐ.comap f)) ⟶ baseChange f (blowUpToBase ℐ) :=
  (strictTransformBlowUpComapIso f ℐ).hom ≫
    (ideal f (blowUpToBase ℐ) (exceptionalIdeal ℐ)).subschemeι

/-- The morphism `strictTransformBlowUpι f ℐ` is a closed immersion. -/
instance isClosedImmersion_strictTransformBlowUpι :
    IsClosedImmersion (strictTransformBlowUpι f ℐ) := by
  rw [strictTransformBlowUpι]
  infer_instance

/-- The morphism `strictTransformBlowUpι f ℐ` lies over `X`. -/
lemma strictTransformBlowUpι_fst :
    strictTransformBlowUpι f ℐ ≫ pullback.fst f (blowUpToBase ℐ) =
      pullback.fst (𝟙 X) (blowUpToBase (ℐ.comap f)) := by
  have hw := (strictTransformBlowUpIso f ℐ).inv.w
  rw [strictTransformBlowUpι, strictTransformBlowUpComapIso]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Over.forget_map, asIso_hom,
    Category.assoc]
  rw [show (strictTransformBlowUpIso f ℐ).inv.left ≫
      (ideal f (blowUpToBase ℐ) (exceptionalIdeal ℐ)).subschemeι ≫
        pullback.fst f (blowUpToBase ℐ) = blowUpToBase (ℐ.comap f) from hw]
  simpa using (pullback.condition (f := 𝟙 X) (g := blowUpToBase (ℐ.comap f))).symm

/-- The inverse image of the exceptional divisor in `X ×_S S'` is the inverse image of the support
of `ℐ·𝒪_X`. -/
lemma exceptionalPreimage_eq_preimage_support_comap :
    exceptionalPreimage f (blowUpToBase ℐ) (exceptionalIdeal ℐ) =
      (pullback.fst f (blowUpToBase ℐ)).base ⁻¹' (ℐ.comap f).support := by
  have hExc : ((exceptionalIdeal ℐ).support : Set (blowUp ℐ)) =
      (blowUpToBase ℐ).base ⁻¹' (ℐ.support : Set S) :=
    congrArg SetLike.coe (Scheme.IdealSheafData.support_comap ℐ (blowUpToBase ℐ))
  have hPull : ((ℐ.comap f).support : Set X) = f.base ⁻¹' (ℐ.support : Set S) :=
    congrArg SetLike.coe (Scheme.IdealSheafData.support_comap ℐ f)
  ext y
  change (pullback.snd f (blowUpToBase ℐ)) y ∈ ((exceptionalIdeal ℐ).support : Set (blowUp ℐ)) ↔
    (pullback.fst f (blowUpToBase ℐ)) y ∈ ((ℐ.comap f).support : Set X)
  rw [hExc, hPull]
  have hy := congrArg (fun k : baseChange f (blowUpToBase ℐ) ⟶ S ↦ k y)
    (pullback.condition (f := f) (g := blowUpToBase ℐ))
  change (pullback.snd f (blowUpToBase ℐ) ≫ blowUpToBase ℐ) y ∈ (ℐ.support : Set S) ↔
    (pullback.fst f (blowUpToBase ℐ) ≫ f) y ∈ (ℐ.support : Set S)
  exact ⟨fun h ↦ hy.symm ▸ h, fun h ↦ hy ▸ h⟩

/-- The inverse image of the exceptional divisor of `S'` under `strictTransformBlowUpι f ℐ` is the
exceptional divisor of `X'`. -/
lemma preimage_exceptionalPreimage_strictTransformBlowUpι :
    (strictTransformBlowUpι f ℐ).base ⁻¹'
        exceptionalPreimage f (blowUpToBase ℐ) (exceptionalIdeal ℐ) =
      exceptionalPreimage (𝟙 X) (blowUpToBase (ℐ.comap f)) (exceptionalIdeal (ℐ.comap f)) := by
  rw [exceptionalPreimage_eq_preimage_support_comap f ℐ,
    exceptionalPreimage_eq_preimage_support_comap (𝟙 X) (ℐ.comap f),
    Scheme.IdealSheafData.comap_id]
  ext z
  have hz := congrArg (fun k : baseChange (𝟙 X) (blowUpToBase (ℐ.comap f)) ⟶ X ↦ k z)
    (strictTransformBlowUpι_fst f ℐ)
  change (strictTransformBlowUpι f ℐ ≫ pullback.fst f (blowUpToBase ℐ)) z ∈
      ((ℐ.comap f).support : Set X) ↔
    (pullback.fst (𝟙 X) (blowUpToBase (ℐ.comap f))) z ∈ ((ℐ.comap f).support : Set X)
  exact Iff.of_eq (congrArg (fun x ↦ x ∈ ((ℐ.comap f).support : Set X)) hz)

/-- The inverse image under `strictTransformBlowUpι f ℐ` of the complement of the exceptional
divisor is the complement of the exceptional divisor. -/
lemma preimage_exceptionalComplement_strictTransformBlowUpι :
    strictTransformBlowUpι f ℐ ⁻¹ᵁ
        exceptionalComplement f (blowUpToBase ℐ) (exceptionalIdeal ℐ) =
      exceptionalComplement (𝟙 X) (blowUpToBase (ℐ.comap f)) (exceptionalIdeal (ℐ.comap f)) := by
  apply TopologicalSpace.Opens.ext
  change (strictTransformBlowUpι f ℐ).base ⁻¹'
      (exceptionalComplement f (blowUpToBase ℐ) (exceptionalIdeal ℐ) :
        Set (baseChange f (blowUpToBase ℐ))) = _
  rw [← compl_compl (exceptionalComplement f (blowUpToBase ℐ) (exceptionalIdeal ℐ) :
      Set (baseChange f (blowUpToBase ℐ))),
    ← exceptionalPreimage_eq_compl, Set.preimage_compl,
    preimage_exceptionalPreimage_strictTransformBlowUpι, exceptionalPreimage_eq_compl,
    compl_compl]

/-- The statement of `preimage_exceptionalPreimage_strictTransformBlowUpι` for the complement of the
open complement. -/
lemma preimage_compl_exceptionalComplement_strictTransformBlowUpι :
    (strictTransformBlowUpι f ℐ).base ⁻¹'
        (exceptionalComplement f (blowUpToBase ℐ) (exceptionalIdeal ℐ) :
          Set (baseChange f (blowUpToBase ℐ)))ᶜ =
      exceptionalPreimage (𝟙 X) (blowUpToBase (ℐ.comap f)) (exceptionalIdeal (ℐ.comap f)) := by
  rw [← exceptionalPreimage_eq_compl, preimage_exceptionalPreimage_strictTransformBlowUpι]

/-- The inclusion of the complement of the exceptional divisor of `X ×_S S'` into the strict
transform, written as `X ×_X X'`. -/
def exceptionalComplementToBlowUpComap :
    (exceptionalComplement f (blowUpToBase ℐ) (exceptionalIdeal ℐ)).toScheme ⟶
      baseChange (𝟙 X) (blowUpToBase (ℐ.comap f)) :=
  (exceptionalComplement f (blowUpToBase ℐ) (exceptionalIdeal ℐ)).ι.toImage ≫
    Scheme.IdealSheafData.inclusion
      (le_of_eq (ideal_eq_ker_ι f (blowUpToBase ℐ) (exceptionalIdeal ℐ))) ≫
    (strictTransformBlowUpComapIso f ℐ).inv

/-- The composite of `exceptionalComplementToBlowUpComap f ℐ` with `strictTransformBlowUpι f ℐ` is
the inclusion into `X ×_S S'`. -/
lemma exceptionalComplementToBlowUpComap_comp :
    exceptionalComplementToBlowUpComap f ℐ ≫ strictTransformBlowUpι f ℐ =
      (exceptionalComplement f (blowUpToBase ℐ) (exceptionalIdeal ℐ)).ι := by
  rw [exceptionalComplementToBlowUpComap, strictTransformBlowUpι]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [Scheme.IdealSheafData.inclusion_subschemeι, Scheme.Hom.toImage_imageι]

/-- The pullback to `X'` of the pullback of `F` to `X ×_S S'` is the pullback of `F` to `X'`. -/
def pullbackStrictTransformBlowUpIso (F : X.Modules) :
    (Scheme.Modules.pullback (strictTransformBlowUpι f ℐ)).obj
        ((Scheme.Modules.pullback (pullback.fst f (blowUpToBase ℐ))).obj F) ≅
      (Scheme.Modules.pullback (pullback.fst (𝟙 X) (blowUpToBase (ℐ.comap f)))).obj F :=
  (Scheme.Modules.pullbackComp (strictTransformBlowUpι f ℐ)
      (pullback.fst f (blowUpToBase ℐ))).app F ≪≫
    (Scheme.Modules.pullbackCongr (strictTransformBlowUpι_fst f ℐ)).app F

/-- The morphism from the pullback of `F` to `X ×_S S'` to the direct image of the strict transform
of `F` relative to `X'` is an epimorphism. -/
instance epi_unit_comp_pushforward_map_π (F : X.Modules) :
    Epi ((Scheme.Modules.pullbackPushforwardAdjunction (strictTransformBlowUpι f ℐ)).unit.app
          ((Scheme.Modules.pullback (pullback.fst f (blowUpToBase ℐ))).obj F) ≫
        (Scheme.Modules.pushforward (strictTransformBlowUpι f ℐ)).map
          ((pullbackStrictTransformBlowUpIso f ℐ F).hom ≫
            π (𝟙 X) (blowUpToBase (ℐ.comap f)) (exceptionalIdeal (ℐ.comap f)) F)) := by
  have hfull := DCAG.ClosedImmersion.full_pushforward (strictTransformBlowUpι f ℐ)
  have hfaith := DCAG.ClosedImmersion.faithful_pushforward (strictTransformBlowUpι f ℐ)
  have hpe : (Scheme.Modules.pushforward (strictTransformBlowUpι f ℐ)).PreservesEpimorphisms :=
    inferInstanceAs ((RingedSpaceModuleAdjunction.modulePushforward
      (strictTransformBlowUpι f ℐ).toLRSHom.toShHom).PreservesEpimorphisms)
  have hunit := DCAG.ClosedImmersion.epi_unit_app (strictTransformBlowUpι f ℐ)
    ((Scheme.Modules.pullback (pullback.fst f (blowUpToBase ℐ))).obj F)
  exact epi_comp _ _

/-- The direct image of the strict transform of `F` relative to `X'` embeds into the direct image of
its restriction to the complement of the exceptional divisor. -/
instance mono_unit_app_pushforward_sheaf_blowUpComap (F : X.Modules) :
    Mono ((restrictAdjunction
      (exceptionalComplement f (blowUpToBase ℐ) (exceptionalIdeal ℐ)).ι).unit.app
      ((Scheme.Modules.pushforward (strictTransformBlowUpι f ℐ)).obj
        (sheaf (𝟙 X) (blowUpToBase (ℐ.comap f)) (exceptionalIdeal (ℐ.comap f)) F))) :=
  mono_unit_app_of_supportedSections_eq_zero _ _ fun U s hs ↦
    supportedSections_pushforward_eq_zero _ _
      (preimage_compl_exceptionalComplement_strictTransformBlowUpι f ℐ) _
      (supportedSections_sheaf_eq_zero (𝟙 X) (blowUpToBase (ℐ.comap f))
        (exceptionalIdeal (ℐ.comap f)) F) U s hs

/-- The morphism from the pullback of `F` to `X ×_S S'` to the direct image of the strict transform
of `F` relative to `X'` is an isomorphism on the complement of the exceptional divisor. -/
instance isIso_restrictFunctor_map_unit_comp_pushforward_map_π (F : X.Modules) :
    IsIso ((restrictFunctor
      (exceptionalComplement f (blowUpToBase ℐ) (exceptionalIdeal ℐ)).ι).map
      ((Scheme.Modules.pullbackPushforwardAdjunction (strictTransformBlowUpι f ℐ)).unit.app
          ((Scheme.Modules.pullback (pullback.fst f (blowUpToBase ℐ))).obj F) ≫
        (Scheme.Modules.pushforward (strictTransformBlowUpι f ℐ)).map
          ((pullbackStrictTransformBlowUpIso f ℐ F).hom ≫
            π (𝟙 X) (blowUpToBase (ℐ.comap f)) (exceptionalIdeal (ℐ.comap f)) F))) := by
  have hfull := DCAG.ClosedImmersion.full_pushforward (strictTransformBlowUpι f ℐ)
  have hfaith := DCAG.ClosedImmersion.faithful_pushforward (strictTransformBlowUpι f ℐ)
  have h1 := isIso_restrictFunctor_map_unit_of_section (strictTransformBlowUpι f ℐ)
    (exceptionalComplement f (blowUpToBase ℐ) (exceptionalIdeal ℐ))
    (exceptionalComplementToBlowUpComap f ℐ) (exceptionalComplementToBlowUpComap_comp f ℐ)
    ((Scheme.Modules.pullback (pullback.fst f (blowUpToBase ℐ))).obj F)
  have hπ := isIso_restrictFunctor_map_π (𝟙 X) (blowUpToBase (ℐ.comap f))
    (exceptionalIdeal (ℐ.comap f)) F
  have h2 : IsIso ((restrictFunctor
      (exceptionalComplement (𝟙 X) (blowUpToBase (ℐ.comap f))
        (exceptionalIdeal (ℐ.comap f))).ι).map
      ((pullbackStrictTransformBlowUpIso f ℐ F).hom ≫
        π (𝟙 X) (blowUpToBase (ℐ.comap f)) (exceptionalIdeal (ℐ.comap f)) F)) := by
    rw [Functor.map_comp]
    infer_instance
  have h3 := isIso_restrictFunctor_map_pushforward_map (strictTransformBlowUpι f ℐ)
    (exceptionalComplement f (blowUpToBase ℐ) (exceptionalIdeal ℐ))
    (preimage_exceptionalComplement_strictTransformBlowUpι f ℐ) _ h2
  rw [Functor.map_comp]
  infer_instance

/-- The strict transform of `F` is isomorphic to the direct image of its strict transform relative
to `X'`, compatibly with the morphisms from the pullback of `F` to `X ×_S S'`. -/
theorem exists_strictTransformSheafBlowUpIso (F : X.Modules) :
    ∃ e : sheaf f (blowUpToBase ℐ) (exceptionalIdeal ℐ) F ≅
        (Scheme.Modules.pushforward (strictTransformBlowUpι f ℐ)).obj
          (sheaf (𝟙 X) (blowUpToBase (ℐ.comap f)) (exceptionalIdeal (ℐ.comap f)) F),
      π f (blowUpToBase ℐ) (exceptionalIdeal ℐ) F ≫ e.hom =
        (Scheme.Modules.pullbackPushforwardAdjunction (strictTransformBlowUpι f ℐ)).unit.app
            ((Scheme.Modules.pullback (pullback.fst f (blowUpToBase ℐ))).obj F) ≫
          (Scheme.Modules.pushforward (strictTransformBlowUpι f ℐ)).map
            ((pullbackStrictTransformBlowUpIso f ℐ F).hom ≫
              π (𝟙 X) (blowUpToBase (ℐ.comap f)) (exceptionalIdeal (ℐ.comap f)) F) :=
  exists_iso f (blowUpToBase ℐ) (exceptionalIdeal ℐ) F _

/-- The strict transform of a sheaf of `𝒪_X`-modules `F` under the blowup of `S` in `ℐ` is
canonically isomorphic to the direct image, along the closed immersion `X' ⟶ X ×_S S'`, of the
strict transform of `F` relative to the blowup `X'` of `X` in `ℐ·𝒪_X`. -/
@[stacks 080E "sheaf"]
def strictTransformSheafBlowUpIso (F : X.Modules) :
    sheaf f (blowUpToBase ℐ) (exceptionalIdeal ℐ) F ≅
      (Scheme.Modules.pushforward (strictTransformBlowUpι f ℐ)).obj
        (sheaf (𝟙 X) (blowUpToBase (ℐ.comap f)) (exceptionalIdeal (ℐ.comap f)) F) :=
  (exists_strictTransformSheafBlowUpIso f ℐ F).choose

end StrictTransformModule

end AlgebraicGeometry

end
