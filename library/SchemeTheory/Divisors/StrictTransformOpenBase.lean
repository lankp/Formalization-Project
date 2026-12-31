/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/StrictTransformOpenBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import SchemeTheory.Divisors.CompositionModule
public import SchemeTheory.Divisors.OpenRestriction

/-!
# Strict transforms over an open of the base

Let `f : X ⟶ S` be a morphism of schemes, `K` an ideal sheaf on `S` and `V` an open of `S`. The
strict transform of the part of `X` over `V`, along the blowup of `V` in the restriction of `K`, is
the part over `V` of the strict transform of `X`. The same holds for modules.

## Main results

* `AlgebraicGeometry.exists_strictTransformBlowUp_iso_restrict`

## References

* [Stacks Project, Tag 0805](https://stacks.math.columbia.edu/tag/0805)
* [Stacks Project, Tag 080A](https://stacks.math.columbia.edu/tag/080A)
* [Stacks Project, Tag 080D](https://stacks.math.columbia.edu/tag/080D)
* [Stacks Project, Tag 080Y](https://stacks.math.columbia.edu/tag/080Y)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- An isomorphism of schemes is surjective on points. -/
lemma surjective_base_of_isIso {A B : Scheme.{u}} (e : A ⟶ B) [IsIso e] :
    Function.Surjective e.base := by
  have : Surjective e := inferInstance
  exact e.surjective

variable {X S : Scheme.{u}} (f : X ⟶ S) (K : S.IdealSheafData) (V : S.Opens)

/-- The blowup of `V` in the restriction of `K` is the part over `V` of the blowup of `S` in `K`. -/
private lemma exists_iso_blowUp_comap_ι :
    ∃ eT : blowUp (K.comap V.ι) ≅ (blowUpToBase K ⁻¹ᵁ V : (blowUp K).Opens).toScheme,
      blowUpToBase (K.comap V.ι) ≫ V.ι =
        (eT.hom ≫ (blowUpToBase K ⁻¹ᵁ V : (blowUp K).Opens).ι) ≫ blowUpToBase K := by
  obtain ⟨t, ht⟩ := AlgebraicGeometry.exists_isPullback_blowUpToBase_comap V.ι K
  have h := isPullback_morphismRestrict (blowUpToBase K) V
  exact ⟨ht.isoIsPullback _ _ h, by rw [ht.isoIsPullback_hom_snd _ _ h]; exact ht.w⟩

section Restrict

variable (eT : blowUp (K.comap V.ι) ≅ (blowUpToBase K ⁻¹ᵁ V : (blowUp K).Opens).toScheme)
  (h : blowUpToBase (K.comap V.ι) ≫ V.ι =
    (eT.hom ≫ (blowUpToBase K ⁻¹ᵁ V : (blowUp K).Opens).ι) ≫ blowUpToBase K)

/-- The open immersion of the base change of the part of `X` over `V` in that of `X`. -/
private abbrev restrictBaseChange :
    DCAG.StrictTransform.baseChange (pullback.snd f V.ι) (blowUpToBase (K.comap V.ι)) ⟶
      DCAG.StrictTransform.baseChange f (blowUpToBase K) :=
  pullback.map (pullback.snd f V.ι) (blowUpToBase (K.comap V.ι)) f (blowUpToBase K)
    (pullback.fst f V.ι) (eT.hom ≫ (blowUpToBase K ⁻¹ᵁ V : (blowUp K).Opens).ι) V.ι
    pullback.condition.symm h

private instance isOpenImmersion_restrictBaseChange :
    IsOpenImmersion (restrictBaseChange f K V eT h) :=
  Scheme.pullback_map_isOpenImmersion _ _ _ _ _ _ _ _ _

/-- The inverse images of the exceptional divisors correspond. -/
private lemma exceptionalPreimage_restrictBaseChange :
    DCAG.StrictTransform.exceptionalPreimage (pullback.snd f V.ι)
        (blowUpToBase (K.comap V.ι)) (exceptionalIdeal (K.comap V.ι)) =
      (restrictBaseChange f K V eT h).base ⁻¹' DCAG.StrictTransform.exceptionalPreimage f
        (blowUpToBase K) (exceptionalIdeal K) := by
  let t := eT.hom ≫ (blowUpToBase K ⁻¹ᵁ V : (blowUp K).Opens).ι
  have hE : exceptionalIdeal (K.comap V.ι) = (exceptionalIdeal K).comap t := by
    rw [exceptionalIdeal, exceptionalIdeal, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, h]
  have hsupp : ((exceptionalIdeal (K.comap V.ι)).support : Set (blowUp (K.comap V.ι))) =
      t.base ⁻¹' ((exceptionalIdeal K).support : Set (blowUp K)) :=
    congrArg (fun Z : Closeds (blowUp (K.comap V.ι)) ↦ (Z : Set (blowUp (K.comap V.ι))))
      ((congrArg Scheme.IdealSheafData.support hE).trans
        (Scheme.IdealSheafData.support_comap _ t))
  have hsnd : restrictBaseChange f K V eT h ≫ pullback.snd f (blowUpToBase K) =
      pullback.snd (pullback.snd f V.ι) (blowUpToBase (K.comap V.ι)) ≫ t := pullback.lift_snd _ _ _
  exact (congrArg (fun s ↦ (pullback.snd (pullback.snd f V.ι)
      (blowUpToBase (K.comap V.ι))).base ⁻¹' s) hsupp).trans
    (congrArg (fun k : DCAG.StrictTransform.baseChange (pullback.snd f V.ι)
        (blowUpToBase (K.comap V.ι)) ⟶ blowUp K ↦
      k.base ⁻¹' ((exceptionalIdeal K).support : Set (blowUp K)))
        hsnd.symm)

/-- The base change of the part of `X` over `V` is the part over `V` of that of `X`. -/
private lemma isPullback_restrictBaseChange :
    IsPullback (pullback.snd (pullback.snd f V.ι) (blowUpToBase (K.comap V.ι)) ≫ eT.hom)
      (restrictBaseChange f K V eT h) (blowUpToBase K ⁻¹ᵁ V : (blowUp K).Opens).ι
      (pullback.snd f (blowUpToBase K)) := by
  have ht : Set.range (eT.hom ≫ (blowUpToBase K ⁻¹ᵁ V : (blowUp K).Opens).ι).base =
      Set.range (blowUpToBase K ⁻¹ᵁ V : (blowUp K).Opens).ι.base := by
    simp only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.coe_comp, Set.range_comp]
    rw [(surjective_base_of_isIso eT.hom).range_eq, Set.image_univ]
  refine IsOpenImmersion.isPullback _ _ _ _
    ((pullback.lift_snd _ _ _).trans (Category.assoc _ _ _).symm) (Opens.ext ?_)
  rw [Scheme.Opens.opensRange_ι, Scheme.Hom.coe_opensRange, Scheme.Pullback.range_map,
    Scheme.Pullback.range_fst, Scheme.Opens.range_ι, ht, Scheme.Opens.range_ι]
  refine (Set.inter_eq_right.mpr fun x hx ↦ ?_).symm
  have hpull : f.base ((pullback.fst f (blowUpToBase K)).base x) =
      (blowUpToBase K).base ((pullback.snd f (blowUpToBase K)).base x) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
  simp only [Set.mem_preimage] at hx ⊢
  rw [hpull]
  exact hx

end Restrict

/-- The strict transform of the part of `X` over an open `V` of `S`, along the blowup of `V` in the
restriction of `K`, is the part over `V` of the strict transform of `X`; the same holds for the
strict transform of a module. -/
theorem exists_strictTransformBlowUp_iso_restrict (F : X.Modules) :
    ∃ (eT : blowUp (K.comap V.ι) ≅ (blowUpToBase K ⁻¹ᵁ V : (blowUp K).Opens).toScheme)
      (eY : DCAG.StrictTransform.scheme (pullback.snd f V.ι) (blowUpToBase (K.comap V.ι))
          (exceptionalIdeal (K.comap V.ι)) ≅
        Limits.pullback (strictTransformToBlowUp f K)
          (blowUpToBase K ⁻¹ᵁ V : (blowUp K).Opens).ι),
      strictTransformToBlowUp (pullback.snd f V.ι) (K.comap V.ι) ≫ eT.hom =
          eY.hom ≫ pullback.snd (strictTransformToBlowUp f K)
            (blowUpToBase K ⁻¹ᵁ V : (blowUp K).Opens).ι ∧
        Nonempty (strictTransformBlowUpModule (pullback.snd f V.ι) (K.comap V.ι)
            ((Scheme.Modules.pullback (pullback.fst f V.ι)).obj F) ≅
          (Scheme.Modules.pullback eY.hom).obj
            ((Scheme.Modules.pullback (pullback.fst (strictTransformToBlowUp f K)
              (blowUpToBase K ⁻¹ᵁ V : (blowUp K).Opens).ι)).obj
              (strictTransformBlowUpModule f K F))) := by
  obtain ⟨eT, h⟩ := exists_iso_blowUp_comap_ι K V
  let j := restrictBaseChange f K V eT h
  have hj := exceptionalPreimage_restrictBaseChange f K V eT h
  let eY₁ := DCAG.StrictTransform.schemeRestrictIso f (blowUpToBase K) (exceptionalIdeal K)
    (pullback.snd f V.ι) (blowUpToBase (K.comap V.ι)) (exceptionalIdeal (K.comap V.ι)) j hj
  have hY₁ : eY₁.hom ≫ pullback.snd _ j = _ :=
    DCAG.StrictTransform.schemeRestrictIso_hom_snd f (blowUpToBase K) (exceptionalIdeal K)
      (pullback.snd f V.ι) (blowUpToBase (K.comap V.ι)) (exceptionalIdeal (K.comap V.ι)) j hj
  have hpaste := (IsPullback.of_hasPullback (DCAG.StrictTransform.ideal f (blowUpToBase K)
    (exceptionalIdeal K)).subschemeι j).paste_vert (isPullback_restrictBaseChange f K V eT h).flip
  have hcan := IsPullback.of_hasPullback (strictTransformToBlowUp f K)
    (blowUpToBase K ⁻¹ᵁ V : (blowUp K).Opens).ι
  let eY₂ := hpaste.isoIsPullback _ _ hcan
  refine ⟨eT, eY₁ ≪≫ eY₂, ?_, ⟨?_⟩⟩
  · simp only [Iso.trans_hom, Category.assoc]
    rw [hpaste.isoIsPullback_hom_snd _ _ hcan, ← hY₁]
    simp only [Category.assoc]
  · exact DCAG.StrictTransform.moduleRestrictIso f (blowUpToBase K) (exceptionalIdeal K)
        (pullback.snd f V.ι) (blowUpToBase (K.comap V.ι)) (exceptionalIdeal (K.comap V.ι)) j hj F
        ((Scheme.Modules.pullback (pullback.fst f V.ι)).obj F)
        (Scheme.Modules.pullbackModuleIsoOfSquare (pullback.fst f (blowUpToBase K))
          (pullback.fst (pullback.snd f V.ι) (blowUpToBase (K.comap V.ι))) j
          (pullback.fst f V.ι) (pullback.lift_fst _ _ _) F _ (Iso.refl _)) ≪≫
      (Scheme.Modules.pullback eY₁.hom).mapIso ((Scheme.Modules.pullbackComp eY₂.hom _).app _ ≪≫
        (Scheme.Modules.pullbackCongr (hpaste.isoIsPullback_hom_fst _ _ hcan)).app _).symm ≪≫
      (Scheme.Modules.pullbackComp eY₁.hom eY₂.hom).app _

end AlgebraicGeometry

end
