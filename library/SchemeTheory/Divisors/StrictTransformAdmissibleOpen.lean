/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/StrictTransformAdmissibleOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import SchemeTheory.Divisors.AlgebraicGeometry.StrictTransform.Basic
public import SchemeTheory.Divisors.ReesAlgebra.BlowUp
public import SchemeTheory.MorphismsOfSchemes.FlatMorphisms.EtaleSquare
public import SchemeTheory.PropertiesOfSchemes.FinitePresentationPullbackRestrict
public import SchemeTheory.PropertiesOfSchemes.SupportedSectionsDisjointOpen

/-!
# The strict transform of a module over an open that does not meet the center

Let `f : X ⟶ S` be a morphism of schemes, `I` an ideal sheaf on `S`, `U` an open of `S` that does
not meet the support of `I`, and `F` a module on `X`. Over the inverse image of `U`, the strict
transform of `F` is its pullback. Hence it is of finite presentation there, or flat over the blowup,
if `F` is so over `U`.

## Main results

* `AlgebraicGeometry.isIso_pullback_π_strictTransformSheaf_of_disjoint_support`
* `AlgebraicGeometry.isFinitePresentation_strictTransformSheaf_on_admissible_open`
* `AlgebraicGeometry.isFlatOver_strictTransformSheaf_on_admissible_open`

## References

* [Stacks Project, Tag 0815](https://stacks.math.columbia.edu/tag/0815)
* [Stacks Project, Tag 080D](https://stacks.math.columbia.edu/tag/080D)
* [Stacks Project, Tag 084L](https://stacks.math.columbia.edu/tag/084L)
-/

@[expose] public noncomputable section

open CategoryTheory Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} (f : X ⟶ S) (I : S.IdealSheafData) (F : X.Modules)

/-- The strict transform of a module of finite type is of finite type. -/
theorem isFiniteType_strictTransformSheaf [F.IsFiniteType] :
    (DCAG.StrictTransform.sheaf f (blowUpToBase I) (exceptionalIdeal I) F).IsFiniteType := by
  have _ : ((Scheme.Modules.pullback (pullback.fst f (blowUpToBase I))).obj F).IsFiniteType :=
    SheafOfModules.pullback_isFiniteType
      (pullback.fst f (blowUpToBase I)).toLRSHom.toShHom F
  exact @DCAG.SheafOfModules.isFiniteType_of_epi'.{u} _ _ _ _ _ _ _ _ _
    (DCAG.StrictTransform.π f (blowUpToBase I) (exceptionalIdeal I) F) inferInstance
    (coequalizer.π_epi)

/-- The inverse image of `U` in `X ×_S S'` does not meet that of the exceptional divisor. -/
theorem disjoint_preimage_exceptionalPreimage (U : S.Opens)
    (hUI : Disjoint (U : Set S) (I.support : Set S)) :
    Disjoint
      (((pullback.snd f (blowUpToBase I) ⁻¹ᵁ (blowUpToBase I ⁻¹ᵁ U) :
        (DCAG.StrictTransform.baseChange f (blowUpToBase I)).Opens)) :
          Set (DCAG.StrictTransform.baseChange f (blowUpToBase I)))
      (DCAG.StrictTransform.exceptionalPreimage f (blowUpToBase I) (exceptionalIdeal I)) := by
  have hE : ((exceptionalIdeal I).support : Set (blowUp I)) =
      (blowUpToBase I).base ⁻¹' (I.support : Set S) := by
    change ((I.comap (blowUpToBase I)).support : Set (blowUp I)) = _
    rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage]
  change Disjoint ((pullback.snd f (blowUpToBase I)).base ⁻¹'
      ((blowUpToBase I).base ⁻¹' (U : Set S)))
    ((pullback.snd f (blowUpToBase I)).base ⁻¹'
      ((exceptionalIdeal I).support : Set (blowUp I)))
  rw [hE]
  exact ((hUI.preimage (blowUpToBase I).base).preimage
    (pullback.snd f (blowUpToBase I)).base)

/-- Over the inverse image of `U`, the quotient map from the pullback of `F` to its strict transform
is an isomorphism. -/
theorem isIso_pullback_π_strictTransformSheaf_of_disjoint_support (U : S.Opens)
    (hUI : Disjoint (U : Set S) (I.support : Set S)) :
    IsIso ((Scheme.Modules.pullback
        (pullback.snd f (blowUpToBase I) ⁻¹ᵁ (blowUpToBase I ⁻¹ᵁ U)).ι).map
      (DCAG.StrictTransform.π f (blowUpToBase I) (exceptionalIdeal I) F)) :=
  DCAG.Modules.isIso_pullback_supportedSections_quotient
    ((Scheme.Modules.pullback (pullback.fst f (blowUpToBase I))).obj F)
    (DCAG.StrictTransform.exceptionalPreimage f (blowUpToBase I) (exceptionalIdeal I))
    (pullback.snd f (blowUpToBase I) ⁻¹ᵁ (blowUpToBase I ⁻¹ᵁ U))
    (disjoint_preimage_exceptionalPreimage f I U hUI)

/-- The two inverse images of `U` in `X ×_S S'` agree. -/
private theorem preimage_fst_eq_preimage_snd (U : S.Opens) :
    pullback.fst f (blowUpToBase I) ⁻¹ᵁ (f ⁻¹ᵁ U) =
      pullback.snd f (blowUpToBase I) ⁻¹ᵁ (blowUpToBase I ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage]

/-- If `F` is of finite presentation over `U`, then so is its strict transform over the inverse
image of `U`. -/
theorem isFinitePresentation_strictTransformSheaf_on_admissible_open (U : S.Opens)
    (hUI : Disjoint (U : Set S) (I.support : Set S))
    (hfp : ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj F).IsFinitePresentation) :
    ((Scheme.Modules.pullback
        (pullback.snd f (blowUpToBase I) ⁻¹ᵁ (blowUpToBase I ⁻¹ᵁ U)).ι).obj
      (DCAG.StrictTransform.sheaf f (blowUpToBase I)
        (exceptionalIdeal I) F)).IsFinitePresentation := by
  have hP : ((Scheme.Modules.pullback
        (pullback.snd f (blowUpToBase I) ⁻¹ᵁ (blowUpToBase I ⁻¹ᵁ U)).ι).obj
      ((Scheme.Modules.pullback
        (pullback.fst f (blowUpToBase I))).obj F)).IsFinitePresentation := by
    rw [← preimage_fst_eq_preimage_snd]
    exact DCAG.Modules.isFinitePresentation_pullback_on_preimage
      (pullback.fst f (blowUpToBase I)) F (f ⁻¹ᵁ U) hfp
  have hiso := isIso_pullback_π_strictTransformSheaf_of_disjoint_support f I F U hUI
  exact (SheafOfModules.isFinitePresentation
    (pullback.snd f (blowUpToBase I) ⁻¹ᵁ
      (blowUpToBase I ⁻¹ᵁ U)).toScheme.ringCatSheaf).prop_of_iso
    (@asIso _ _ _ _ _ hiso) hP

/-- Let `α : M ⟶ N` be a morphism of modules that is an isomorphism over the inverse image of `V`.
If `M` is flat over `V`, then so is `N`. -/
theorem isFlatOver_restrict_of_isIso_pullback_map {Y T : Scheme.{u}} (g : Y ⟶ T)
    {M N : Y.Modules} (α : M ⟶ N) (V : T.Opens)
    (hiso : IsIso ((Scheme.Modules.pullback (g ⁻¹ᵁ V).ι).map α))
    (h : IsFlatOver (g ∣_ V).toLRSHom.toShHom
      ((Scheme.Modules.pullback (g ⁻¹ᵁ V).ι).obj M)) :
    IsFlatOver (g ∣_ V).toLRSHom.toShHom
      ((Scheme.Modules.pullback (g ⁻¹ᵁ V).ι).obj N) :=
  fun x ↦ isFlatOverAt_of_moduleIso (g ∣_ V).toLRSHom.toShHom (@asIso _ _ _ _ _ hiso) x (h x)

/-- If a quasi-coherent module `F` is flat over `U`, then its strict transform is flat over the
inverse image of `U` in the blowup. -/
theorem isFlatOver_strictTransformSheaf_on_admissible_open (hF : F.IsQuasicoherent)
    (U : S.Opens) (hUI : Disjoint (U : Set S) (I.support : Set S))
    (hflat : IsFlatOver (f ∣_ U).toLRSHom.toShHom
      ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj F)) :
    IsFlatOver (pullback.snd f (blowUpToBase I) ∣_ (blowUpToBase I ⁻¹ᵁ U)).toLRSHom.toShHom
      ((Scheme.Modules.pullback
          (pullback.snd f (blowUpToBase I) ⁻¹ᵁ (blowUpToBase I ⁻¹ᵁ U)).ι).obj
        (DCAG.StrictTransform.sheaf f (blowUpToBase I) (exceptionalIdeal I) F)) := by
  let : F.IsQuasicoherent := hF
  let : SheafOfModules.IsQuasicoherent (R := structureSheafRing X.toRingedSpace) F :=
    inferInstanceAs (SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) F)
  have hPqc : ((Scheme.Modules.pullback (pullback.fst f (blowUpToBase I))).obj
      F).IsQuasicoherent :=
    @AlgebraicGeometry.SheafOfModules.modulePullback_isQuasicoherent _ _
      (pullback.fst f (blowUpToBase I)).toLRSHom.toShHom F hF
  have hPflat : IsFlatOver
      (pullback.snd f (blowUpToBase I) ∣_ (blowUpToBase I ⁻¹ᵁ U)).toLRSHom.toShHom
      ((Scheme.Modules.pullback
          (pullback.snd f (blowUpToBase I) ⁻¹ᵁ (blowUpToBase I ⁻¹ᵁ U)).ι).obj
        ((Scheme.Modules.pullback (pullback.fst f (blowUpToBase I))).obj F)) := by
    refine @isFlatOver_restrict_of_flatOnPreimage _ _ (pullback.snd f (blowUpToBase I))
      _ hPqc (blowUpToBase I ⁻¹ᵁ U) fun x hx ↦ ?_
    have hpx : f (pullback.fst f (blowUpToBase I) x) ∈ U := by
      have : x ∈ pullback.fst f (blowUpToBase I) ⁻¹ᵁ (f ⁻¹ᵁ U) := by
        rw [preimage_fst_eq_preimage_snd]; exact hx
      simpa using this
    exact modulePullback_isFlatOverAt (IsPullback.of_hasPullback f (blowUpToBase I)) F x
      (isFlatOverAt_of_open_restriction f F U (pullback.fst f (blowUpToBase I) x) hpx hflat)
  exact isFlatOver_restrict_of_isIso_pullback_map (pullback.snd f (blowUpToBase I))
    (DCAG.StrictTransform.π f (blowUpToBase I) (exceptionalIdeal I) F)
    (blowUpToBase I ⁻¹ᵁ U)
    (isIso_pullback_π_strictTransformSheaf_of_disjoint_support f I F U hUI) hPflat

end AlgebraicGeometry

end
