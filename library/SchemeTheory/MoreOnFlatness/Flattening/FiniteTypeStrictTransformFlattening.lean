/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/FiniteTypeStrictTransformFlattening.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.MoreOnFlatness.ExtendingFromOpen.OpenImmersion
public import SchemeTheory.MoreOnFlatness.Flattening.ModuleFlatteningBlowup
public import SchemeTheory.MoreOnFlatness.Flattening.StrictTransformSchemeFlattening

/-!
# Flattening a scheme by a blowup

## Main results

* `AlgebraicGeometry.exists_isAdmissibleBlowup_flat_strictTransform_of_locallyOfFiniteType`: let
  `f : X ⟶ S` be quasi-separated and of finite type over a quasi-compact and quasi-separated scheme,
  and flat and of finite presentation over a quasi-compact open `U` of `S`. After some
  `U`-admissible blowup of `S` the strict transform of `X` is flat.

## References

* [Stacks Project, Tag 0815](https://stacks.math.columbia.edu/tag/0815)
* [Stacks Project, Tag 081R](https://stacks.math.columbia.edu/tag/081R)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The direct image commutes with the restriction to an open. -/
private def pushforwardRestrictIso {X X' : Scheme.{u}} (i : X ⟶ X') (V : X'.Opens)
    (M : X.Modules) :
    (Scheme.Modules.pushforward (i ∣_ V)).obj
        ((Scheme.Modules.restrictFunctor (i ⁻¹ᵁ V).ι).obj M) ≅
      (Scheme.Modules.pullback V.ι).obj ((Scheme.Modules.pushforward i).obj M) :=
  ((DCAG.AlgebraicGeometry.AffinePushforward.restrictPushforwardIso i V).app M).symm ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback V.ι).app _

/-- Let `i : X ⟶ X'` be a closed immersion and `X'` locally of finite presentation over `S`.  If `X`
is locally of finite presentation over an open `U` of `S`, then `i_* 𝒪_X` is of finite presentation
over `U`. -/
private theorem isFinitePresentation_pullback_pushforward_unit_of_isClosedImmersion
    {X X' S : Scheme.{u}} (i : X ⟶ X') (p : X' ⟶ S) [IsClosedImmersion i]
    [LocallyOfFinitePresentation p] (U : S.Opens) [LocallyOfFinitePresentation ((i ≫ p) ∣_ U)] :
    ((Scheme.Modules.pullback (p ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pushforward i).obj
      (SheafOfModules.unit X.ringCatSheaf))).IsFinitePresentation := by
  let OX : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let V : X'.Opens := p ⁻¹ᵁ U
  have hcompU : LocallyOfFinitePresentation ((i ∣_ V) ≫ (p ∣_ U)) := by
    have hloc : LocallyOfFinitePresentation ((i ≫ p) ∣_ U) := inferInstance
    rwa [morphismRestrict_comp] at hloc
  have hiVFP : FinitePresentation (i ∣_ V) :=
    ⟨locallyOfFinitePresentation_of_comp (i ∣_ V) (p ∣_ U), inferInstance, inferInstance⟩
  let OXV := (Scheme.Modules.restrictFunctor (i ⁻¹ᵁ V).ι).obj OX
  have hOXVfp : OXV.IsFinitePresentation :=
    (SheafOfModules.isFinitePresentation (i ⁻¹ᵁ V).toScheme.ringCatSheaf).prop_of_iso
      (Scheme.Modules.restrictUnitIso (i ⁻¹ᵁ V).ι).symm inferInstance
  exact (SheafOfModules.isFinitePresentation V.toScheme.ringCatSheaf).prop_of_iso
    (pushforwardRestrictIso i V OX)
    ((isFinitePresentation_iff_pushforward_isFinitePresentation (i ∣_ V) hiVFP OXV).1 hOXVfp)

/-- Let `i : X ⟶ X'` be a closed immersion over `S`.  If `X` is flat over an open `U` of `S`, then
so is `i_* 𝒪_X`. -/
private theorem isFlatOver_pullback_pushforward_unit_of_isClosedImmersion
    {X X' S : Scheme.{u}} (i : X ⟶ X') (p : X' ⟶ S) [IsClosedImmersion i] (U : S.Opens)
    [Flat ((i ≫ p) ∣_ U)] :
    IsFlatOver (p ∣_ U).toLRSHom.toShHom ((Scheme.Modules.pullback (p ⁻¹ᵁ U).ι).obj
      ((Scheme.Modules.pushforward i).obj (SheafOfModules.unit X.ringCatSheaf))) := by
  let OX : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let V : X'.Opens := p ⁻¹ᵁ U
  let OXV := (Scheme.Modules.restrictFunctor (i ⁻¹ᵁ V).ι).obj OX
  have hres : IsFlatOver ((i ≫ p) ∣_ U).toLRSHom.toShHom
      (SheafOfModules.unit ((i ≫ p) ⁻¹ᵁ U).toScheme.ringCatSheaf) := fun z ↦
    (isFlatOverAt_unit_iff_isFlatAt ((i ≫ p) ∣_ U) z).2 (Flat.stalkMap ((i ≫ p) ∣_ U) z)
  rw [morphismRestrict_comp] at hres
  have hbase : IsFlatOver ((i ∣_ V) ≫ (p ∣_ U)).toLRSHom.toShHom OXV :=
    (isFlatOver_iff_of_moduleIso ((i ∣_ V) ≫ (p ∣_ U)).toLRSHom.toShHom
      (Scheme.Modules.restrictUnitIso (i ⁻¹ᵁ V).ι)).2 hres
  exact (isFlatOver_iff_of_moduleIso (p ∣_ U).toLRSHom.toShHom (pushforwardRestrictIso i V OX)).1
    ((isFlatOver_pushforward_iff (i ∣_ V) (p ∣_ U) OXV).1 hbase)

/-- Let `S` be quasi-compact and quasi-separated, `f : X ⟶ S` of finite type and quasi-separated,
and flat and locally of finite presentation over a quasi-compact open `U` of `S`.  For some ideal of
finite presentation on `S` with support outside `U` the strict transform of `X` is flat over the
blowup. -/
theorem exists_isAdmissibleBlowup_flat_strictTransform_of_locallyOfFiniteType
    {X S : Scheme.{u}} (f : X ⟶ S) [CompactSpace S] [QuasiSeparatedSpace S]
    [LocallyOfFiniteType f] [QuasiCompact f] [QuasiSeparated f]
    (U : S.Opens) (hU : IsCompact (U : Set S))
    [Flat (f ∣_ U)] [LocallyOfFinitePresentation (f ∣_ U)] :
    ∃ I : S.IdealSheafData, FinitePresentation I.subschemeι ∧
      Disjoint (U : Set S) (I.support : Set S) ∧
        DCAG.Blowup.IsAdmissibleBlowup U (blowUpToBase I) ∧
          Flat (strictTransformToBlowUp f I) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  obtain ⟨X', p, i, ⟨_, _, _⟩, _, rfl⟩ := exists_finitePresentation_isClosedImmersion f
  have : CompactSpace X' := QuasiCompact.compactSpace_of_compactSpace p
  let OX : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let F : X'.Modules := (Scheme.Modules.pushforward i).obj OX
  have : F.IsFiniteType := (isFiniteType_iff_pushforward_isFiniteType i OX).1 inferInstance
  obtain ⟨K, hKfp, hKdisj, hKadm, -, hKflat⟩ :=
    exists_isAdmissibleBlowup_isFlatOver_strictTransformSheaf_of_affineCharts p F U hU
      (isFinitePresentation_pullback_pushforward_unit_of_isClosedImmersion i p U)
      (isFlatOver_pullback_pushforward_unit_of_isClosedImmersion i p U)
  refine ⟨K, hKfp, hKdisj, hKadm, ?_⟩
  rw [flat_strictTransformToBlowUp_iff]
  have hdown : IsFlatOver (baseChangeInducedMap i p (blowUpToBase K) ≫
      pullback.snd p (blowUpToBase K)).toLRSHom.toShHom
      (DCAG.StrictTransform.sheaf (i ≫ p) (blowUpToBase K) (exceptionalIdeal K) OX) :=
    (isFlatOver_pushforward_iff (baseChangeInducedMap i p (blowUpToBase K))
      (pullback.snd p (blowUpToBase K))
      (DCAG.StrictTransform.sheaf (i ≫ p) (blowUpToBase K) (exceptionalIdeal K) OX)).2
      ((isFlatOver_iff_of_moduleIso (pullback.snd p (blowUpToBase K)).toLRSHom.toShHom
        (sheafPushforwardIso i p (blowUpToBase K) (exceptionalIdeal K) OX)).2 hKflat)
  rwa [baseChangeInducedMap_snd i p (blowUpToBase K)] at hdown

end AlgebraicGeometry
