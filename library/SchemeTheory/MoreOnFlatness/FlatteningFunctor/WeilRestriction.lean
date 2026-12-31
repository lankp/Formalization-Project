/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/FlatteningFunctor/WeilRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.CommutativeAlgebra.Noetherian.ULift
public import Preliminaries.SheavesOnSpaces.ModulePullbackPseudofunctor.Basic
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionCoherentImage.Basic
public import SchemeTheory.CohomologyOfSchemes.IdealPowerSmul.Splitting
public import SchemeTheory.Divisors.FinitePresentationWitness.Basic
public import SchemeTheory.Divisors.Reflexive.DualMap
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.LimitsOfSchemes.AffineNoetherianApproximation
public import SchemeTheory.LimitsOfSchemes.FiniteTypeApproximation.MapToFiniteType
public import SchemeTheory.MoreOnFlatness.FlatteningFunctor.EtaleLocalRepresentability
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.ClosedImmersion
public import SchemeTheory.Schemes.Immersion.BaseChange

/-!
# The Weil restriction of a closed subscheme

Let `f : X ⟶ S` be a morphism of schemes and `i : Y ⟶ X` a closed subscheme.  The Weil
restriction `f_* Y` is the functor of the schemes `T` over `S` with `Y_T = X_T`.

## Main definitions

* `DCAG.Flatness.weilRestrictionFunctor`: the Weil restriction.
* `DCAG.Flatness.WeilRestriction.situation`: the module map `𝒪_X ⟶ i_* 𝒪_Y`.

## Main results

* `DCAG.Flatness.WeilRestriction.isIsomorphismAfterBaseChange_iff_isIso_closedSubschemeBaseChange`:
  the morphism `Y_T ⟶ X_T` is an isomorphism if and only if the base change of `𝒪_X ⟶ i_* 𝒪_Y` to
  `T` is.
* `DCAG.Flatness.exists_closedImmersion_representableBy_weilRestrictionFunctor`: if `f` is flat,
  pure and of finite presentation, then the Weil restriction is represented by a closed subscheme of
  `S`.

## References

* [Stacks Project, Tag 01HQ](https://stacks.math.columbia.edu/tag/01HQ)
* [Stacks Project, Tag 01JU](https://stacks.math.columbia.edu/tag/01JU)
* [Stacks Project, Tag 05PF](https://stacks.math.columbia.edu/tag/05PF)
* [Stacks Project, Tag 07AI](https://stacks.math.columbia.edu/tag/07AI)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.Flatness.WeilRestriction

variable {Y X S : Scheme.{u}}

/-- The base change `Y_T ⟶ X_T` of `i : Y ⟶ X` to a scheme `T` over `S`.  See also [SGA, 1 I 5.5].
-/
abbrev closedSubschemeBaseChange (i : Y ⟶ X) (f : X ⟶ S) (T : Over S) :
    pullback (i ≫ f) T.hom ⟶ pullback f T.hom :=
  ((Over.pullback T.hom).map (Over.homMk i (by simp) : Over.mk (i ≫ f) ⟶ Over.mk f)).left

/-- The homomorphism `𝒪_X ⟶ i_* 𝒪_Y`.  Its type is given in `X.Modules`, where inverse images are
defined. -/
abbrev structureQuotientMap (i : Y ⟶ X) :
    (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶
      (Scheme.Modules.pushforward i).obj (SheafOfModules.unit Y.ringCatSheaf) :=
  SheafOfModules.unitToPushforwardObjUnit (structureSheafHom i.toLRSHom.toShHom)

/-- For a closed immersion `i` the homomorphism `𝒪_X ⟶ i_* 𝒪_Y` is an epimorphism. -/
instance epi_structureQuotientMap (i : Y ⟶ X) [IsClosedImmersion i] :
    Epi (structureQuotientMap i) :=
  have hclosed : DCAG.ClosedImmersion.IsClosedImmersion i.toLRSHom.toShHom :=
    ((DCAG.AlgebraicGeometry.ClosedImmersionTFAE.closedImmersion_tfae i).out 1 6).mp
      (show AlgebraicGeometry.IsClosedImmersion i from inferInstance)
  hclosed.structureSheafMap_epi

/-- The module map `𝒪_X ⟶ i_* 𝒪_Y` over `S`. -/
def situation (i : Y ⟶ X) (f : X ⟶ S) [IsClosedImmersion i] :
    ModuleMapBaseChangeSituation.{u} where
  S := S
  X := X
  f := f
  F := SheafOfModules.unit X.ringCatSheaf
  G := (Scheme.Modules.pushforward i).obj (SheafOfModules.unit Y.ringCatSheaf)
  hom := structureQuotientMap i
  isQuasicoherentF := DCAG.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit X
  isQuasicoherentG :=
    AlgebraicGeometry.ClosedImmersionCoherentImage.isQuasicoherent_pushforward_unit i

/-- The base of `situation i f` is `S`. -/
@[simp]
theorem situation_S (i : Y ⟶ X) (f : X ⟶ S) [IsClosedImmersion i] : (situation i f).S = S := rfl

/-- The structure morphism of `situation i f` is `f`. -/
@[simp]
theorem situation_f (i : Y ⟶ X) (f : X ⟶ S) [IsClosedImmersion i] : (situation i f).f = f := rfl

/-- Let `u` be an epimorphism in an abelian category and `F` a functor that preserves zero morphisms
and the cokernel of `ker u`.  Then `F u` is an isomorphism if and only if `F` maps `ker u` to zero.
-/
theorem isIso_map_iff_map_kernelι_eq_zero {C D : Type*} [Category C] [Category D] [Abelian C]
    [HasZeroMorphisms D] {A B : C} (u : A ⟶ B) [Epi u] (F : C ⥤ D) (hF : F.PreservesZeroMorphisms)
    (hu : PreservesColimit (parallelPair (kernel.ι u) 0) F) :
    IsIso (F.map u) ↔ F.map (kernel.ι u) = 0 := by
  refine ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
  · rw [← cancel_mono (F.map u), ← F.map_comp, kernel.condition, F.map_zero, zero_comp]
  · have : PreservesColimit
        (parallelPair (KernelFork.ofι (kernel.ι u) (kernel.condition u)).ι 0) F :=
      hu
    exact CokernelCofork.IsColimit.isIso_π _ (CokernelCofork.mapIsColimit _
      (Abelian.epiIsCokernelOfKernel (KernelFork.ofι (kernel.ι u) (kernel.condition u))
        (kernelIsKernel u)) F) h

/-- The ideal sheaf of a closed immersion `i` is zero if and only if `i` is an isomorphism. -/
theorem kernelι_structureSheafHom_eq_zero_iff_isIso (i : Y ⟶ X) [IsClosedImmersion i] :
    kernel.ι (structureQuotientMap i) = 0 ↔ IsIso i := by
  refine ⟨fun hk ↦ ?_, fun hi ↦ ?_⟩
  · have hmono : Mono (structureQuotientMap i) :=
      CategoryTheory.Abelian.mono_of_kernel_ι_eq_zero _ hk
    have hiso : IsIso (structureQuotientMap i) := isIso_of_mono_of_epi _
    refine IsClosedImmersion.isIso_iff_ker_eq_bot.mpr (Scheme.IdealSheafData.ext ?_)
    funext U
    rw [Scheme.Hom.ker_apply]
    change RingHom.ker (CommRingCat.Hom.hom (i.app U)) = ⊥
    rw [← RingHom.injective_iff_ker_eq_bot]
    intro a b hab
    exact ((ConcreteCategory.isIso_iff_bijective (Scheme.Modules.Hom.app
      (structureQuotientMap i) U)).mp ((Scheme.Modules.Hom.isIso_iff_isIso_app.mp hiso) U)).1 hab
  · have hiso : IsIso (structureQuotientMap i) := by
      refine Scheme.Modules.Hom.isIso_iff_isIso_app.2 fun U ↦ ?_
      have hiapp : Function.Bijective (CommRingCat.Hom.hom (i.app U)) :=
        (ConcreteCategory.isIso_iff_bijective (i.app U)).mp inferInstance
      refine (ConcreteCategory.isIso_iff_bijective
        (Scheme.Modules.Hom.app (structureQuotientMap i) U)).mpr
          ⟨fun _ _ hab ↦ hiapp.1 hab, fun b ↦ ?_⟩
      change Γ(Y, i ⁻¹ᵁ U) at b
      exact hiapp.2 b
    have hmono : Mono (structureQuotientMap i) := IsIso.mono_of_iso _
    exact (isZero_kernel_of_mono (structureQuotientMap i)).eq_of_src _ _

section Bridge

variable (i : Y ⟶ X) (f : X ⟶ S) [IsClosedImmersion i] (T : Over S)

/-- The base change of `𝒪_X ⟶ i_* 𝒪_Y` to `T` is an isomorphism if and only if the inverse image of
the inclusion of the ideal sheaf of `Y` is zero. -/
theorem isIsomorphismAfterBaseChange_iff_map_kernelι_eq_zero :
    (situation i f).IsIsomorphismAfterBaseChange T ↔
      (Scheme.Modules.pullback (pullback.fst f T.hom)).map
        (kernel.ι (structureQuotientMap i)) = 0 := by
  have h : PreservesColimitsOfSize.{0, 0} (Scheme.Modules.pullback (pullback.fst f T.hom)) :=
    (Scheme.Modules.pullbackPushforwardAdjunction
      (pullback.fst f T.hom)).leftAdjoint_preservesColimits
  have : PreservesColimit (parallelPair (kernel.ι (structureQuotientMap i)) 0)
      (Scheme.Modules.pullback (pullback.fst f T.hom)) :=
    h.preservesColimitsOfShape.preservesColimit
  have hzero : (Scheme.Modules.pullback (pullback.fst f T.hom)).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_additive _
  exact isIso_map_iff_map_kernelι_eq_zero (structureQuotientMap i)
    (Scheme.Modules.pullback (pullback.fst f T.hom)) hzero this

omit [IsClosedImmersion i] in
/-- The inverse image of the inclusion of the ideal sheaf `I` of `Y` under `g : X_T ⟶ X` is zero if
and only if the homomorphism `g^* I ⟶ 𝒪_{X_T}` is. -/
theorem map_kernelι_eq_zero_iff_pullbackIdealMap_eq_zero :
    (Scheme.Modules.pullback (pullback.fst f T.hom)).map
        (kernel.ι (structureQuotientMap i)) = 0 ↔
      DCAG.ClosedImmersion.pullbackIdealMap (pullback.fst f T.hom).toLRSHom
        (DCAG.ClosedImmersion.idealSheaf i.toLRSHom.toShHom) (kernel.ι _) = 0 := by
  have hadjr : (SheafOfModules.pushforward
      (structureSheafHom (pullback.fst f T.hom).toLRSHom.toShHom)).IsRightAdjoint :=
    modulePushforward_isRightAdjoint _
  have hfinal : (RingedSpaceModuleAdjunction.opensMap
      (pullback.fst f T.hom).toLRSHom.toShHom).Final :=
    CategoryTheory.final_of_representablyFlat _
  have hmul : (Scheme.Modules.pullback (pullback.fst f T.hom)).map
        (kernel.ι (structureQuotientMap i)) ≫
      SheafOfModules.pullbackObjUnitToUnit
        (structureSheafHom (pullback.fst f T.hom).toLRSHom.toShHom) =
      DCAG.ClosedImmersion.pullbackIdealMap (pullback.fst f T.hom).toLRSHom
        (DCAG.ClosedImmersion.idealSheaf i.toLRSHom.toShHom) (kernel.ι _) := rfl
  exact ⟨fun h ↦ hmul.symm.trans ((congrArg (· ≫ SheafOfModules.pullbackObjUnitToUnit
      (structureSheafHom (pullback.fst f T.hom).toLRSHom.toShHom)) h).trans zero_comp),
    fun h ↦ (cancel_mono (SheafOfModules.pullbackObjUnitToUnit
      (structureSheafHom (pullback.fst f T.hom).toLRSHom.toShHom))).1
      (hmul.trans (h.trans zero_comp.symm))⟩

/-- A morphism in an abelian category is zero if and only if the inclusion of its image is. -/
theorem abelianImageι_eq_zero_iff {A : Type*} [Category A] [Abelian A] {M N : A} (m : M ⟶ N) :
    Abelian.image.ι m = 0 ↔ m = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← Abelian.image.fac m, h, comp_zero]
  · refine (cancel_epi (Abelian.factorThruImage m)).1 ?_
    rw [Abelian.image.fac m, h, comp_zero]

/-- The inverse image ideal on `X_T` of the ideal sheaf of `Y` is zero if and only if the ideal
sheaf of `Y ×_X X_T` is. -/
theorem pullbackIdealInclusion_eq_zero_iff_kernelι_eq_zero :
    DCAG.ClosedImmersion.pullbackIdealInclusion (pullback.fst f T.hom).toLRSHom
        (DCAG.ClosedImmersion.idealSheaf i.toLRSHom.toShHom) (kernel.ι _) = 0 ↔
      kernel.ι (structureQuotientMap (pullback.snd i (pullback.fst f T.hom))) = 0 := by
  obtain ⟨e, he, -⟩ := DCAG.ClosedImmersion.existsUnique_idealSheaf_pullbackSnd_iso_pullbackIdeal
    i (pullback.fst f T.hom) (DCAG.ClosedImmersion.idealSheaf i.toLRSHom.toShHom)
    (kernel.ι _) (Iso.refl _) rfl
  exact ⟨fun h ↦ he.symm.trans ((congrArg (e.hom ≫ ·) h).trans comp_zero),
    fun h ↦ (cancel_epi e.hom).1 (he.trans (h.trans comp_zero.symm))⟩

omit [IsClosedImmersion i] in
/-- The morphism `Y_T ⟶ X_T` is an isomorphism if and only if the projection `Y ×_X X_T ⟶ X_T` is.
-/
theorem isIso_closedSubschemeBaseChange_iff_isIso_pullbackSnd :
    IsIso (closedSubschemeBaseChange i f T) ↔ IsIso (pullback.snd i (pullback.fst f T.hom)) := by
  have hp : closedSubschemeBaseChange i f T =
      (pullbackRightPullbackFstIso f T.hom i).inv ≫
        pullback.snd i (pullback.fst f T.hom) := by
    refine pullback.hom_ext ?_ ?_ <;>
      simp [closedSubschemeBaseChange, Over.pullback,
        pullbackRightPullbackFstIso_inv_snd_fst, pullbackRightPullbackFstIso_inv_snd_snd]
  rw [hp, isIso_comp_left_iff]

/-- The base change of `𝒪_X ⟶ i_* 𝒪_Y` to `T` is an isomorphism if and only if `Y_T ⟶ X_T` is. -/
theorem isIsomorphismAfterBaseChange_iff_isIso_closedSubschemeBaseChange :
    (situation i f).IsIsomorphismAfterBaseChange T ↔ IsIso (closedSubschemeBaseChange i f T) := by
  rw [isIsomorphismAfterBaseChange_iff_map_kernelι_eq_zero i f T,
    map_kernelι_eq_zero_iff_pullbackIdealMap_eq_zero i f T,
    ← abelianImageι_eq_zero_iff (DCAG.ClosedImmersion.pullbackIdealMap
      (pullback.fst f T.hom).toLRSHom
      (DCAG.ClosedImmersion.idealSheaf i.toLRSHom.toShHom) (kernel.ι _)),
    show Abelian.image.ι (DCAG.ClosedImmersion.pullbackIdealMap
          (pullback.fst f T.hom).toLRSHom
          (DCAG.ClosedImmersion.idealSheaf i.toLRSHom.toShHom) (kernel.ι _)) =
        DCAG.ClosedImmersion.pullbackIdealInclusion (pullback.fst f T.hom).toLRSHom
          (DCAG.ClosedImmersion.idealSheaf i.toLRSHom.toShHom) (kernel.ι _) from rfl,
    pullbackIdealInclusion_eq_zero_iff_kernelι_eq_zero i f T,
    kernelι_structureSheafHom_eq_zero_iff_isIso (pullback.snd i (pullback.fst f T.hom)),
    isIso_closedSubschemeBaseChange_iff_isIso_pullbackSnd i f T]

end Bridge

/-- The structure sheaf of a scheme flat over `S` is flat over `S`. -/
theorem isFlatOver_structureSheafUnit (f : X ⟶ S) [Flat f] :
    AlgebraicGeometry.IsFlatOver f.toLRSHom.toShHom (SheafOfModules.unit X.ringCatSheaf) :=
  fun x ↦ (AlgebraicGeometry.MorphismOfGerms.flat_stalkMap_iff_isFlatOverAt_unit f x).1
    (Flat.stalkMap f x)

end DCAG.Flatness.WeilRestriction

namespace DCAG.Flatness

variable {Y X S : Scheme.{u}}

open DCAG.Flatness.WeilRestriction

/-- The Weil restriction of a closed subscheme `Y` of a scheme `X` over `S`: the functor on schemes
over `S` with one section over `T` if `Y_T ⟶ X_T` is an isomorphism, and none otherwise. -/
def weilRestrictionFunctor (i : Y ⟶ X) (f : X ⟶ S) [IsClosedImmersion i] :
    (Over S)ᵒᵖ ⥤ Type where
  obj T := PLift (IsIso (closedSubschemeBaseChange i f T.unop))
  map g := ↾fun h ↦ ⟨(isIsomorphismAfterBaseChange_iff_isIso_closedSubschemeBaseChange i f _).1
    ((situation i f).isIsomorphismAfterBaseChange_of_hom g.unop
      ((isIsomorphismAfterBaseChange_iff_isIso_closedSubschemeBaseChange i f _).2 h.down))⟩
  map_id T := by ext h; exact Subsingleton.elim _ _
  map_comp g h := by ext x; exact Subsingleton.elim _ _

/-- The Weil restriction has at most one section over each scheme. -/
instance subsingleton_weilRestrictionFunctor_obj (i : Y ⟶ X) (f : X ⟶ S) [IsClosedImmersion i]
    (T : (Over S)ᵒᵖ) : Subsingleton ((weilRestrictionFunctor i f).obj T) :=
  inferInstanceAs (Subsingleton (PLift (IsIso (closedSubschemeBaseChange i f T.unop))))

/-- The isomorphism functor of `𝒪_X ⟶ i_* 𝒪_Y` has at most one section over each scheme. -/
instance subsingleton_situation_isomorphismFunctor_obj (i : Y ⟶ X) (f : X ⟶ S)
    [IsClosedImmersion i] (T : (Over S)ᵒᵖ) :
    Subsingleton ((situation i f).isomorphismFunctor.obj T) :=
  inferInstanceAs
    (Subsingleton (PLift ((situation i f).IsIsomorphismAfterBaseChange T.unop)))

/-- The Weil restriction is the isomorphism functor of `𝒪_X ⟶ i_* 𝒪_Y`. -/
def weilRestrictionFunctorIsoIsomorphismFunctor (i : Y ⟶ X) (f : X ⟶ S) [IsClosedImmersion i] :
    weilRestrictionFunctor i f ≅ (situation i f).isomorphismFunctor :=
  NatIso.ofComponents
    (fun T ↦ Equiv.toIso
      { toFun := fun h ↦
          ⟨(isIsomorphismAfterBaseChange_iff_isIso_closedSubschemeBaseChange i f _).2 h.down⟩
        invFun := fun h ↦
          ⟨(isIsomorphismAfterBaseChange_iff_isIso_closedSubschemeBaseChange i f _).1 h.down⟩
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun _ ↦ Subsingleton.elim _ _ })
    fun _ ↦ by ext x; exact Subsingleton.elim _ _

/-- A scheme representing the isomorphism functor of `𝒪_X ⟶ i_* 𝒪_Y` represents the Weil
restriction. -/
def representableByWeilRestrictionFunctor {i : Y ⟶ X} {f : X ⟶ S} [IsClosedImmersion i]
    {W : Over S} (e : (situation i f).isomorphismFunctor.RepresentableBy W) :
    (weilRestrictionFunctor i f).RepresentableBy W where
  homEquiv {T} := e.homEquiv.trans
    ((weilRestrictionFunctorIsoIsomorphismFunctor i f).app (op T)).toEquiv.symm
  homEquiv_comp _ _ := Subsingleton.elim _ _

/-- Let `f : X ⟶ S` be flat, pure and of finite presentation.  The Weil restriction of a closed
subscheme of `X` is represented by a closed subscheme of `S`. -/
@[stacks 07AI "representability by a closed immersion"]
theorem exists_closedImmersion_representableBy_weilRestrictionFunctor
    (i : Y ⟶ X) (f : X ⟶ S) [IsClosedImmersion i]
    [LocallyOfFinitePresentation f] [QuasiCompact f] [QuasiSeparated f] [Flat f]
    (hpure : AlgebraicGeometry.IsSchemePureRelative f) :
    ∃ W : Over S, IsClosedImmersion W.hom ∧
      Nonempty ((weilRestrictionFunctor i f).RepresentableBy W) := by
  have hlfp : LocallyOfFinitePresentation (situation i f).f :=
    inferInstanceAs (LocallyOfFinitePresentation f)
  have hlft : LocallyOfFiniteType (situation i f).f := inferInstanceAs (LocallyOfFiniteType f)
  have hqcf : QuasiCompact (situation i f).f := inferInstanceAs (QuasiCompact f)
  have hqsf : QuasiSeparated (situation i f).f := inferInstanceAs (QuasiSeparated f)
  have hft : (situation i f).F.IsFiniteType := AlgebraicGeometry.structureSheaf_isFiniteType X
  have hqc : (situation i f).F.IsQuasicoherent :=
    DCAG.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit X
  have hfp : (situation i f).F.IsFinitePresentation :=
    inferInstanceAs (SheafOfModules.unit X.ringCatSheaf).IsFinitePresentation
  have hepi : Epi (situation i f).hom := epi_structureQuotientMap i
  obtain ⟨W, hW, hrep⟩ :=
    exists_closedImmersion_representableBy_isomorphismFunctor (situation i f)
      (isFlatOver_structureSheafUnit f) hpure
  exact ⟨W, hW, hrep.map representableByWeilRestrictionFunctor⟩

end DCAG.Flatness
