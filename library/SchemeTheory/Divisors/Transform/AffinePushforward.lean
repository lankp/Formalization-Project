/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/Transform/AffinePushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.Sites.GlobalSections.ModuleCohomologyComparison
public import Preliminaries.ModulesOnSites.OverFunctorExact
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChangeIso.Reduction
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.Divisors.Quasicoherent
public import SchemeTheory.MorphismsOfSchemes.AffineQcohUnit.Equivalence
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
import Preliminaries.Tags.StacksAttribute

/-!
# Strict transforms and direct images along an affine morphism

Let `b : S' ⟶ S` be a morphism, `E` a quasi-coherent ideal on `S'`, `g : X ⟶ Y` an affine morphism
over `S` and `g' : X ×_S S' ⟶ Y ×_S S'` its base change. For a quasi-coherent `𝒪_X`-module `F`, the
direct image under `g'` of the strict transform of `F` is the strict transform of `g_* F`.

## Main definitions

* `AlgebraicGeometry.baseChangeInducedMap`: the morphism `g'`.
* `AlgebraicGeometry.baseChangePushforwardIso`: the base change isomorphism `pr_Y^* g_* F ≅ g'_*
  pr_X^* F`.
* `AlgebraicGeometry.sheafPushforwardIso`: the isomorphism of the strict transforms.
* `AlgebraicGeometry.strictTransformSheafPushforwardIso`: the same for the blowup of `S` in an ideal
  and its exceptional divisor.

## Main results

* `AlgebraicGeometry.epi_pushforward_map_of_isAffineHom`: direct image along an affine morphism
  preserves epimorphisms of quasi-coherent modules.
* `AlgebraicGeometry.isPullback_baseChangeInducedMap`
* `AlgebraicGeometry.exists_sheafPushforwardIso`

## References

* [Stacks Project, Tag 01SB](https://stacks.math.columbia.edu/tag/01SB)
* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
* [Stacks Project, Tag 080D](https://stacks.math.columbia.edu/tag/080D)
* [Stacks Project, Tag 080G](https://stacks.math.columbia.edu/tag/080G)
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules DCAG.StrictTransform
open DCAG.AlgebraicGeometry.AffineQcohEquivalence DCAG.AlgebraicGeometry.AffineQcohPushforward
open DCAG.AlgebraicGeometry.QcohLimits

universe u

namespace AlgebraicGeometry

/-! ### Right exactness of the direct image along an affine morphism -/

/-- The inclusion of a full subcategory closed under cokernels preserves epimorphisms. -/
private lemma preservesEpimorphisms_ι {C : Type*} [Category* C] [Abelian C]
    (P : ObjectProperty C) [P.IsClosedUnderCokernels] : P.ι.PreservesEpimorphisms where
  preserves {_ _} f hf := by
    have := P.preservesCokernels_ι f
    have hz : IsZero (cokernel f) :=
      CokernelCofork.IsColimit.isZero_of_epi (colimit.isColimit (parallelPair f 0))
    exact Preadditive.epi_of_isZero_cokernel _
      (IsZero.of_iso (P.ι.map_isZero hz) (PreservesCokernel.iso P.ι f).symm)

/-- Restriction of scalars along a morphism of sheaves of rings preserves finite colimits. -/
private lemma preservesFiniteColimits_restrictScalars {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C} {R R' : Sheaf J RingCat.{u}} (α : R ⟶ R') :
    PreservesFiniteColimits (SheafOfModules.restrictScalars.{u} α) := by
  have h : PreservesFiniteColimits
      (SheafOfModules.restrictScalars.{u} α ⋙ SheafOfModules.toSheaf R) := by
    change PreservesFiniteColimits (SheafOfModules.toSheaf.{u} R')
    exact ModuleSheafCohomology.toSheaf_preservesFiniteColimits _ R'
  have h2 : PreservesFiniteColimits (SheafOfModules.toSheaf.{u} R) :=
    ModuleSheafCohomology.toSheaf_preservesFiniteColimits _ R
  exact preservesFiniteColimits_of_reflects_of_preserves
    (SheafOfModules.restrictScalars.{u} α) (SheafOfModules.toSheaf R)

/-- Restriction of scalars along `h.toRingCatSheafHom` is additive. -/
private instance restrictScalars_additive_toRingCatSheafHom {X Y : Scheme.{u}} (h : X ⟶ Y) :
    (SheafOfModules.restrictScalars.{u} h.toRingCatSheafHom).Additive :=
  SheafOfModules.instAdditiveRestrictScalars.{u, u, u, u} h.toRingCatSheafHom

/-- Restriction of scalars along `h.toRingCatSheafHom` preserves finite colimits. -/
private instance restrictScalars_preservesFiniteColimits_toRingCatSheafHom {X Y : Scheme.{u}}
    (h : X ⟶ Y) :
    PreservesFiniteColimits (SheafOfModules.restrictScalars.{u} h.toRingCatSheafHom) :=
  preservesFiniteColimits_restrictScalars _

/-- For an affine morphism `h`, the quasi-coherent `h_* 𝒪_X`-modules are closed under cokernels. -/
private lemma pushforwardQuasicoherent_isClosedUnderCokernels {X Y : Scheme.{u}} (h : X ⟶ Y)
    [IsAffineHom h] :
    (SheafOfModules.isQuasicoherent
      (pushforwardRing h.base X.ringCatSheaf)).IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨φ, c, hc, hA, hB⟩
    have := (affine_isQuasicoherent_restrictScalars_iff h _).mpr hA
    have := (affine_isQuasicoherent_restrictScalars_iff h _).mpr hB
    refine (SheafOfModules.isQuasicoherent (pushforwardRing h.base X.ringCatSheaf)).prop_of_iso
      (IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel φ) hc) ?_
    refine (affine_isQuasicoherent_restrictScalars_iff h (cokernel φ)).mp ?_
    exact (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso
      (PreservesCokernel.iso (SheafOfModules.restrictScalars.{u} h.toRingCatSheafHom) φ).symm
      (DCAG.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_cokernel
        ((SheafOfModules.restrictScalars.{u} h.toRingCatSheafHom).map φ))

/-- Direct image along an affine morphism preserves epimorphisms of quasi-coherent modules. -/
lemma epi_pushforward_map_of_isAffineHom {X Y : Scheme.{u}} (h : X ⟶ Y) [IsAffineHom h]
    {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (φ : M ⟶ N) [Epi φ] :
    Epi ((Scheme.Modules.pushforward h).map φ) := by
  have := pushforwardQuasicoherent_isClosedUnderCokernels h
  have := preservesEpimorphisms_ι
    (SheafOfModules.isQuasicoherent (pushforwardRing h.base X.ringCatSheaf))
  have := DCAG.AlgebraicGeometry.AffineQcohUnit.isEquivalence_affineQuasicoherentPushforward h
  have hpe : (SheafOfModules.restrictScalars.{u} h.toRingCatSheafHom).PreservesEpimorphisms :=
    inferInstance
  let MQ : (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory := ⟨M, inferInstance⟩
  let NQ : (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory := ⟨N, inferInstance⟩
  let φQ : MQ ⟶ NQ := ⟨φ⟩
  have : Epi φQ :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.epi_of_epi_map
      (f := φQ) (inferInstanceAs (Epi φ))
  have e2 : Epi ((SheafOfModules.isQuasicoherent
      (pushforwardRing h.base X.ringCatSheaf)).ι.map
        ((affineQuasicoherentPushforward h).map φQ)) := inferInstance
  exact @Functor.PreservesEpimorphisms.preserves _ _ _ _ _ hpe _ _ _ e2

/-! ### Direct images and sections supported on a subset -/

/-- If a morphism is an isomorphism on the inverse image of an open `V`, then its direct image is an
isomorphism on `V`. -/
lemma isIso_restrictFunctor_map_pushforward_map {X Y : Scheme.{u}} (h : X ⟶ Y)
    (V : Y.Opens) {W : X.Opens} (hW : h ⁻¹ᵁ V = W) {M N : X.Modules} (q : M ⟶ N)
    (hq : IsIso ((restrictFunctor W.ι).map q)) :
    IsIso ((restrictFunctor V.ι).map ((Scheme.Modules.pushforward h).map q)) := by
  subst hW
  have hqV : IsIso ((restrictFunctor (h ⁻¹ᵁ V).ι ⋙
      Scheme.Modules.pushforward (h ∣_ V)).map q) := by
    change IsIso ((Scheme.Modules.pushforward (h ∣_ V)).map
      ((restrictFunctor (h ⁻¹ᵁ V).ι).map q))
    infer_instance
  exact (NatIso.isIso_map_iff
    (DCAG.AlgebraicGeometry.AffinePushforward.restrictPushforwardIso h V) q).mpr hqV

/-- Let `g_*` be fully faithful and let the inclusion of an open `V` of `Y` factor through `g`. Then
`M ⟶ g_* g^* M` is an isomorphism on `V`. -/
lemma isIso_restrictFunctor_map_unit_of_section {X Y : Scheme.{u}} (g : X ⟶ Y)
    [(Scheme.Modules.pushforward g).Full] [(Scheme.Modules.pushforward g).Faithful]
    (V : Y.Opens) (h : V.toScheme ⟶ X) (hh : h ≫ g = V.ι) (M : Y.Modules) :
    IsIso ((restrictFunctor V.ι).map
      ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M)) := by
  have h1 : IsIso (((Scheme.Modules.pullback g) ⋙ Scheme.Modules.pullback h).map
      ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M)) := by
    change IsIso ((Scheme.Modules.pullback h).map ((Scheme.Modules.pullback g).map _))
    infer_instance
  have h2 : IsIso ((Scheme.Modules.pullback V.ι).map
      ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M)) :=
    (NatIso.isIso_map_iff (Scheme.Modules.pullbackComp h g ≪≫ Scheme.Modules.pullbackCongr hh)
      ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M)).mp h1
  exact (NatIso.isIso_map_iff (restrictFunctorIsoPullback V.ι)
    ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M)).mpr h2

/-- If `T` has no nonzero section supported on the inverse image of `Z`, then `h_* T` has none
supported on `Z`. -/
lemma supportedSections_pushforward_eq_zero {X Y : Scheme.{u}} (h : X ⟶ Y) (Z : Set Y)
    {Z' : Set X} (hZ' : h.base ⁻¹' Z = Z') (T : X.Modules)
    (hT : ∀ (W : X.Opens) (t : Γ(T, W)),
      t ∈ (supportedSectionsSubmodule Z' T).toSubmodule.obj (op W) → t = 0)
    (U : Y.Opens) (s : Γ((Scheme.Modules.pushforward h).obj T, U))
    (hs : s ∈ (supportedSectionsSubmodule Z
      ((Scheme.Modules.pushforward h).obj T)).toSubmodule.obj (op U)) :
    s = 0 := by
  subst hZ'
  rw [mem_supportedSectionsSubmodule_iff Z ((Scheme.Modules.pushforward h).obj T) U s] at hs
  refine hT (h ⁻¹ᵁ U) s ((mem_supportedSectionsSubmodule_iff
    (h.base ⁻¹' Z) T (h ⁻¹ᵁ U) s).mpr fun x hx hxZ ↦ ?_)
  obtain ⟨W, hxW, i, j, heq⟩ :=
    ((Scheme.Modules.pushforward h).obj T).presheaf.germ_eq (h.base x) hx hx s 0
      ((hs (h.base x) hx hxZ).trans (map_zero _).symm)
  have hpre : h ⁻¹ᵁ W ≤ h ⁻¹ᵁ U := Scheme.Hom.preimage_mono h i.le
  have hres : T.val.presheaf.map (homOfLE hpre).op s = 0 := by
    have h1 : (Opens.map h.base).map i = homOfLE hpre := Subsingleton.elim _ _
    have h2 : (Opens.map h.base).map j = homOfLE hpre := Subsingleton.elim _ _
    rw [Scheme.Modules.pushforward_obj_presheaf_map, Scheme.Modules.pushforward_obj_presheaf_map,
      h1, h2] at heq
    exact heq.trans (map_zero _)
  refine (TopCat.Presheaf.germ_res_apply T.val.presheaf (homOfLE hpre) x hxW s).symm.trans ?_
  rw [hres, map_zero]

/-! ### The base change of an affine morphism over the base -/

variable {X Y S S' : Scheme.{u}} (g : X ⟶ Y) (f : Y ⟶ S) (b : S' ⟶ S) (E : S'.IdealSheafData)

/-- The morphism `X ×_S S' ⟶ Y ×_S S'` induced by a morphism `g : X ⟶ Y` over `S`. -/
def baseChangeInducedMap : baseChange (g ≫ f) b ⟶ baseChange f b :=
  pullback.lift (pullback.fst (g ≫ f) b ≫ g) (pullback.snd (g ≫ f) b)
    (by rw [Category.assoc, pullback.condition])

/-- The morphism `baseChangeInducedMap g f b` lies over `g`. -/
lemma baseChangeInducedMap_fst :
    baseChangeInducedMap g f b ≫ pullback.fst f b = pullback.fst (g ≫ f) b ≫ g :=
  pullback.lift_fst _ _ _

/-- The morphism `baseChangeInducedMap g f b` lies over `S'`. -/
lemma baseChangeInducedMap_snd :
    baseChangeInducedMap g f b ≫ pullback.snd f b = pullback.snd (g ≫ f) b :=
  pullback.lift_snd _ _ _

/-- The square of `g`, `baseChangeInducedMap g f b` and the projections to `X` and `Y` is cartesian.
-/
lemma isPullback_baseChangeInducedMap :
    IsPullback (pullback.fst (g ≫ f) b) (baseChangeInducedMap g f b) g (pullback.fst f b) := by
  refine IsPullback.flip (IsPullback.of_right ?_ (baseChangeInducedMap_fst g f b)
    (IsPullback.of_hasPullback f b).flip)
  rw [baseChangeInducedMap_snd]
  exact (IsPullback.of_hasPullback (g ≫ f) b).flip

/-- If `g` is affine, then so is `baseChangeInducedMap g f b`. -/
instance isAffineHom_baseChangeInducedMap [IsAffineHom g] :
    IsAffineHom (baseChangeInducedMap g f b) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (isPullback_baseChangeInducedMap g f b)
    inferInstance

/-- The inverse image of the complement of the inverse image of `E` in `Y ×_S S'` is the one in `X
×_S S'`. -/
lemma preimage_exceptionalComplement_baseChangeInducedMap :
    baseChangeInducedMap g f b ⁻¹ᵁ exceptionalComplement f b E =
      exceptionalComplement (g ≫ f) b E := by
  rw [show exceptionalComplement f b E = pullback.snd f b ⁻¹ᵁ E.support.compl from rfl,
    ← Scheme.Hom.comp_preimage, baseChangeInducedMap_snd]

/-- The inverse image of the inverse image of `E` in `Y ×_S S'` is the one in `X ×_S S'`. -/
private lemma preimage_compl_exceptionalComplement_baseChangeInducedMap :
    (baseChangeInducedMap g f b).base ⁻¹' ((exceptionalComplement f b E : Set (baseChange f b)))ᶜ =
      exceptionalPreimage (g ≫ f) b E := by
  rw [Set.preimage_compl,
    show (baseChangeInducedMap g f b).base ⁻¹'
        ((exceptionalComplement f b E : Set (baseChange f b))) =
      ((baseChangeInducedMap g f b ⁻¹ᵁ exceptionalComplement f b E : (baseChange (g ≫ f) b).Opens) :
        Set (baseChange (g ≫ f) b)) from rfl,
    preimage_exceptionalComplement_baseChangeInducedMap g f b E,
    ← exceptionalPreimage_eq_compl (g ≫ f) b E]

/-- The base change isomorphism `pr_Y^* g_* F ≅ g'_* pr_X^* F`, for `g` affine and `F`
quasi-coherent. -/
def baseChangePushforwardIso [IsAffineHom g] (F : X.Modules) [F.IsQuasicoherent] :
    (Scheme.Modules.pullback (pullback.fst f b)).obj ((Scheme.Modules.pushforward g).obj F) ≅
      (Scheme.Modules.pushforward (baseChangeInducedMap g f b)).obj
        ((Scheme.Modules.pullback (pullback.fst (g ≫ f) b)).obj F) :=
  have := DCAG.AlgebraicGeometry.AffineBaseChangeIso.isIso_baseChangeNatTrans_of_isAffineHom
    (isPullback_baseChangeInducedMap g f b) F
  asIso ((DCAG.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans
    (isPullback_baseChangeInducedMap g f b).w).app F)

/-! ### The comparison of the strict transform with the direct image -/

/-- The strict transform of `g_* F` is isomorphic to the direct image of the strict transform of
`F`, compatibly with the quotient maps and the base change isomorphism. -/
lemma exists_sheafPushforwardIso [IsAffineHom g]
    [QuasiCompact (Scheme.Opens.ι E.support.compl)] (F : X.Modules) [F.IsQuasicoherent] :
    ∃ e : sheaf f b E ((Scheme.Modules.pushforward g).obj F) ≅
        (Scheme.Modules.pushforward (baseChangeInducedMap g f b)).obj (sheaf (g ≫ f) b E F),
      π f b E ((Scheme.Modules.pushforward g).obj F) ≫ e.hom =
        (baseChangePushforwardIso g f b F).hom ≫
          (Scheme.Modules.pushforward (baseChangeInducedMap g f b)).map (π (g ≫ f) b E F) := by
  have hepi : Epi ((Scheme.Modules.pushforward (baseChangeInducedMap g f b)).map
      (π (g ≫ f) b E F)) :=
    epi_pushforward_map_of_isAffineHom _ _
  have hres : IsIso ((restrictFunctor (exceptionalComplement f b E).ι).map
      ((Scheme.Modules.pushforward (baseChangeInducedMap g f b)).map (π (g ≫ f) b E F))) :=
    isIso_restrictFunctor_map_pushforward_map _ _
      (preimage_exceptionalComplement_baseChangeInducedMap g f b E) _
      (isIso_restrictFunctor_map_π (g ≫ f) b E F)
  have hiso : IsIso ((restrictFunctor (exceptionalComplement f b E).ι).map
      ((baseChangePushforwardIso g f b F).hom ≫
        (Scheme.Modules.pushforward (baseChangeInducedMap g f b)).map (π (g ≫ f) b E F))) := by
    rw [Functor.map_comp]
    infer_instance
  have hmono : Mono ((restrictAdjunction (exceptionalComplement f b E).ι).unit.app
      ((Scheme.Modules.pushforward (baseChangeInducedMap g f b)).obj (sheaf (g ≫ f) b E F))) :=
    mono_unit_app_of_supportedSections_eq_zero _ _ fun U s hs ↦
      supportedSections_pushforward_eq_zero _ _
        (preimage_compl_exceptionalComplement_baseChangeInducedMap g f b E) _
        (supportedSections_sheaf_eq_zero (g ≫ f) b E F) U s hs
  exact exists_iso f b E ((Scheme.Modules.pushforward g).obj F) _

/-- The direct image along `g'` of the strict transform of `F` is isomorphic to the strict transform
of `g_* F`. -/
def sheafPushforwardIso [IsAffineHom g] [QuasiCompact (Scheme.Opens.ι E.support.compl)]
    (F : X.Modules) [F.IsQuasicoherent] :
    (Scheme.Modules.pushforward (baseChangeInducedMap g f b)).obj (sheaf (g ≫ f) b E F) ≅
      sheaf f b E ((Scheme.Modules.pushforward g).obj F) :=
  (exists_sheafPushforwardIso g f b E F).choose.symm

/-- Let `S'` be the blowup of `S` in a quasi-coherent ideal, `g : X ⟶ Y` an affine morphism over `S`
with base change `g' : X ×_S S' ⟶ Y ×_S S'`, and `F` a quasi-coherent `𝒪_X`-module. The direct image
along `g'` of the strict transform of `F` is isomorphic to the strict transform of `g_* F`. -/
@[stacks 080G]
def strictTransformSheafPushforwardIso {X Y S : Scheme.{u}}
    (g : X ⟶ Y) (f : Y ⟶ S) (I : S.IdealSheafData)
    (F : X.Modules) [IsAffineHom g] [F.IsQuasicoherent] :
    let g' : DCAG.StrictTransform.baseChange (g ≫ f) (blowUpToBase I) ⟶
        DCAG.StrictTransform.baseChange f (blowUpToBase I) :=
      pullback.lift
        (pullback.fst (g ≫ f) (blowUpToBase I) ≫ g)
        (pullback.snd (g ≫ f) (blowUpToBase I))
        (by rw [Category.assoc]; exact pullback.condition)
    (Scheme.Modules.pushforward g').obj
        (DCAG.StrictTransform.sheaf (g ≫ f) (blowUpToBase I) (exceptionalIdeal I) F) ≅
      DCAG.StrictTransform.sheaf f (blowUpToBase I) (exceptionalIdeal I)
        ((Scheme.Modules.pushforward g).obj F) :=
  sheafPushforwardIso g f (blowUpToBase I) (exceptionalIdeal I) F

end AlgebraicGeometry

end
