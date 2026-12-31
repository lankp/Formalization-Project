/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/AdmissibleExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import Preliminaries.ModulesOnSites.Sheaf.EpiOver
public import Preliminaries.ModulesOnSites.Sheaf.PowerPresentationSequences
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.PushforwardAlgStruct
public import Preliminaries.SheavesOnSpaces.ModulePullbackPseudofunctor.Basic
public import SchemeTheory.Divisors.AdmissibleDominating
public import SchemeTheory.MorphismsOfSchemes.ConormalAffineCotangent.Sections
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.ClosedImmersion
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeSubobjectExtension
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.Schemes.Immersion.ClosedSubspaceScheme
import Preliminaries.Tags.EgaSgaAttribute
import Preliminaries.Tags.StacksAttribute

/-!
# Extension of an admissible blowup from an open

Let `X` be a quasi-compact and quasi-separated scheme with quasi-compact opens `U` and `V`. Every `U
∩ V`-admissible blowup of `V` is the restriction of a `U`-admissible blowup of `X`.

## Main results

* `DCAG.Blowup.exists_idealSheafData_comap_eq`: the extension of the center.
* `DCAG.Blowup.exists_admissibleBlowup_isPullback`: the extension of the blowup.

## References

* [Stacks Project, Tag 080M](https://stacks.math.columbia.edu/tag/080M)
* [Stacks Project, Tag 080K](https://stacks.math.columbia.edu/tag/080K)
* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
* [Stacks Project, Tag 0805](https://stacks.math.columbia.edu/tag/0805)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits RingedSpaceModuleAdjunction
open DCAG.Conormal.AffineCotangent.Sections

universe u

namespace DCAG.Blowup

/-- The ideals of an ideal sheaf over equal affine opens correspond. -/
private lemma ideal_comap_presheaf_map_eqToHom {X : Scheme.{u}} (I : X.IdealSheafData)
    (A B : X.affineOpens) (h : (A : X.Opens) = (B : X.Opens)) :
    Ideal.comap (X.presheaf.map (eqToHom h).op).hom (I.ideal A) = I.ideal B := by
  obtain rfl : A = B := Subtype.ext h
  simp

/-- The direct image of an ideal sheaf along a quasi-compact open immersion restricts to the ideal
sheaf. -/
private lemma comap_map_of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] [QuasiCompact f] (I : X.IdealSheafData) :
    (I.map f).comap f = I := by
  refine Scheme.IdealSheafData.ext (funext fun U ↦ ?_)
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  have hpre : IsAffineOpen (f ⁻¹ᵁ (f ''ᵁ (U : X.Opens))) := by
    rw [f.preimage_image_eq]; exact U.2
  have hcomp : (CommRingCat.Hom.hom (f.app (f ''ᵁ (U : X.Opens)))).comp
        (CommRingCat.Hom.hom (f.appIso U).inv) =
      (X.presheaf.map (eqToHom (f.preimage_image_eq U)).op).hom := by
    rw [← CommRingCat.hom_comp]
    exact congrArg CommRingCat.Hom.hom (Scheme.Hom.appIso_inv_app f U)
  rw [Scheme.IdealSheafData.ideal_map I f
    ⟨f ''ᵁ (U : X.Opens), U.2.image_of_isOpenImmersion f⟩ hpre, Ideal.comap_comap, hcomp,
    ideal_comap_presheaf_map_eqToHom I ⟨_, hpre⟩ U (f.preimage_image_eq U)]

/-- If the support of an ideal sheaf on `V` does not meet `U`, then it is closed in `U ∪ V`. -/
private lemma isClosed_range_subschemeι_homOfLE {X : Scheme.{u}} (U V : X.Opens)
    (I : V.toScheme.IdealSheafData)
    (h : Disjoint (V.ι ⁻¹ᵁ U : Set V) (I.support : Set V)) :
    IsClosed (Set.range ((I.subschemeι ≫ X.homOfLE (le_sup_right : V ≤ U ⊔ V)).base)) := by
  have hj (v : V) : (X.homOfLE (le_sup_right : V ≤ U ⊔ V) v).1 = v.1 := by
    simp [Scheme.homOfLE_apply]
  have hrange : Set.range ((I.subschemeι ≫ X.homOfLE (le_sup_right : V ≤ U ⊔ V)).base) =
      X.homOfLE (le_sup_right : V ≤ U ⊔ V) '' (I.support : Set V) := by
    simp [Set.range_comp, I.range_subschemeι]
  have hcompl : (X.homOfLE (le_sup_right : V ≤ U ⊔ V) '' (I.support : Set V))ᶜ =
      ((U ⊔ V : X.Opens).ι ⁻¹ᵁ U : Set (U ⊔ V : X.Opens)) ∪
        X.homOfLE (le_sup_right : V ≤ U ⊔ V) '' (I.support : Set V)ᶜ := by
    ext x
    refine ⟨fun hx ↦ ?_, ?_⟩
    · rcases (show x.1 ∈ (U : Set X) ∪ (V : Set X) from x.2) with hU | hV
      · exact Or.inl hU
      · exact Or.inr ⟨⟨x.1, hV⟩, fun hz ↦ hx ⟨_, hz, Subtype.ext (hj _)⟩, Subtype.ext (hj _)⟩
    · rintro (hU | ⟨z, hz, rfl⟩) ⟨t, ht, htx⟩
      · exact Set.disjoint_left.mp h (show t.1 ∈ U from hj t ▸ htx ▸ hU) ht
      · exact hz ((X.homOfLE (le_sup_right : V ≤ U ⊔ V)).isOpenEmbedding.injective htx ▸ ht)
  rw [hrange, ← isOpen_compl_iff, hcompl]
  exact ((U ⊔ V : X.Opens).ι ⁻¹ᵁ U).2.union
    ((X.homOfLE (le_sup_right : V ≤ U ⊔ V)).isOpenEmbedding.isOpenMap _
      I.support.isClosed.isOpen_compl)

/-- Equal morphisms of modules have equal values on sections. -/
private lemma val_app_apply_congr {X : Scheme.{u}} {M N : X.Modules} {f g : M ⟶ N} (h : f = g)
    (Q : X.Opens) (x) : f.val.app (.op Q) x = g.val.app (.op Q) x := by
  rw [h]

/-- Let `i` be a closed immersion to `X` and `k` one to an open `W`. If the ideal sheaf of `i`
restricts to that of `k`, compatibly with the inclusions in the structure sheaves, then the ideal of
`i` restricts to that of `k`. -/
private lemma ker_comap_eq_of_idealSheaf_iso {X : Scheme.{u}} (W : X.Opens)
    {Z Z' : Scheme.{u}} (i : Z ⟶ X) (k : Z' ⟶ W.toScheme) [QuasiCompact i] [QuasiCompact k]
    (E : (Scheme.Modules.restrictFunctor W.ι).obj
        (DCAG.ClosedImmersion.idealSheaf i.toLRSHom.toShHom) ≅
      (DCAG.ClosedImmersion.idealSheaf k.toLRSHom.toShHom : W.toScheme.Modules))
    (hE : (Scheme.Modules.restrictFunctor W.ι).map (kernel.ι
        (SheafOfModules.unitToPushforwardObjUnit (structureSheafHom i.toLRSHom.toShHom))) =
      E.hom ≫ kernel.ι (SheafOfModules.unitToPushforwardObjUnit
        (structureSheafHom k.toLRSHom.toShHom)) ≫ (Scheme.Modules.restrictUnitIso W.ι).inv) :
    i.ker.comap W.ι = k.ker := by
  have h (Q : W.toScheme.Opens) (x) :
      (kernel.ι (SheafOfModules.unitToPushforwardObjUnit
          (structureSheafHom k.toLRSHom.toShHom))).val.app (.op Q) (E.hom.val.app (.op Q) x) =
        (W.ι.appIso Q).hom ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit
          (structureSheafHom i.toLRSHom.toShHom))).val.app (.op (W.ι ''ᵁ Q)) x) :=
    ((W.ι.appIso Q).inv_hom_id_apply _).symm.trans
      (congrArg _ (val_app_apply_congr hE Q x).symm)
  refine Scheme.IdealSheafData.ext (funext fun Q ↦ Ideal.ext fun r ↦ ?_)
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Ideal.mem_comap,
    ← exists_idealSheaf_section_iff_mem_ker_ideal i (W.ι ''ᵁ Q.1)
      (Q.2.image_of_isOpenImmersion W.ι),
    ← exists_idealSheaf_section_iff_mem_ker_ideal k Q.1 Q.2]
  have hr : (W.ι.appIso Q.1).hom ((W.ι.appIso Q.1).inv.hom r) = r := by
    rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨E.hom.val.app (.op Q.1) x, ?_⟩,
    fun ⟨y, hy⟩ ↦ ⟨E.inv.val.app (.op Q.1) y, ?_⟩⟩
  · exact (h Q.1 x).trans ((congrArg _ hx).trans hr)
  · refine (ConcreteCategory.bijective_of_isIso (W.ι.appIso Q.1).hom).1 ?_
    refine (h Q.1 _).symm.trans ((congrArg _ (val_app_apply_congr E.inv_hom_id Q.1 y)).trans ?_)
    exact hy.trans hr.symm

/-- Let `W` be a quasi-compact open of `X` and `M` a quasi-coherent submodule of finite type of the
restriction of `F` to `W`. Then `M` is the restriction of a quasi-coherent submodule of finite type
of `F`. -/
@[ega "I 9.4.3" "special case", ega "I 9.4.7" "more general", sga "6 0 2.11" "more general"]
private theorem exists_module_extension {X : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] (F : X.Modules) (hF : F.IsQuasicoherent) (W : X.Opens)
    (hW : IsCompact (W : Set X)) (M : W.toScheme.Modules) (hMqc : M.IsQuasicoherent)
    (hMft : M.IsFiniteType) (m : M ⟶ F.restrict W.ι) (hm : Mono m) :
    ∃ (N : X.Modules) (j : N ⟶ F), Mono j ∧ N.IsQuasicoherent ∧ N.IsFiniteType ∧
      ∃ e : N.restrict W.ι ≅ M, (Scheme.Modules.restrictFunctor W.ι).map j = e.hom ≫ m := by
  have := hF
  have := hMqc
  have := hMft
  have := hm
  have : ((Subobject.mk m : Subobject (F.restrict W.ι)) :
      W.toScheme.Modules).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent W.toScheme.ringCatSheaf).prop_of_iso
      (Subobject.underlyingIso m).symm inferInstance
  have : ((Subobject.mk m : Subobject (F.restrict W.ι)) : W.toScheme.Modules).IsFiniteType :=
    isFiniteType_of_iso_modules (Subobject.underlyingIso m) inferInstance
  obtain ⟨G', hqc, hft, eG, heG⟩ :=
    exists_finiteTypeQuasicoherentSubobject_extension F W hW (Subobject.mk m)
  refine ⟨_, G'.arrow, inferInstance, hqc, hft, eG ≪≫ Subobject.underlyingIso m, ?_⟩
  rw [heG, Iso.trans_hom, Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk m]

/-- A submodule of finite type of the structure sheaf is the ideal sheaf of a closed immersion. -/
private theorem exists_closedImmersion_idealSheaf_iso {X : Scheme.{u}} (N : X.Modules)
    (j : N ⟶ (SheafOfModules.unit X.ringCatSheaf : X.Modules)) (hmono : Mono j)
    (hft : N.IsFiniteType) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ X), IsClosedImmersion i ∧
      ∃ ε : N ≅ (DCAG.ClosedImmersion.idealSheaf i.toLRSHom.toShHom : X.Modules),
        ε.hom ≫ kernel.ι (SheafOfModules.unitToPushforwardObjUnit
          (structureSheafHom i.toLRSHom.toShHom)) = j := by
  classical
  have : @Mono (SheafOfModules.{u} (structureSheafRing X.toLocallyRingedSpace.toRingedSpace))
      inferInstance N
      (SheafOfModules.unit (structureSheafRing X.toLocallyRingedSpace.toRingedSpace)) j :=
    hmono
  have hgen : Nonempty (SheafOfModules.LocalGeneratorsData N) :=
    ⟨Classical.choose hft.exists_localGeneratorsData⟩
  refine ⟨DCAG.ClosedImmersion.closedSubscheme X N j hgen,
    DCAG.ClosedImmersion.closedSubschemeInclusion X N j hgen, ?_,
    (DCAG.ClosedImmersion.closedSubspace X.toLocallyRingedSpace N j hgen).idealIso,
    (DCAG.ClosedImmersion.closedSubspace X.toLocallyRingedSpace N j hgen).idealIso_compat⟩
  exact ((DCAG.AlgebraicGeometry.ClosedImmersionTFAE.closedImmersion_tfae
    (DCAG.ClosedImmersion.closedSubschemeInclusion X N j hgen)).out 6 1).mp
    (DCAG.ClosedImmersion.closedSubspace X.toLocallyRingedSpace N j hgen).isClosedImmersion

/-- Every closed subscheme of finite presentation of a quasi-compact open `W` is the restriction of
a closed subscheme of finite presentation of `X`. -/
@[sga "6 IX 1.1" "special case"]
private theorem exists_idealSheafData_comap_eq_ker {X : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] (W : X.Opens) (hW : IsCompact (W : Set X))
    {Z' : Scheme.{u}} (k : Z' ⟶ W.toScheme) [IsClosedImmersion k]
    (hfp : FinitePresentation k) :
    ∃ J : X.IdealSheafData, FinitePresentation J.subschemeι ∧ J.comap W.ι = k.ker := by
  classical
  have hm : Mono (kernel.ι (SheafOfModules.unitToPushforwardObjUnit
      (structureSheafHom k.toLRSHom.toShHom)) ≫ (Scheme.Modules.restrictUnitIso W.ι).inv) :=
    mono_comp' inferInstance (Scheme.Modules.restrictUnitIso W.ι).isIso_inv.mono_of_iso
  obtain ⟨N, j, hmono, hqc, hft, e, he⟩ :=
    exists_module_extension (SheafOfModules.unit X.ringCatSheaf : X.Modules) inferInstance W hW
      (DCAG.ClosedImmersion.idealSheaf k.toLRSHom.toShHom : W.toScheme.Modules)
      (DCAG.AlgebraicGeometry.ClosedImmersionTFAE.isQuasicoherent_idealSheaf k)
      ((finitePresentation_iff_isFiniteType_idealSheaf k).mp hfp) _ hm
  obtain ⟨Z, i, hicl, eD, hD⟩ := exists_closedImmersion_idealSheaf_iso N j hmono hft
  have := hicl
  have hfpi : FinitePresentation i :=
    (finitePresentation_iff_isFiniteType_idealSheaf i).mpr
      (isFiniteType_of_iso_modules eD.symm hft)
  refine ⟨i.ker, (finitePresentation_subschemeι_iff_isFiniteType i.ker).mpr
    (isFiniteType_ker_of_finitePresentation i hfpi), ?_⟩
  refine ker_comap_eq_of_idealSheaf_iso W i k
    ((Scheme.Modules.restrictFunctor W.ι).mapIso eD.symm ≪≫ e) ?_
  exact (congrArg (Scheme.Modules.restrictFunctor W.ι).map
    ((Iso.inv_comp_eq eD).mpr hD.symm).symm).trans <|
      ((Scheme.Modules.restrictFunctor W.ι).map_comp eD.inv j).trans <|
        (congrArg ((Scheme.Modules.restrictFunctor W.ι).map eD.inv ≫ ·) he).trans
          (Category.assoc _ _ _).symm

/-- Let `I` be a center on `V` of finite presentation whose support does not meet `U`. Then `I` is
the restriction of a center on `X` of finite presentation whose support does not meet `U`. -/
theorem exists_idealSheafData_comap_eq {X : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] (U V : X.Opens) (hU : IsCompact (U : Set X))
    (hV : IsCompact (V : Set X)) (I : V.toScheme.IdealSheafData)
    (hfp : FinitePresentation I.subschemeι)
    (hdisj : Disjoint (V.ι ⁻¹ᵁ U : Set V) (I.support : Set V)) :
    ∃ J : X.IdealSheafData, FinitePresentation J.subschemeι ∧
      Disjoint (U : Set X) (J.support : Set X) ∧ J.comap V.ι = I := by
  have hW : IsCompact ((U ⊔ V : X.Opens) : Set X) := hU.union hV
  have hVcs : CompactSpace V.toScheme := isCompact_iff_compactSpace.mp hV
  have hWcs : CompactSpace (U ⊔ V : X.Opens).toScheme := isCompact_iff_compactSpace.mp hW
  have hWqs : QuasiSeparatedSpace (U ⊔ V : X.Opens).toScheme :=
    (U ⊔ V : X.Opens).ι.isOpenEmbedding.quasiSeparatedSpace
  have h1 : LocallyOfFinitePresentation I.subschemeι := hfp.1
  have h2 : QuasiCompact I.subschemeι := hfp.2.1
  have h3 : QuasiSeparated I.subschemeι := hfp.2.2
  have hrange := isClosed_range_subschemeι_homOfLE U V I hdisj
  have hcl : IsClosedImmersion (I.subschemeι ≫ X.homOfLE (le_sup_right : V ≤ U ⊔ V)) :=
    IsClosedImmersion.of_isPreimmersion _ hrange
  obtain ⟨J, hJfp, hJker⟩ := exists_idealSheafData_comap_eq_ker (U ⊔ V : X.Opens) hW
    (I.subschemeι ≫ X.homOfLE (le_sup_right : V ≤ U ⊔ V))
    ⟨inferInstance, inferInstance, inferInstance⟩
  refine ⟨J, hJfp, Set.disjoint_left.mpr fun x hxU hxJ ↦ ?_, ?_⟩
  · obtain ⟨z, hz⟩ : (⟨x, Or.inl hxU⟩ : (U ⊔ V : X.Opens).toScheme) ∈
        Set.range (I.subschemeι ≫ X.homOfLE (le_sup_right : V ≤ U ⊔ V)) := by
      rw [← hrange.closure_eq, ← Scheme.Hom.support_ker, ← hJker,
        Scheme.IdealSheafData.support_comap]
      exact hxJ
    refine Set.disjoint_left.mp hdisj (show (I.subschemeι z).1 ∈ U from ?_)
      (I.range_subschemeι ▸ Set.mem_range_self z)
    have hzx : (I.subschemeι z).1 = x :=
      (Scheme.homOfLE_apply (le_sup_right : V ≤ U ⊔ V) (I.subschemeι z)).symm.trans
        (congrArg Subtype.val hz)
    rwa [hzx]
  · rw [← X.homOfLE_ι (le_sup_right : V ≤ U ⊔ V), Scheme.IdealSheafData.comap_comp, hJker]
    exact comap_map_of_isOpenImmersion _ I

/-- Every `U ∩ V`-admissible blowup of `V` is the restriction of a `U`-admissible blowup of `X`. -/
@[stacks 080M]
theorem exists_admissibleBlowup_isPullback
    {X V' : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
    (U V : X.Opens) (hU : IsCompact (U : Set X))
    (hV : IsCompact (V : Set X)) (b : V' ⟶ V.toScheme)
    (hb : IsAdmissibleBlowup (V.ι ⁻¹ᵁ U) b) :
    ∃ (X' : Scheme.{u}) (f : X' ⟶ X),
      IsAdmissibleBlowup U f ∧ ∃ g : V' ⟶ X', IsPullback b g V.ι f := by
  obtain ⟨I, hfp, hdisj, eB, heB⟩ := (isAdmissibleBlowup_iff (V.ι ⁻¹ᵁ U) b).mp hb
  obtain ⟨J, hJfp, hJdisj, hJcomap⟩ := exists_idealSheafData_comap_eq U V hU hV I hfp hdisj
  subst hJcomap
  refine ⟨AlgebraicGeometry.blowUp J, AlgebraicGeometry.blowUpToBase J,
    (isAdmissibleBlowup_iff U _).mpr ⟨J, hJfp, hJdisj, Iso.refl _, Category.id_comp _⟩, ?_⟩
  obtain ⟨h₀, hpb₀⟩ := AlgebraicGeometry.exists_isPullback_blowUpToBase_comap V.ι J
  have hsq : CommSq b (eB.hom ≫ h₀) V.ι (AlgebraicGeometry.blowUpToBase J) :=
    ⟨by rw [← heB, Category.assoc, Category.assoc, hpb₀.w]⟩
  have hcanon := IsPullback.of_hasPullback V.ι (AlgebraicGeometry.blowUpToBase J)
  refine ⟨eB.hom ≫ h₀, IsPullback.of_iso_pullback hsq
    (eB ≪≫ hpb₀.isoIsPullback _ _ hcanon) ?_ ?_⟩
  · rw [Iso.trans_hom, Category.assoc, hpb₀.isoIsPullback_hom_fst _ _ hcanon, heB]
  · rw [Iso.trans_hom, Category.assoc, hpb₀.isoIsPullback_hom_snd _ _ hcanon]

end DCAG.Blowup

end
