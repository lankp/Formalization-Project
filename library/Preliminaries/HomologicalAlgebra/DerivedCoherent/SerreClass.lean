/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedCoherent/SerreClass.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.Schemes.DerivedQCoh.QuasiCoherentAbelian
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherentSubquotients.Basic
public import SchemeTheory.CohomologyOfSchemes.Duality.DerivedPushforward.QuasicoherentWeakSerre
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeSubobjectColimit
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Coherent modules as a Serre subcategory of the quasi-coherent modules

## Main definitions

* `AlgebraicGeometry.coherentToQuasicoherent`: the inclusion of the coherent into the
  quasi-coherent modules.

## Main results

* `AlgebraicGeometry.coherentInQuasicoherent_isSerreClass`: on a locally Noetherian scheme, the
  coherent modules form a Serre subcategory of the quasi-coherent modules.
* `AlgebraicGeometry.exists_coherent_epi_comp`: on a Noetherian scheme, an epimorphism from a
  quasi-coherent to a coherent module is still an epimorphism on some coherent submodule.

## References

* [Stacks Project, Tag 01BY](https://stacks.math.columbia.edu/tag/01BY)
* [Stacks Project, Tag 01Y1](https://stacks.math.columbia.edu/tag/01Y1)
* [Stacks Project, Tag 02MP](https://stacks.math.columbia.edu/tag/02MP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

open scoped ZeroObject

universe u

namespace AlgebraicGeometry

variable (X : Scheme.{u})

/-- The inclusion of the quasi-coherent modules on a scheme into all modules preserves finite
limits. -/
instance preservesFiniteLimits_quasicoherentι :
    PreservesFiniteLimits (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι :=
  ObjectProperty.preservesFiniteLimits_ι_of_isWeakSerreClass _

/-- The inclusion of the quasi-coherent modules on a scheme into all modules preserves finite
colimits. -/
instance preservesFiniteColimits_quasicoherentι :
    PreservesFiniteColimits (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι :=
  ObjectProperty.preservesFiniteColimits_ι_of_isWeakSerreClass _

/-- The inclusion of the quasi-coherent modules on a scheme into all modules preserves
monomorphisms. -/
instance preservesMonomorphisms_quasicoherentι :
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.PreservesMonomorphisms :=
  ObjectProperty.preservesMonomorphisms_ι_of_isNormalEpiCategory _

/-- The inclusion of the quasi-coherent modules on a scheme into all modules preserves
epimorphisms. -/
instance preservesEpimorphisms_quasicoherentι :
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.PreservesEpimorphisms :=
  ObjectProperty.preservesEpimorphisms_ι_of_isNormalMonoCategory _

/-- Coherence as a property of quasi-coherent modules. Reducible, so that instances on coherent
modules are found. -/
abbrev coherentInQuasicoherent :
    ObjectProperty (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory :=
  fun M ↦ M.obj.IsCoherent

/-- The inclusion of the coherent into the quasi-coherent modules on a scheme. -/
def coherentToQuasicoherent :
    SheafOfModules.CoherentModules X.ringCatSheaf ⥤
      (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory :=
  ObjectProperty.ιOfLE fun M hM ↦
    have : M.IsCoherent := hM
    SheafOfModules.isQuasicoherent_of_isCoherent M

/-- The inclusion of the coherent into the quasi-coherent modules preserves finite limits. -/
instance preservesFiniteLimits_coherentToQuasicoherent :
    PreservesFiniteLimits (coherentToQuasicoherent X) :=
  have : PreservesFiniteLimits (coherentToQuasicoherent X ⋙
      (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι) := by
    change PreservesFiniteLimits
      (ObjectProperty.ι (fun M : _root_.SheafOfModules.{u} X.ringCatSheaf ↦ M.IsCoherent))
    infer_instance
  preservesFiniteLimits_of_reflects_of_preserves (coherentToQuasicoherent X)
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι

/-- The inclusion of the coherent into the quasi-coherent modules preserves finite colimits. -/
instance preservesFiniteColimits_coherentToQuasicoherent :
    PreservesFiniteColimits (coherentToQuasicoherent X) :=
  have : PreservesFiniteColimits (coherentToQuasicoherent X ⋙
      (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι) := by
    change PreservesFiniteColimits
      (ObjectProperty.ι (fun M : _root_.SheafOfModules.{u} X.ringCatSheaf ↦ M.IsCoherent))
    infer_instance
  preservesFiniteColimits_of_reflects_of_preserves (coherentToQuasicoherent X)
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι

/-- The inclusion of the coherent into the quasi-coherent modules preserves zero morphisms. -/
instance preservesZeroMorphisms_coherentToQuasicoherent :
    (coherentToQuasicoherent X).PreservesZeroMorphisms :=
  ⟨fun _ _ ↦ rfl⟩

/-- The inclusion of the coherent into the quasi-coherent modules is additive. -/
instance additive_coherentToQuasicoherent : (coherentToQuasicoherent X).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The zero module is coherent. -/
instance containsZero_coherentInQuasicoherent :
    (coherentInQuasicoherent X).ContainsZero := by
  refine ⟨0, isZero_zero _, ?_⟩
  exact ObjectProperty.prop_of_isZero
    (fun M : _root_.SheafOfModules.{u} X.ringCatSheaf ↦ M.IsCoherent)
    (Functor.map_isZero (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι (isZero_zero _))

/-- On a locally Noetherian scheme, a quasi-coherent submodule of a coherent module is coherent. -/
instance isClosedUnderSubobjects_coherentInQuasicoherent [IsLocallyNoetherian X] :
    (coherentInQuasicoherent X).IsClosedUnderSubobjects where
  prop_of_mono {M N} f _ hN :=
    have hm : Mono ((SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.map f) :=
      Functor.map_mono _ f
    @DCAG.AlgebraicGeometry.CoherentSubquotients.isCoherent_of_mono X _ N.obj M.obj hN
      M.property ((SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.map f) hm

/-- On a locally Noetherian scheme, a quasi-coherent quotient of a coherent module is coherent. -/
instance isClosedUnderQuotients_coherentInQuasicoherent [IsLocallyNoetherian X] :
    (coherentInQuasicoherent X).IsClosedUnderQuotients where
  prop_of_epi {M N} f _ hM :=
    have he : Epi ((SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.map f) :=
      Functor.map_epi _ f
    @DCAG.AlgebraicGeometry.CoherentSubquotients.isCoherent_of_epi X _ M.obj N.obj hM
      N.property ((SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.map f) he

/-- An extension of coherent modules is coherent. -/
instance isClosedUnderExtensions_coherentInQuasicoherent :
    (coherentInQuasicoherent X).IsClosedUnderExtensions where
  prop_X₂_of_shortExact hS h₁ h₃ :=
    ObjectProperty.prop_X₂_of_shortExact
      (P := fun M : _root_.SheafOfModules.{u} X.ringCatSheaf ↦ M.IsCoherent)
      (hS.map_of_exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι) h₁ h₃

/-- On a locally Noetherian scheme, the coherent modules form a Serre subcategory of the
quasi-coherent modules. -/
instance coherentInQuasicoherent_isSerreClass [IsLocallyNoetherian X] :
    (coherentInQuasicoherent X).IsSerreClass where

/-- A module that is the supremum of a monotone family of subobjects indexed by a directed order is
their colimit, by monomorphisms with the members of the family as images. -/
private theorem exists_isColimit_of_iSup_eq_top {F : X.Modules} {K : Type u} [Preorder K]
    [Nonempty K] [IsDirectedOrder K] (P : K → Subobject F) (hP : Monotone P) (hsup : ⨆ A, P A = ⊤) :
    ∃ (D : K ⥤ X.Modules) (c : Cocone D) (_ : c.pt ≅ F) (_ : IsColimit c)
      (_ : ∀ A, Mono (c.ι.app A)), ∀ A, Epi (c.ι.app A) → P A = ⊤ := by
  let Fmono : K ⥤ MonoOver F :=
    { obj := fun A ↦ Subobject.representative.obj (P A)
      map := fun h ↦ Subobject.representative.map (homOfLE (hP (leOfHom h)))
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _ }
  let cOver : Cocone (Fmono ⋙ MonoOver.forget F) := Cocone.mk (Over.mk (𝟙 F))
    { app := fun A ↦ Over.homMk (Fmono.obj A).arrow
      naturality := fun A B h ↦ Over.OverMorphism.ext (MonoOver.w (Fmono.map h)) }
  have : Mono cOver.pt.hom := inferInstanceAs (Mono (𝟙 F))
  have hrep : ∀ A, Subobject.mk (Fmono.obj A).arrow = P A := fun A ↦
    Subobject.thinSkeleton_mk_representative_eq_self _
  have hsup' : Subobject.mk cOver.pt.hom = ⨆ A : K, Subobject.mk (Fmono.obj A).arrow :=
    (Subobject.top_eq_id F).symm.trans (hsup.symm.trans (iSup_congr fun A ↦ (hrep A).symm))
  exact ⟨_, (Over.forget F).mapCocone cOver, Iso.refl F,
    IsGrothendieckAbelian.isColimitMapCoconeOfSubobjectMkEqISup Fmono cOver hsup',
    fun A ↦ (Fmono.obj A).property,
    fun A hA ↦ hrep A ▸ (Subobject.epi_iff_mk_eq_top (Fmono.obj A).arrow).mp hA⟩

/-- Let `F` be a module of finite type on a quasi-compact scheme. If the supremum of a monotone
family of subobjects indexed by a nonempty directed order is `F`, then so is a member of the
family. -/
theorem exists_eq_top_of_iSup_eq_top_of_monotone [CompactSpace X] {F : X.Modules}
    [F.IsFiniteType] {K : Type u} [Preorder K] [Nonempty K] [IsDirectedOrder K]
    (P : K → Subobject F) (hP : Monotone P) (hsup : ⨆ A, P A = ⊤) : ∃ A, P A = ⊤ := by
  obtain ⟨D, c, e, hc, hmono, hepi⟩ := exists_isColimit_of_iSup_eq_top X P hP hsup
  have hcolFT : (colimit D).IsFiniteType := isFiniteType_of_iso_modules
    ((colimit.isColimit D).coconePointUniqueUpToIso hc ≪≫ e) ‹F.IsFiniteType›
  obtain ⟨A, hA⟩ := @DCAG.SheafOfModules.exists_epi_to_colimit_of_isFiniteType
    _ X.ringCatSheaf _ _ _ _ K _ _ _ _ D hcolFT
  refine ⟨A, hepi A ?_⟩
  rw [← IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit D) hc A]
  exact epi_comp' hA inferInstance

/-- Let `F` be a module of finite type on a quasi-compact scheme. A nonempty directed set of
subobjects of `F` with supremum `F` contains `F`. -/
theorem top_mem_of_directedOn_of_sSup_eq_top [CompactSpace X] {F : X.Modules}
    [F.IsFiniteType] {s : Set (Subobject F)} (hne : s.Nonempty) (hs : DirectedOn (· ≤ ·) s)
    (hsup : sSup s = ⊤) : ⊤ ∈ s := by
  have : Nonempty s := hne.to_subtype
  have : IsDirectedOrder s := ⟨fun a b ↦ by
    obtain ⟨c, hc, hac, hbc⟩ := hs a a.2 b b.2
    exact ⟨⟨c, hc⟩, hac, hbc⟩⟩
  let e := equivSmallModel.{u} s
  let K := CategoryTheory.SmallModel.{u} s
  let toSmallObj : s → K := e.functor.obj
  let fromSmallObj : K → s := e.symm.functor.obj
  have hunit : ∀ i : s, i.1 ≤ (fromSmallObj (toSmallObj i)).1 := fun i ↦
    leOfHom (e.unitIso.app i).hom
  let : Preorder K :=
    { le A B := (fromSmallObj A).1 ≤ (fromSmallObj B).1
      le_refl _ := le_rfl
      le_trans _ _ _ h₁ h₂ := le_trans h₁ h₂ }
  have : Nonempty K := ⟨toSmallObj (Classical.arbitrary s)⟩
  have : IsDirectedOrder K := ⟨fun A B ↦ by
    obtain ⟨C, hAC, hBC⟩ := exists_ge_ge (fromSmallObj A) (fromSmallObj B)
    exact ⟨toSmallObj C, (Subtype.coe_le_coe.mpr hAC).trans (hunit C),
      (Subtype.coe_le_coe.mpr hBC).trans (hunit C)⟩⟩
  have hle : sSup s ≤ ⨆ A : K, (fromSmallObj A).1 := sSup_le fun a ha ↦
    (hunit ⟨a, ha⟩).trans (le_iSup (fun A : K ↦ (fromSmallObj A).1) (toSmallObj ⟨a, ha⟩))
  obtain ⟨A, hA : (fromSmallObj A).1 = ⊤⟩ := exists_eq_top_of_iSup_eq_top_of_monotone X
    (fun A : K ↦ (fromSmallObj A).1) (fun _ _ h ↦ h) (top_unique (hsup ▸ hle))
  exact hA ▸ (fromSmallObj A).2

/-- Let `f : G ⟶ F` be an epimorphism of modules on a quasi-compact and quasi-separated scheme,
with `G` quasi-coherent. A subobject of `F` that contains the images of all quasi-coherent
submodules of finite type of `G` is `F`. -/
theorem eq_top_of_forall_imageSubobject_le [CompactSpace X] [QuasiSeparatedSpace X]
    {G F : X.Modules} [G.IsQuasicoherent] (f : G ⟶ F) [Epi f] (M : Subobject F)
    (hM : ∀ S : FiniteTypeQuasicoherentSubobject G, imageSubobject (S.obj.arrow ≫ f) ≤ M) :
    M = ⊤ := by
  let t : ∀ S : FiniteTypeQuasicoherentSubobject G, (Subobject.underlying.obj S.obj : X.Modules) ⟶
      (Subobject.underlying.obj M : X.Modules) := fun S ↦
    factorThruImageSubobject (S.obj.arrow ≫ f) ≫ Subobject.ofLE _ M (hM S)
  have ht : ∀ S, t S ≫ M.arrow = S.obj.arrow ≫ f := fun S ↦ by
    simp only [t, Category.assoc, Subobject.ofLE_arrow, imageSubobject_arrow_comp]
  have hnat : ∀ {S T : FiniteTypeQuasicoherentSubobject G} (p : S ⟶ T),
      Subobject.underlying.map p.hom ≫ t T = t S := by
    intro S T p
    apply (cancel_mono M.arrow).1
    rw [Category.assoc, ht T, ht S, ← Category.assoc, Subobject.underlying_arrow]
  let d : Cocone (finiteTypeQuasicoherentSubobjectFunctor G) :=
    Cocone.mk (Subobject.underlying.obj M)
      { app := t
        naturality := fun {S T} p ↦ (hnat p).trans (Category.comp_id (t S)).symm }
  let hc := isColimitFiniteTypeQuasicoherentSubobjectCocone G
  have hgf : hc.desc d ≫ M.arrow = f := hc.hom_ext fun S ↦ by
    rw [← Category.assoc, hc.fac d S]
    exact ht S
  have : Epi (hc.desc d ≫ M.arrow) := hgf ▸ ‹Epi f›
  have : Epi M.arrow := epi_of_epi (hc.desc d) M.arrow
  simpa using (Subobject.epi_iff_mk_eq_top M.arrow).mp this

/-- On a Noetherian scheme, an epimorphism from a quasi-coherent module `G` to a coherent module
is still an epimorphism on some quasi-coherent submodule of finite type of `G`. -/
@[sga "6 II 2.1.1" "a)"]
theorem exists_finiteTypeQuasicoherentSubobject_epi_comp [IsNoetherian X]
    {G F : X.Modules} [G.IsQuasicoherent] [F.IsCoherent] (f : G ⟶ F) [Epi f] :
    ∃ S : FiniteTypeQuasicoherentSubobject G, Epi (S.obj.arrow ≫ f) := by
  classical
  have : Nonempty (FiniteTypeQuasicoherentSubobject G) := IsFiltered.nonempty
  let img : FiniteTypeQuasicoherentSubobject G → Subobject F := fun S ↦
    imageSubobject (S.obj.arrow ≫ f)
  have hmono : ∀ {S U : FiniteTypeQuasicoherentSubobject G}, (S ⟶ U) → img S ≤ img U :=
    fun h ↦ by
      dsimp [img]
      rw [← Subobject.ofLE_arrow (leOfHom h.hom)]
      exact imageSubobject_comp_le _ _
  have : F.IsFiniteType := (show F.IsQuasicoherent ∧ F.IsFiniteType from
    ((DCAG.AlgebraicGeometry.CoherenceCriteria.coherent_tfae X F).out 1 2).mp ‹F.IsCoherent›).2
  obtain ⟨S, hS⟩ := top_mem_of_directedOn_of_sSup_eq_top X (s := Set.range img)
    (Set.range_nonempty img)
    (by
      rintro _ ⟨S, rfl⟩ _ ⟨T, rfl⟩
      obtain ⟨U, hSU, hTU, -⟩ := IsFilteredOrEmpty.cocone_objs S T
      exact ⟨img U, ⟨U, rfl⟩, hmono hSU, hmono hTU⟩)
    (eq_top_of_forall_imageSubobject_le X f _ fun S ↦ le_sSup ⟨S, rfl⟩)
  refine ⟨S, ?_⟩
  have : Epi (imageSubobject (S.obj.arrow ≫ f)).arrow :=
    (Subobject.epi_iff_mk_eq_top _).2 (by simpa [img] using hS)
  simpa using (inferInstance : Epi (factorThruImageSubobject (S.obj.arrow ≫ f) ≫
    (imageSubobject (S.obj.arrow ≫ f)).arrow))

/-- On a Noetherian scheme, an epimorphism of quasi-coherent modules with coherent target is still
an epimorphism on some coherent submodule of the source. -/
theorem exists_coherent_epi_comp [IsNoetherian X]
    ⦃M N : (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory⦄ (f : M ⟶ N)
    (hf : Epi f) (hN : coherentInQuasicoherent X N) :
    ∃ (M' : (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory) (g : M' ⟶ M),
      coherentInQuasicoherent X M' ∧ Epi (g ≫ f) := by
  let G : X.Modules := M.obj
  let F' : X.Modules := N.obj
  let g : G ⟶ F' := (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.map f
  have hg : Epi g := Functor.map_epi (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι f
  obtain ⟨S, hS⟩ := @exists_finiteTypeQuasicoherentSubobject_epi_comp X _ G F'
    M.property hN g hg
  have hSc : (S.obj : X.Modules).IsCoherent :=
    @DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isQuasicoherent_of_isFiniteType
      X _ (S.obj : X.Modules) S.property.1 S.property.2
  refine ⟨⟨(S.obj : X.Modules), S.property.1⟩, ObjectProperty.homMk S.obj.arrow, hSc, ?_⟩
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.epi_of_epi_map hS

end AlgebraicGeometry
