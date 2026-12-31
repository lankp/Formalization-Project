/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiCoherent/InvertiblePushforwardSection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.RingTheory.Flat.Localization
public import SchemeTheory.Divisors.AlmostExactness
public import Preliminaries.SheavesOfModules.ClosedPushforward.Basic
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBaseChange
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.Sheaf
public import Preliminaries.SheavesOfModules.InvertibleTrivialization.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
public import SchemeTheory.MorphismsOfSchemes.Support.AffineOpen
public import SchemeTheory.MorphismsOfSchemes.Support.SchemeTheoretic
public import Preliminaries.MoreOnAlgebra.PicardUFD.Affine
public import SchemeTheory.Schemes.QuasiCoherent.AffineLocalFree
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleCompare
public import Preliminaries.CommutativeAlgebra.Ideal.Annihilator.FlatBaseChange
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.SheafBridge

/-!
# An invertible direct image supported finitely over the base

Let `f : X ⟶ Y` be a separated morphism of finite type and let `F` be a quasi-coherent
`𝒪_X`-module of finite type. When the scheme-theoretic support of `F` is finite over `Y` and the
direct image `f_* F` is invertible, `f` admits a section `s` and `F` is the direct image of
`f_* F` along `s`. Conversely, over a reduced base, a module supported on the image of a given
section `s` with invertible direct image is the direct image of `f_* F` along that very `s`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_section_iso_pushforward_of_invertible_pushforward`:
  the existence of the section.

## Implementation notes

The scheme-theoretic support of `F` is the closed subscheme cut out by
`AlgebraicGeometry.Scheme.Modules.annihilatorIdeal`, and the support of `F` being finite over
`Y` is finiteness of the composite of its closed immersion with `f`. The first section proves
the parts of [Stacks, Tag 05JU] used here at `annihilatorIdeal`;
`AlgebraicGeometry.Scheme.Modules.schemeTheoreticSupport` is the same ideal sheaf presented
directly rather than through `Scheme.IdealSheafData.ofIdeals`.

## References

* [Stacks Project, Tag 0FZP](https://stacks.math.columbia.edu/tag/0FZP)
* [Stacks Project, Tag 0FZQ](https://stacks.math.columbia.edu/tag/0FZQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.AlgebraicGeometry.QuasicoherentBaseChange
open DCAG.SheafOfModules.TensorStalkRingedSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-! ### The scheme-theoretic support

Everything in this section is [Stacks, Tag 05JU] read at
`AlgebraicGeometry.Scheme.Modules.annihilatorIdeal` rather than at the tagged
`AlgebraicGeometry.Scheme.Modules.schemeTheoreticSupport`, which is the same ideal sheaf
presented differently.
-/

variable {X : Scheme.{u}} (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType]

/-- The annihilators of the sections of a finite type quasi-coherent module, assembled into an
ideal sheaf. -/
private def annihilatorSheaf : X.IdealSheafData where
  ideal U := Module.annihilator Γ(X, U.1) Γ(F, U.1)
  map_ideal_basicOpen U f := map_annihilator_sections_basicOpen F U f

/-- For a finite type quasi-coherent module the annihilator ideal sheaf has the annihilators of
the modules of sections as its components. -/
private theorem annihilatorIdeal_eq_annihilatorSheaf :
    Scheme.Modules.annihilatorIdeal F = annihilatorSheaf F :=
  Scheme.IdealSheafData.ofIdeals_ideal (annihilatorSheaf F)

/-- The component of the annihilator ideal sheaf at an affine open is the annihilator of the
module of sections there. -/
private theorem annihilatorIdeal_ideal (U : X.affineOpens) :
    (Scheme.Modules.annihilatorIdeal F).ideal U =
      Module.annihilator Γ(X, U.1) Γ(F, U.1) := by
  rw [annihilatorIdeal_eq_annihilatorSheaf]
  rfl

/-- A function on an affine open that vanishes on the scheme-theoretic support of `F`
annihilates the sections of `F` there. -/
private theorem mem_annihilator_of_subschemeι_app_eq_zero (V : X.affineOpens) (a : Γ(X, V.1))
    (ha : ((Scheme.Modules.annihilatorIdeal F).subschemeι.app V.1).hom a = 0) :
    a ∈ Module.annihilator Γ(X, V.1) Γ(F, V.1) := by
  rw [← annihilatorIdeal_ideal F V,
    ← (Scheme.Modules.annihilatorIdeal F).ker_subschemeι_app V]
  exact RingHom.mem_ker.mpr ha

/-- A function on an open set of `X` that vanishes on the scheme-theoretic support of `F`
annihilates every section of `F` over that open set. -/
private theorem smul_eq_zero_of_annihilatorIdeal_subschemeι_app_eq_zero
    (U : X.Opens) (a : Γ(X, U))
    (ha : ((Scheme.Modules.annihilatorIdeal F).subschemeι.app U).hom a = 0) (m : Γ(F, U)) :
    a • m = 0 := by
  let i := (Scheme.Modules.annihilatorIdeal F).subschemeι
  refine TopCat.Presheaf.IsSheaf.section_ext (U := op U) F.isSheaf fun x hx ↦ ?_
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx U.2
  refine ⟨V, hVU, hxV, ?_⟩
  have hpre : i ⁻¹ᵁ V ≤ i ⁻¹ᵁ U := fun z hz ↦ hVU hz
  have hzero : i.appLE V (i ⁻¹ᵁ V) le_rfl (X.presheaf.map (homOfLE hVU).op a) = 0 := by
    have h₁ : i.appLE U (i ⁻¹ᵁ U) le_rfl a = 0 := by simpa [Scheme.Hom.appLE] using ha
    have h₂ : i.appLE U (i ⁻¹ᵁ V) hpre a = 0 := by
      have h := congrArg (fun φ ↦ φ.hom a)
        (i.appLE_map (U := U) (V := i ⁻¹ᵁ U) le_rfl (homOfLE hpre).op)
      rw [CommRingCat.hom_comp, RingHom.comp_apply, h₁] at h
      simpa [Scheme.Hom.appLE] using h.symm
    have h₃ := congrArg (fun φ ↦ φ.hom a)
      (i.map_appLE (U := V) (U' := U) (V := i ⁻¹ᵁ V) le_rfl (homOfLE hVU).op)
    simpa [Scheme.Hom.appLE] using h₃.trans h₂
  have hmem : X.presheaf.map (homOfLE hVU).op a ∈ Module.annihilator Γ(X, V) Γ(F, V) :=
    mem_annihilator_of_subschemeι_app_eq_zero F ⟨V, hV⟩ _
      (by simpa [Scheme.Hom.appLE] using hzero)
  have hsmul : F.presheaf.map (homOfLE hVU).op (a • m) =
      X.presheaf.map (homOfLE hVU).op a • F.presheaf.map (homOfLE hVU).op m :=
    F.map_smul (homOfLE hVU) a m
  rw [map_zero]
  exact hsmul.trans (Module.mem_annihilator.mp hmem _)

private instance isIso_unit_app_annihilatorIdeal :
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction
      (Scheme.Modules.annihilatorIdeal F).subschemeι).unit.app F) :=
  DCAG.ClosedImmersion.isIso_unit_app_of_smul_eq_zero _ F
    (smul_eq_zero_of_annihilatorIdeal_subschemeι_app_eq_zero F)

/-- The direct image of the restriction of `F` to its scheme-theoretic support is `F`. -/
private def pushforwardPullbackAnnihilatorIso :
    (Scheme.Modules.pushforward (Scheme.Modules.annihilatorIdeal F).subschemeι).obj
        ((Scheme.Modules.pullback (Scheme.Modules.annihilatorIdeal F).subschemeι).obj F) ≅ F :=
  (asIso ((Scheme.Modules.pullbackPushforwardAdjunction
    (Scheme.Modules.annihilatorIdeal F).subschemeι).unit.app F)).symm

/-- Any module on the scheme-theoretic support of `F` whose direct image is `F` is isomorphic to
the pullback of `F`. -/
private def isoPullback_of_pushforwardIso_annihilatorIdeal
    (G : (Scheme.Modules.annihilatorIdeal F).subscheme.Modules)
    (e : (Scheme.Modules.pushforward
      (Scheme.Modules.annihilatorIdeal F).subschemeι).obj G ≅ F) :
    G ≅ (Scheme.Modules.pullback (Scheme.Modules.annihilatorIdeal F).subschemeι).obj F :=
  (DCAG.ClosedImmersion.fullyFaithfulPushforward _).preimageIso
    (e ≪≫ (pushforwardPullbackAnnihilatorIso F).symm)

private instance isFiniteType_pullback_annihilatorIdeal :
    ((Scheme.Modules.pullback
      (Scheme.Modules.annihilatorIdeal F).subschemeι).obj F).IsFiniteType :=
  SheafOfModules.pullback_isFiniteType
    (Scheme.Modules.annihilatorIdeal F).subschemeι.toLRSHom.toShHom F

/-- A quasi-coherent module of finite type is the direct image of a quasi-coherent module of
finite type on its scheme-theoretic support. -/
private theorem exists_module_on_annihilatorIdeal :
    ∃ G : (Scheme.Modules.annihilatorIdeal F).subscheme.Modules,
      G.IsQuasicoherent ∧ G.IsFiniteType ∧
        Nonempty ((Scheme.Modules.pushforward
          (Scheme.Modules.annihilatorIdeal F).subschemeι).obj G ≅ F) :=
  ⟨(Scheme.Modules.pullback (Scheme.Modules.annihilatorIdeal F).subschemeι).obj F,
    inferInstance, inferInstance, ⟨pushforwardPullbackAnnihilatorIso F⟩⟩

/-- **A quasi-coherent module of finite type is the direct image of a quasi-coherent module of
finite type on its scheme-theoretic support** (part of [Stacks, Tag 05JU]). -/
alias exists_isQuasicoherent_isFiniteType_pushforward_annihilatorIdeal :=
  exists_module_on_annihilatorIdeal

/-- Every closed subscheme of `X` from which `F` is a direct image contains the
scheme-theoretic support of `F`. -/
private theorem annihilatorIdeal_isSmallest (J : X.IdealSheafData)
    (G : J.subscheme.Modules)
    (e : (Scheme.Modules.pushforward J.subschemeι).obj G ≅ F) :
    J ≤ Scheme.Modules.annihilatorIdeal F := by
  have hkill :=
    (DCAG.ClosedImmersion.pushforward_essImage_iff J.subschemeι F).mp ⟨G, ⟨e⟩⟩
  refine Scheme.IdealSheafData.le_def.mpr fun U a ha ↦ ?_
  rw [annihilatorIdeal_ideal F U]
  refine Module.mem_annihilator.mpr fun m ↦ hkill U.1 a ?_ m
  exact RingHom.mem_ker.mp (by rw [J.ker_subschemeι_app U]; exact ha)

/-- Every descent of `F` to its scheme-theoretic support is of finite type. -/
private theorem module_on_annihilatorIdeal_isFiniteType
    (G : (Scheme.Modules.annihilatorIdeal F).subscheme.Modules)
    (e : (Scheme.Modules.pushforward
      (Scheme.Modules.annihilatorIdeal F).subschemeι).obj G ≅ F) :
    G.IsFiniteType :=
  isFiniteType_of_scheme_iso (isoPullback_of_pushforwardIso_annihilatorIdeal F G e).symm

/-! ### Sections of an invertible module over an affine open -/

/-- An invertible module on a scheme is finite locally free of rank one, in the form of Tag
01C6 (3). -/
private theorem sheafRank_one_of_isInvertible (Y : Scheme.{u}) (L : Y.Modules)
    (h : AlgebraicGeometry.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.property L) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} L 1 :=
  (DCAG.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one Y L).mp
    ((DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).mpr h)

/-- A module which is finite locally free of some rank is quasi-coherent. -/
private theorem isQuasicoherent_of_sheafRank {Y : Scheme.{u}} (L : Y.Modules) (r : ℕ)
    (h : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} L r) :
    L.IsQuasicoherent := by
  obtain ⟨q, hfree, -⟩ := h.exists_isFiniteLocallyFreeOfRankData
  let : q.IsLocallyFreeData := hfree
  exact q.quasiCoherentData.isQuasicoherent

/-- The module of sections of a quasi-coherent module of rank one over an affine open is an
invertible module over the functions on that open. -/
private theorem invertible_sections_of_rank_one {Y : Scheme.{u}} (L : Y.Modules)
    [L.IsQuasicoherent] (h : L.IsFiniteLocallyFreeOfRank 1) (U : Y.affineOpens) :
    Module.Invertible Γ(Y, U.1) Γ(L, U.1) := by
  have : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
  refine DCAG.PicardUFD.invertible_of_isFiniteLocallyFreeOfRank_one
    ((_root_.tilde_isFiniteLocallyFreeOfRank_iff Γ(Y, U.1) Γ(L, U.1) 1).mp ?_)
  exact IsFiniteLocallyFreeOfRank.of_iso
    (DCAG.Modules.tildeIsoRestrictFromSpec L U.2).symm
    (IsFiniteLocallyFreeOfRank.restrict U.2.fromSpec h)

/-! ### An invertible direct image supported finitely over the base -/

/-- An invertible module is finite locally free of rank one and quasi-coherent. -/
private theorem isFiniteLocallyFreeOfRank_one_and_isQuasicoherent (Y : Scheme.{u})
    (L : Y.Modules)
    (h : AlgebraicGeometry.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.property L) :
    L.IsFiniteLocallyFreeOfRank 1 ∧ L.IsQuasicoherent :=
  have hsheaf := sheafRank_one_of_isInvertible Y L h
  ⟨isFiniteLocallyFreeOfRank_of_sheafOfModules L 1 hsheaf,
    isQuasicoherent_of_sheafRank L 1 hsheaf⟩

/-- An affine morphism which is bijective on the functions of every affine open of the target is
an isomorphism. -/
private theorem isIso_of_affineOpen_app_bijective {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsAffineHom f]
    (h : ∀ U : Y.Opens, IsAffineOpen U → Function.Bijective (f.app U).hom) : IsIso f := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := MorphismProperty.isomorphisms Scheme)
  intro y
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, _⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  have : IsIso (f.app U) := (ConcreteCategory.isIso_iff_bijective _).mpr (h U hU)
  exact ⟨U, hyU, (isIso_morphismRestrict_iff_isIso_app (f := f) hU).2 this⟩

/-- If a module `F` on `X` is the direct image of a module on a scheme `Z` mapping
isomorphically to `Y` over `f`, then `f` has a section `s` and `F` is the direct image of
`f_* F` along `s`. -/
private theorem exists_section_iso_of_isIso_map
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (k : Z ⟶ X)
    (F : X.Modules) (G : Z.Modules)
    (e : (Scheme.Modules.pushforward k).obj G ≅ F)
    (h : IsIso (k ≫ f)) :
    ∃ s : Y ⟶ X, s ≫ f = 𝟙 Y ∧
      Nonempty (F ≅ (Scheme.Modules.pushforward s).obj
        ((Scheme.Modules.pushforward f).obj F)) := by
  let g := k ≫ f
  let : IsIso g := h
  let s : Y ⟶ X := inv g ≫ k
  have hs : s ≫ f = 𝟙 Y := by simp [s, g]
  let eL : (Scheme.Modules.pushforward g).obj G ≅ (Scheme.Modules.pushforward f).obj F :=
    ((Scheme.Modules.pushforwardComp k f).app G).symm ≪≫
      (Scheme.Modules.pushforward f).mapIso e
  let eZG : (Scheme.Modules.pushforward (inv g)).obj ((Scheme.Modules.pushforward f).obj F) ≅ G :=
    (Scheme.Modules.pushforward (inv g)).mapIso eL.symm ≪≫
      (Scheme.Modules.pushforwardComp g (inv g)).app G ≪≫
      (Scheme.Modules.pushforwardCongr (by simp : g ≫ inv g = 𝟙 _)).app G ≪≫
      (Scheme.Modules.pushforwardId _).app G
  exact ⟨s, hs, ⟨e.symm ≪≫ (Scheme.Modules.pushforward k).mapIso eZG.symm ≪≫
    (Scheme.Modules.pushforwardComp (inv g) k).app ((Scheme.Modules.pushforward f).obj F)⟩⟩

/-- An algebra map is bijective when the algebra acts faithfully on a module which is invertible
over the base ring. -/
private theorem algebraMap_bijective_of_faithful_invertible
    {A B M : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    [SMulCommClass B A M] [Module.Invertible A M] [FaithfulSMul B M] :
    Function.Bijective (algebraMap A B) := by
  constructor
  · refine fun a₁ a₂ h ↦ (Module.Invertible.toModuleEnd_bijective A M).1 (LinearMap.ext fun m ↦ ?_)
    change a₁ • m = a₂ • m
    simpa only [IsScalarTower.algebraMap_smul] using congrArg (fun b : B => b • m) h
  · intro b
    obtain ⟨a, ha⟩ := (Module.Invertible.toModuleEnd_bijective A M).2
      (Module.toModuleEnd A (S := B) M b)
    have hact : ∀ m : M, b • m = (algebraMap A B a) • m := by
      intro m
      have hm := congrArg (fun φ : Module.End A M => φ m) ha
      change a • m = b • m at hm
      simpa only [IsScalarTower.algebraMap_smul] using hm.symm
    exact ⟨a, (FaithfulSMul.eq_of_smul_eq_smul hact).symm⟩

/-- A descent of `F` to its scheme-theoretic support has vanishing annihilator ideal sheaf: its
own scheme-theoretic support is a closed subscheme of `X` from which `F` is a direct image, so
minimality forces it to be everything. -/
private theorem annihilatorIdeal_on_support_eq_bot
    {X : Scheme.{u}} (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType]
    (G : (Scheme.Modules.annihilatorIdeal F).subscheme.Modules) [G.IsQuasicoherent]
    (e : (Scheme.Modules.pushforward
      (Scheme.Modules.annihilatorIdeal F).subschemeι).obj G ≅ F) :
    Scheme.Modules.annihilatorIdeal G = ⊥ := by
  let I := Scheme.Modules.annihilatorIdeal F
  let : G.IsFiniteType := module_on_annihilatorIdeal_isFiniteType F G e
  let K := Scheme.Modules.annihilatorIdeal G
  let k := K.subschemeι
  let j : K.subscheme ⟶ X := k ≫ I.subschemeι
  let J := j.ker
  obtain ⟨G', hG'qc, _, ⟨e'⟩⟩ := exists_module_on_annihilatorIdeal G
  let : G'.IsQuasicoherent := hG'qc
  let eJ : K.subscheme ≅ J.subscheme := asIso j.toImage
  let GJ : J.subscheme.Modules := (Scheme.Modules.pushforward eJ.hom).obj G'
  let : GJ.IsQuasicoherent := inferInstance
  have hfac : eJ.hom ≫ J.subschemeι = j := j.toImage_imageι
  let eJpush : (Scheme.Modules.pushforward J.subschemeι).obj GJ ≅
      (Scheme.Modules.pushforward j).obj G' :=
    (Scheme.Modules.pushforwardComp eJ.hom J.subschemeι).app G' ≪≫
      (Scheme.Modules.pushforwardCongr hfac).app G'
  let eF : (Scheme.Modules.pushforward J.subschemeι).obj GJ ≅ F :=
    eJpush ≪≫ ((Scheme.Modules.pushforwardComp k I.subschemeι).app G').symm ≪≫
      (Scheme.Modules.pushforward I.subschemeι).mapIso e' ≪≫ e
  have hsmall : J ≤ I := annihilatorIdeal_isSmallest F J GJ eF
  have hlarge : I ≤ J := by
    rw [← I.ker_subschemeι]
    exact Scheme.Hom.le_ker_comp k I.subschemeι
  have hker : j.ker = I.subschemeι.ker := (le_antisymm hsmall hlarge).trans I.ker_subschemeι.symm
  have hkIso : IsIso k :=
    IsClosedImmersion.isIso_of_ker_eq j I.subschemeι k (by rfl) hker
  rw [show Scheme.Modules.annihilatorIdeal G = K from rfl, ← K.ker_subschemeι]
  exact Scheme.Hom.ker_eq_bot_of_isIso k

/-- Let `f : X ⟶ Y` be a separated morphism of finite type and let `F` be a quasi-coherent
`𝒪_X`-module of finite type whose scheme-theoretic support is finite over `Y`. If the direct
image `f_* F` is invertible, then `f` admits a section `s`, and `F` is the direct image along `s`
of `f_* F`. -/
@[stacks 0FZP]
public theorem exists_section_iso_pushforward_of_invertible_pushforward
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType]
    [IsFinite ((Scheme.Modules.annihilatorIdeal F).subschemeι ≫ f)]
    [AlgebraicGeometry.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.property
      ((Scheme.Modules.pushforward f).obj F)] :
    ∃ s : Y ⟶ X, s ≫ f = 𝟙 Y ∧
      Nonempty (F ≅ (Scheme.Modules.pushforward s).obj
        ((Scheme.Modules.pushforward f).obj F)) := by
  classical
  let I := Scheme.Modules.annihilatorIdeal F
  let i := I.subschemeι
  obtain ⟨G, hGqc, hGft, ⟨e⟩⟩ := exists_module_on_annihilatorIdeal F
  let : G.IsQuasicoherent := hGqc
  let : G.IsFiniteType := hGft
  let g : I.subscheme ⟶ Y := i ≫ f
  let L : Y.Modules := (Scheme.Modules.pushforward f).obj F
  let H : Y.Modules := (Scheme.Modules.pushforward g).obj G
  let eH : H ≅ L := ((Scheme.Modules.pushforwardComp i f).app G).symm ≪≫
    (Scheme.Modules.pushforward f).mapIso e
  obtain ⟨hLrank, hLqc⟩ := isFiniteLocallyFreeOfRank_one_and_isQuasicoherent Y L inferInstance
  have hHrank : H.IsFiniteLocallyFreeOfRank 1 :=
    IsFiniteLocallyFreeOfRank.of_iso eH.symm hLrank
  let : L.IsQuasicoherent := hLqc
  let : H.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso eH.symm inferInstance
  have hIso : IsIso g := by
    apply isIso_of_affineOpen_app_bijective g
    intro U hU
    let V : I.subscheme.Opens := g ⁻¹ᵁ U
    let A := Γ(Y, U)
    let B := Γ(I.subscheme, V)
    let M := Γ(G, V)
    let Vaff : I.subscheme.affineOpens := ⟨V, hU.preimage g⟩
    let : Algebra A B := (g.app U).hom.toAlgebra
    let : Module B M := inferInstance
    let : Module A M := Module.compHom (M := M) (algebraMap A B)
    let : IsScalarTower A B M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    let : SMulCommClass B A M := inferInstance
    have hInvM : Module.Invertible A M := by
      change Module.Invertible A Γ(H, U)
      exact invertible_sections_of_rank_one H hHrank ⟨U, hU⟩
    let : Module.Invertible A M := hInvM
    have hAnn : Module.annihilator B M = ⊥ := by
      rw [← annihilatorIdeal_ideal G Vaff, annihilatorIdeal_on_support_eq_bot F G e]
      simp
    let : FaithfulSMul B M := Module.annihilator_eq_bot.mp hAnn
    change Function.Bijective (g.app U).hom
    exact algebraMap_bijective_of_faithful_invertible (A := A) (B := B) (M := M)
  exact exists_section_iso_of_isIso_map f i F G e hIso

end AlgebraicGeometry.Scheme.Modules

end
