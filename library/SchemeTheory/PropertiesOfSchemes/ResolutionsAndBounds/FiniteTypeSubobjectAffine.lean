/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/FiniteTypeSubobjectAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.SheafBridge
public import SchemeTheory.PropertiesOfSchemes.CardinalGeneration.Basic
public import SchemeTheory.PropertiesOfSchemes.Cohomology.Coherent.FiniteTilde
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBaseChange

/-!
# Quasi-coherent submodules of finite type on an affine scheme

Let `H` be a quasi-coherent module on an affine scheme and `U` a quasi-compact open on which `H` is
of finite type. Then `H` has a quasi-coherent submodule of finite type that agrees with `H` on `U`.
This is the affine case of [Stacks, Tag 01PF].

## Main results

* `AlgebraicGeometry.exists_finiteTypeQuasicoherentSubobject_isIso_restrict_of_spec` and
  `AlgebraicGeometry.exists_finiteTypeQuasicoherentSubobject_isIso_restrict_of_isAffine`: the
  statement for `Spec R` and for an affine scheme.
* `AlgebraicGeometry.mono_restrictFunctor_map`: restriction along an open immersion preserves
  monomorphisms.
* `AlgebraicGeometry.isIso_restrictFunctor_map_of_pow_smul_mem_range`: a criterion for a
  monomorphism of quasi-coherent modules on `Spec R` to be an isomorphism on `U`.
* `AlgebraicGeometry.module_finite_localizedModule_of_isFiniteType`: if the sheaf associated to `M`
  is of finite type on an open containing `D(a)`, then `M_a` is finite over `R_a`.
* `AlgebraicGeometry.exists_fg_forall_exists_pow_smul_mem`: if `M_a` is finite over `R_a`, then `M`
  has a finitely generated submodule that contains a multiple by a power of `a` of every element.

## References

* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
* [Stacks Project, Tag 01PB](https://stacks.math.columbia.edu/tag/01PB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.QuasicoherentBaseChange
open DCAG.AlgebraicGeometry.CardinalGeneration
open DCAG.AlgebraicGeometry.CoherentTFAE

universe u

namespace AlgebraicGeometry

/-! ### The algebra -/

/-- If the localization `N_a` is finite over `R_a`, then `N` has a finitely generated submodule that
contains, for every `y : N`, some `a ^ k • y`. -/
theorem exists_fg_forall_exists_pow_smul_mem {R : Type u} [CommRing R] {N : Type u}
    [AddCommGroup N] [Module R N] (a : R)
    (h : Module.Finite (Localization.Away a) (LocalizedModule (Submonoid.powers a) N)) :
    ∃ P : Submodule R N, P.FG ∧ ∀ y : N, ∃ k : ℕ, a ^ k • y ∈ P := by
  let p := Submonoid.powers a
  let f := LocalizedModule.mkLinearMap p N
  obtain ⟨t, htfin, htspan⟩ := Submodule.fg_def.mp (Module.finite_def.mp h)
  choose ms hms using IsLocalizedModule.mk'_surjective p f
  let P := Submodule.span R ((fun x ↦ (ms x).1) '' t)
  have hP : P.localized' (Localization.Away a) p f = ⊤ := by
    rw [eq_top_iff, ← htspan, Submodule.span_le]
    exact fun x hx ↦ ⟨(ms x).1, Submodule.subset_span ⟨x, hx, rfl⟩, (ms x).2, hms x⟩
  refine ⟨P, Submodule.fg_span (htfin.image _), fun y ↦ ?_⟩
  have hy : f y ∈ P.localized₀ p f := by
    rw [← Submodule.restrictScalars_localized' (S := Localization.Away a), hP]
    trivial
  obtain ⟨w, hw, ⟨_, j, rfl⟩, hc⟩ := hy
  rw [IsLocalizedModule.mk'_eq_iff] at hc
  obtain ⟨⟨_, i, rfl⟩, hd⟩ := (IsLocalizedModule.eq_iff_exists p f).mp
    (show f (a ^ j • y) = f w from (map_smul f _ _).trans hc.symm)
  replace hd : a ^ i • a ^ j • y = a ^ i • w := hd
  exact ⟨i + j, by rw [pow_add, mul_smul, hd]; exact P.smul_mem _ hw⟩

/-! ### Finiteness of the localized module -/

/-- If the sheaf associated to `M` is of finite type on an open containing `D(a)`, then `M_a` is
finite over `R_a`. -/
theorem module_finite_localizedModule_of_isFiniteType {R : CommRingCat.{u}}
    (M : ModuleCat.{u} R) (a : R) (U : (Spec R).Opens)
    (hU : PrimeSpectrum.basicOpen a ≤ U) (h : ((tilde M).restrict U.ι).IsFiniteType) :
    Module.Finite (Localization.Away a) (LocalizedModule (Submonoid.powers a) M) := by
  have hle : specBasicOpen (R : Type u) a ≤ U := hU
  have hOI : IsOpenImmersion ((Spec R).homOfLE hle) :=
    AlgebraicGeometry.instIsOpenImmersionHomOfLE (Spec R) hle
  have h1 : (((tilde M).restrict U.ι).restrict ((Spec R).homOfLE hle)).IsFiniteType :=
    isFiniteType_restrict ((Spec R).homOfLE hle) ((tilde M).restrict U.ι)
  have hcomp : (specBasicOpen (R : Type u) a).ι = (Spec R).homOfLE hle ≫ U.ι :=
    (Scheme.homOfLE_ι (Spec R) hle).symm
  have e1 : (tilde M).restrict (specBasicOpen (R : Type u) a).ι ≅
      ((tilde M).restrict U.ι).restrict ((Spec R).homOfLE hle) :=
    (Scheme.Modules.restrictFunctorCongr hcomp).app (tilde M) ≪≫
      (Scheme.Modules.restrictFunctorComp ((Spec R).homOfLE hle) U.ι).app (tilde M)
  have h2 : ((tilde M).restrict (specBasicOpen (R : Type u) a).ι).IsFiniteType :=
    DCAG.SheafOfModules.isFiniteType_of_iso.{u} e1.symm
  have h3 : ((AlgebraicGeometry.specBasicOpenModulesEquiv (R : Type u) a).functor.obj
      ((tilde M).restrict (specBasicOpen (R : Type u) a).ι)).IsFiniteType :=
    @isFiniteType_restrict _ ((specBasicOpen (R : Type u) a).toScheme)
      (AlgebraicGeometry.basicOpenIsoSpecAway (R := R) a).inv
      (@IsOpenImmersion.of_isIso _ _ _ (Iso.isIso_inv _))
      ((tilde M).restrict (specBasicOpen (R : Type u) a).ι) h2
  refine (tilde_isFiniteType_iff (R := CommRingCat.of (Localization.Away a))
    (ModuleCat.of (Localization.Away a)
      (LocalizedModule (Submonoid.powers a) (M : Type u)))).mp ?_
  exact DCAG.SheafOfModules.isFiniteType_of_iso.{u}
    (AlgebraicGeometry.tildeRestrictBasicOpenIso (R : Type u) (M : Type u) a)

/-! ### Surjectivity on sections over a standard open -/

/-- A point of an open of `Spec R` has a basic open neighbourhood in it. -/
private theorem exists_basicOpen_le {R : CommRingCat.{u}} (y : Spec R) (G : (Spec R).Opens)
    (hy : y ∈ G) :
    ∃ (b : R) (V : (Spec R).Opens), V = PrimeSpectrum.basicOpen b ∧ y ∈ V ∧ V ≤ G := by
  obtain ⟨-, ⟨-, ⟨b, rfl⟩, rfl⟩, hyb, hbG⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hy G.2
  exact ⟨b, PrimeSpectrum.basicOpen b, rfl, hyb, hbG⟩

/-- Let `φ : K ⟶ H` be a morphism of modules on `Spec R` with `H` quasi-coherent, and let `V = D(b)`
be contained in `D(c)`. If for every global section `y` of `H` some `c ^ k • y` lies in the image of
`φ`, then `φ` is surjective on sections over `V`. -/
theorem surjective_app_of_eq_basicOpen {R : CommRingCat.{u}} {K H : (Spec R).Modules}
    [H.IsQuasicoherent] (φ : K ⟶ H) (b c : R) {V : (Spec R).Opens}
    (hV : V = PrimeSpectrum.basicOpen b) (hVc : V ≤ PrimeSpectrum.basicOpen c)
    (hgen : ∀ y : Γ(H, ⊤), ∃ k : ℕ, c ^ k • y ∈ Set.range (φ.app ⊤)) :
    Function.Surjective (φ.app V) := by
  have := specIsLocalizedModule H b hV
  intro z
  obtain ⟨⟨y, _, m, rfl⟩, hs⟩ := IsLocalizedModule.surj (Submonoid.powers b)
    (specRestrictₗ H (le_top (a := V))) z
  replace hs : b ^ m • z = H.presheaf.map (homOfLE (le_top (a := V))).op y := hs
  obtain ⟨k, w, hw⟩ := hgen y
  have hunit (M : (Spec R).Modules) :
      IsUnit (algebraMap R (Module.End R Γ(M, V)) (c ^ k * b ^ m)) := by
    rw [map_mul, map_pow, map_pow]
    exact ((Scheme.Modules.isUnit_algebraMap_end_of_le_basicOpen c hVc).pow k).mul
      ((Scheme.Modules.isUnit_algebraMap_end_of_le_basicOpen b hV.le).pow m)
  obtain ⟨x, hx⟩ := ((Module.End.isUnit_iff _).mp (hunit K)).2
    (K.presheaf.map (homOfLE (le_top (a := V))).op w)
  refine ⟨x, ((Module.End.isUnit_iff _).mp (hunit H)).1 ?_⟩
  calc (c ^ k * b ^ m) • φ.app V x = φ.app V ((c ^ k * b ^ m) • x) := by
        rw [Scheme.Modules.smul_Spec_def, Scheme.Modules.smul_Spec_def, Scheme.Modules.Hom.app_smul]
    _ = φ.app V (K.presheaf.map (homOfLE (le_top (a := V))).op w) := congrArg _ hx
    _ = H.presheaf.map (homOfLE (le_top (a := V))).op (c ^ k • y) := by rw [app_map, hw]
    _ = (c ^ k * b ^ m) • z := by rw [Scheme.Modules.map_smul_Spec, ← hs, mul_smul]

/-! ### The local isomorphism criterion -/

/-- Restriction along an open immersion preserves monomorphisms. -/
theorem mono_restrictFunctor_map {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {M N : Y.Modules} (φ : M ⟶ N) [Mono φ] :
    Mono ((Scheme.Modules.restrictFunctor f).map φ) := by
  apply Functor.mono_of_mono_map (F := Scheme.Modules.toPresheaf X)
  have hall : ∀ W, Mono (((Scheme.Modules.toPresheaf X).map
      ((Scheme.Modules.restrictFunctor f).map φ)).app W) := fun W ↦ by
    rw [AddCommGrpCat.mono_iff_injective]
    exact injective_app_of_mono φ _
  exact NatTrans.mono_of_mono_app _

/-- Let `φ : K ⟶ H` be a monomorphism of modules on `Spec R` with `H` quasi-coherent, and let `U` be
covered by the basic opens `D(a i)`. If for every global section `y` of `H` and every `i` some `a i
^ k • y` lies in the image of `φ`, then `φ` is an isomorphism on `U`. -/
theorem isIso_restrictFunctor_map_of_pow_smul_mem_range {R : CommRingCat.{u}}
    {K H : (Spec R).Modules} [H.IsQuasicoherent] (φ : K ⟶ H) [Mono φ] (U : (Spec R).Opens)
    {ι : Type*} (a : ι → R) (hcover : U ≤ ⨆ i, PrimeSpectrum.basicOpen (a i))
    (hgen : ∀ (i : ι) (y : Γ(H, ⊤)), ∃ k : ℕ, a i ^ k • y ∈ Set.range (φ.app ⊤)) :
    IsIso ((Scheme.Modules.restrictFunctor U.ι).map φ) := by
  have hmono : Mono ((Scheme.Modules.restrictFunctor U.ι).map φ) :=
    mono_restrictFunctor_map U.ι φ
  refine isIso_of_mono_of_locallySurjective _ ?_
  intro W s x hx
  have hximg : U.ι x ∈ U.ι ''ᵁ W := by
    have h : x ∈ U.ι ⁻¹ᵁ (U.ι ''ᵁ W) := by rw [Scheme.Hom.preimage_image_eq]; exact hx
    exact h
  have hxU : U.ι x ∈ U := by
    have h : U.ι x ∈ U.ι.opensRange := ⟨x, rfl⟩
    rwa [Scheme.Opens.opensRange_ι] at h
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcover hxU)
  obtain ⟨b, V, hVb, hxV, hVsub⟩ := exists_basicOpen_le (U.ι x)
    ((U.ι ''ᵁ W) ⊓ PrimeSpectrum.basicOpen (a i)) ⟨hximg, hi⟩
  have hWU : U.ι ''ᵁ W ≤ U :=
    (U.ι.image_le_opensRange W).trans (Scheme.Opens.opensRange_ι U).le
  have hVU : V ≤ U := le_trans (le_trans hVsub inf_le_left) hWU
  have himg : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr hVU]
  refine ⟨U.ι ⁻¹ᵁ V, fun y hy ↦ ?_, hxV, ?_⟩
  · have h : y ∈ U.ι ⁻¹ᵁ (U.ι ''ᵁ W) := (le_trans hVsub inf_le_left) hy
    rwa [Scheme.Hom.preimage_image_eq] at h
  · have hsurj : Function.Surjective
        (φ.app (U.ι ''ᵁ (U.ι ⁻¹ᵁ V))) := by
      refine surjective_app_of_eq_basicOpen φ b (a i) (himg.trans hVb) ?_ (hgen i)
      exact le_trans (le_of_eq himg) (le_trans hVsub inf_le_right)
    exact hsurj _

/-! ### Standard open covers of a quasi-compact open -/

/-- A quasi-compact open of `Spec R` is the union of finitely many basic opens. -/
theorem exists_finite_basicOpen_cover_of_isCompact' {R : CommRingCat.{u}} (U : (Spec R).Opens)
    (hU : IsCompact U.1) :
    ∃ (ι : Type u) (_ : Finite ι) (a : ι → R),
      (∀ i, PrimeSpectrum.basicOpen (a i) ≤ U) ∧ U ≤ ⨆ i, PrimeSpectrum.basicOpen (a i) := by
  classical
  have hsub : U.1 ⊆ ⋃ VV : {V : (Spec R).Opens //
      (∃ b : R, V = PrimeSpectrum.basicOpen b) ∧ V ≤ U}, (VV.1 : Set (Spec R)) := by
    intro y hy
    obtain ⟨b, V, hVb, hyV, hVU⟩ := exists_basicOpen_le y U hy
    exact Set.mem_iUnion.mpr ⟨⟨V, ⟨b, hVb⟩, hVU⟩, hyV⟩
  obtain ⟨t, ht⟩ := hU.elim_finite_subcover
    (fun VV : {V : (Spec R).Opens // (∃ b : R, V = PrimeSpectrum.basicOpen b) ∧ V ≤ U} ↦
      (VV.1 : Set (Spec R))) (fun VV ↦ VV.1.2) hsub
  choose b hb using fun VV : {V : (Spec R).Opens //
    (∃ b : R, V = PrimeSpectrum.basicOpen b) ∧ V ≤ U} ↦ VV.2.1
  refine ⟨{VV : {V : (Spec R).Opens // (∃ b : R, V = PrimeSpectrum.basicOpen b) ∧ V ≤ U} //
    VV ∈ t}, inferInstance, fun i ↦ b i.1, fun i ↦ ?_, fun y hy ↦ ?_⟩
  · rw [← hb i.1]
    exact i.1.2.2
  · obtain ⟨VV, hVVt, hyVV⟩ := Set.mem_iUnion₂.mp (ht hy)
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨VV, hVVt⟩, ?_⟩
    rw [← hb VV]
    exact hyVV

/-! ### Comparison maps on global sections -/

/-- The map from a module to the sections of the associated sheaf is natural. -/
private theorem tildeMap_app_toOpen {R : CommRingCat.{u}} {M N : ModuleCat.{u} R} (f : M ⟶ N)
    (V : (Spec R).Opens) (x : M) :
    (tilde.map f).app V (tilde.toOpen M V x) = tilde.toOpen N V (f x) :=
  congr($(tilde.toOpen_map_app f V) x)

/-- The counit of the adjunction between modules and quasi-coherent sheaves on `Spec R` is inverse
to the map from `Γ(M, ⊤)` to the global sections of the associated sheaf. -/
private theorem fromTildeΓ_app_top_toOpen {R : CommRingCat.{u}} (M : (Spec R).Modules)
    (x : Γ(M, ⊤)) : M.fromTildeΓ.app ⊤ (tilde.toOpen _ ⊤ x) = x := by
  have h : tilde.toOpen ((modulesSpecToSheaf.obj M).presheaf.obj (op ⊤)) ⊤ ≫
      (modulesSpecToSheaf.map M.fromTildeΓ).1.app (op ⊤) = 𝟙 _ := by
    rw [Scheme.Modules.toOpen_fromTildeΓ_app]
    exact (modulesSpecToSheaf.obj M).1.map_id _
  exact congr($h x)

/-- The subobject given by a monomorphism from a quasi-coherent module of finite type is
quasi-coherent and of finite type. -/
private theorem subobject_mk_isQuasicoherent_and_isFiniteType {X : Scheme.{u}} {A H : X.Modules}
    (f : A ⟶ H) [Mono f] [A.IsQuasicoherent] (hA : A.IsFiniteType) :
    ((Subobject.mk f : Subobject H) : X.Modules).IsQuasicoherent ∧
      ((Subobject.mk f : Subobject H) : X.Modules).IsFiniteType :=
  ⟨(SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      (Subobject.underlyingIso f).symm inferInstance,
    DCAG.SheafOfModules.isFiniteType_of_iso.{u} (Subobject.underlyingIso f).symm⟩

/-! ### The spectrum of a ring -/

/-- Let `H` be a module on `Spec R` that is of finite type on an open `U`, and let `a i` be finitely
many elements whose basic opens lie in `U`. The module of global sections of `H` has a finitely
generated submodule that contains, for all `i` and `y`, some `a i ^ k • y`. -/
private theorem exists_fg_submodule_of_isFiniteType_restrict {R : CommRingCat.{u}}
    (H : (Spec R).Modules) [H.IsQuasicoherent] (U : (Spec R).Opens) [(H.restrict U.ι).IsFiniteType]
    {ι : Type*} [Finite ι] (a : ι → R) (ha : ∀ i, PrimeSpectrum.basicOpen (a i) ≤ U) :
    ∃ Q : Submodule R (moduleSpecΓFunctor.obj H), Q.FG ∧ ∀ i y, ∃ k : ℕ, a i ^ k • y ∈ Q := by
  have hft : ((tilde (moduleSpecΓFunctor.obj H)).restrict U.ι).IsFiniteType :=
    DCAG.SheafOfModules.isFiniteType_of_iso.{u}
      ((Scheme.Modules.restrictFunctor U.ι).mapIso (asIso H.fromTildeΓ)).symm
  choose P hPfg hP using fun i ↦ exists_fg_forall_exists_pow_smul_mem (a i)
    (module_finite_localizedModule_of_isFiniteType _ (a i) U (ha i) hft)
  exact ⟨⨆ i, P i, Submodule.fg_iSup P hPfg, fun i y ↦ (hP i y).imp fun _ h ↦ le_iSup P i h⟩

/-- The image of a section under a monomorphism is in the image of the inclusion of the subobject
given by the monomorphism. -/
private theorem app_mem_range_mk_arrow_app {X : Scheme.{u}} {A H : X.Modules} (f : A ⟶ H) [Mono f]
    (U : X.Opens) (x : Γ(A, U)) : f.app U x ∈ Set.range ((Subobject.mk f).arrow.app U) :=
  ⟨(Subobject.underlyingIso f).inv.app U x,
    congr($(congrArg (fun g : A ⟶ H ↦ g.app U) (Subobject.underlyingIso_arrow f)) x)⟩

/-- Let `H` be a quasi-coherent module on `Spec R` and `U` a quasi-compact open on which `H` is of
finite type. Then `H` has a quasi-coherent subobject of finite type whose inclusion is an
isomorphism on `U`. -/
theorem exists_finiteTypeQuasicoherentSubobject_isIso_restrict_of_spec
    {R : CommRingCat.{u}} (H : (Spec R).Modules) [H.IsQuasicoherent]
    (U : (Spec R).Opens) (hU : IsCompact U.1) [(H.restrict U.ι).IsFiniteType] :
    ∃ K : CategoryTheory.Subobject H, (K : (Spec R).Modules).IsQuasicoherent ∧
      (K : (Spec R).Modules).IsFiniteType ∧
      CategoryTheory.IsIso ((Scheme.Modules.restrictFunctor U.ι).map K.arrow) := by
  obtain ⟨ι, _, a, ha, hU'⟩ := exists_finite_basicOpen_cover_of_isCompact' U hU
  obtain ⟨Q, hQ, hQa⟩ := exists_fg_submodule_of_isFiniteType_restrict H U a ha
  let q := ModuleCat.ofHom Q.subtype
  have : Mono q := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
  have : Mono (tilde.map q) := inferInstanceAs (Mono ((tilde.functor R).map q))
  let ε : tilde (moduleSpecΓFunctor.obj H) ⟶ H := H.fromTildeΓ
  have : IsIso ε := inferInstanceAs (IsIso H.fromTildeΓ)
  let φ : tilde (ModuleCat.of R Q) ⟶ H := tilde.map q ≫ ε
  have : Mono φ := mono_comp _ _
  obtain ⟨hqc, hft⟩ := subobject_mk_isQuasicoherent_and_isFiniteType φ
    ((tilde_isFiniteType_iff (ModuleCat.of R Q)).mpr (Module.Finite.iff_fg.mpr hQ))
  refine ⟨Subobject.mk φ, hqc, hft,
    isIso_restrictFunctor_map_of_pow_smul_mem_range _ U a hU' fun i y ↦ ?_⟩
  obtain ⟨k, hk⟩ := hQa i y
  refine ⟨k, ?_⟩
  have h := app_mem_range_mk_arrow_app φ ⊤ (tilde.toOpen (ModuleCat.of R Q) ⊤ ⟨a i ^ k • y, hk⟩)
  rwa [show φ.app ⊤ (tilde.toOpen (ModuleCat.of R Q) ⊤ ⟨a i ^ k • y, hk⟩) = a i ^ k • y from
    (congrArg _ (tildeMap_app_toOpen q ⊤ _)).trans (fromTildeΓ_app_top_toOpen H _)] at h

/-! ### Transport along an isomorphism of schemes -/

/-- An isomorphism of schemes restricts to an isomorphism of an open with its image. -/
private theorem exists_iso_opens_ι_comp {Z W : Scheme.{u}} (e : Z ≅ W)
    [IsOpenImmersion e.hom] (U : Z.Opens) :
    ∃ κ : (U : Scheme.{u}) ≅ (e.hom ''ᵁ U : Scheme.{u}),
      κ.hom ≫ (e.hom ''ᵁ U).ι = U.ι ≫ e.hom := by
  have hrange : Set.range (U.ι ≫ e.hom).base = Set.range (e.hom ''ᵁ U).ι.base := by
    simp [Set.range_comp, Scheme.Opens.range_ι]
  exact ⟨_, IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrange⟩

/-- Finiteness of the restriction of a module to an open is invariant under isomorphisms of schemes.
-/
private theorem isFiniteType_restrict_image_of_iso {Z W : Scheme.{u}} (e : Z ≅ W)
    [IsOpenImmersion e.hom] [IsOpenImmersion e.inv] (H : Z.Modules) (U : Z.Opens)
    (h : (H.restrict U.ι).IsFiniteType) :
    (((Scheme.Modules.restrictFunctor e.inv).obj H).restrict (e.hom ''ᵁ U).ι).IsFiniteType := by
  obtain ⟨κ, hκfac⟩ := exists_iso_opens_ι_comp e U
  have hOIκi : IsOpenImmersion κ.inv := IsOpenImmersion.of_isIso _
  have h' : κ.hom ≫ (e.hom ''ᵁ U).ι ≫ e.inv = U.ι := by
    rw [← Category.assoc, hκfac, Category.assoc, e.hom_inv_id, Category.comp_id]
  have hfac2 : (e.hom ''ᵁ U).ι ≫ e.inv = κ.inv ≫ U.ι := by
    rw [← h', Iso.inv_hom_id_assoc]
  have hres : ((H.restrict U.ι).restrict κ.inv).IsFiniteType :=
    isFiniteType_restrict κ.inv (H.restrict U.ι)
  have iso : ((Scheme.Modules.restrictFunctor e.inv).obj H).restrict (e.hom ''ᵁ U).ι ≅
      (H.restrict U.ι).restrict κ.inv :=
    ((Scheme.Modules.restrictFunctorComp (e.hom ''ᵁ U).ι e.inv).app H).symm ≪≫
      (Scheme.Modules.restrictFunctorCongr hfac2).app H ≪≫
      (Scheme.Modules.restrictFunctorComp κ.inv U.ι).app H
  exact DCAG.SheafOfModules.isFiniteType_of_iso.{u} iso.symm

/-- The restriction along an isomorphism `e` of a morphism that is an isomorphism on the image of
`U` is an isomorphism on `U`. -/
private theorem isIso_restrict_restrict {Z W : Scheme.{u}} (e : Z ≅ W) {A B : W.Modules}
    (p : A ⟶ B) (U : Z.Opens)
    [IsIso ((Scheme.Modules.restrictFunctor (e.hom ''ᵁ U).ι).map p)] :
    IsIso ((Scheme.Modules.restrictFunctor U.ι).map
      ((Scheme.Modules.restrictFunctor e.hom).map p)) := by
  obtain ⟨κ, hκ⟩ := exists_iso_opens_ι_comp e U
  let α : Scheme.Modules.restrictFunctor e.hom ⋙ Scheme.Modules.restrictFunctor U.ι ≅
      Scheme.Modules.restrictFunctor (e.hom ''ᵁ U).ι ⋙ Scheme.Modules.restrictFunctor κ.hom :=
    (Scheme.Modules.restrictFunctorComp U.ι e.hom).symm ≪≫
      Scheme.Modules.restrictFunctorCongr hκ.symm ≪≫
      Scheme.Modules.restrictFunctorComp κ.hom (e.hom ''ᵁ U).ι
  exact (NatIso.isIso_map_iff α p).mpr
    (inferInstanceAs (IsIso ((Scheme.Modules.restrictFunctor κ.hom).map _)))

/-- The statement for an open of a scheme follows from that for its image under an isomorphism. -/
private theorem transport_along_iso {Z W : Scheme.{u}} (e : Z ≅ W)
    [IsOpenImmersion e.hom] [IsOpenImmersion e.inv] (H : Z.Modules) (U : Z.Opens)
    (K' : Subobject ((Scheme.Modules.restrictFunctor e.inv).obj H))
    (hqc : (K' : W.Modules).IsQuasicoherent) (hft : (K' : W.Modules).IsFiniteType)
    (hiso : IsIso ((Scheme.Modules.restrictFunctor (e.hom ''ᵁ U).ι).map K'.arrow)) :
    ∃ K : Subobject H, (K : Z.Modules).IsQuasicoherent ∧ (K : Z.Modules).IsFiniteType ∧
      IsIso ((Scheme.Modules.restrictFunctor U.ι).map K.arrow) := by
  let η : Scheme.Modules.restrictFunctor e.inv ⋙ Scheme.Modules.restrictFunctor e.hom ≅
      𝟭 Z.Modules :=
    (Scheme.Modules.restrictFunctorComp e.hom e.inv).symm ≪≫
      Scheme.Modules.restrictFunctorCongr e.hom_inv_id ≪≫ Scheme.Modules.restrictFunctorId
  let p := (Scheme.Modules.restrictFunctor e.hom).map K'.arrow
  let ψ : (Scheme.Modules.restrictFunctor e.hom).obj (K' : W.Modules) ⟶ H := p ≫ (η.app H).hom
  have : Mono p := mono_restrictFunctor_map e.hom K'.arrow
  have : Mono ψ := mono_comp _ _
  have : IsIso ((Scheme.Modules.restrictFunctor U.ι).map p) := isIso_restrict_restrict e K'.arrow U
  obtain ⟨hqc', hft'⟩ := subobject_mk_isQuasicoherent_and_isFiniteType ψ
    (isFiniteType_restrict e.hom (K' : W.Modules))
  refine ⟨Subobject.mk ψ, hqc', hft', ?_⟩
  rw [← Subobject.underlyingIso_hom_comp_eq_mk ψ, Functor.map_comp,
    show (Scheme.Modules.restrictFunctor U.ι).map ψ = _ from Functor.map_comp _ _ _]
  infer_instance

/-- Let `H` be a quasi-coherent module on an affine scheme and `U` a quasi-compact open on which `H`
is of finite type. Then `H` has a quasi-coherent subobject of finite type whose inclusion is an
isomorphism on `U`. -/
theorem exists_finiteTypeQuasicoherentSubobject_isIso_restrict_of_isAffine
    {Z : Scheme.{u}} [IsAffine Z] (H : Z.Modules) [H.IsQuasicoherent]
    (U : Z.Opens) (hU : IsCompact U.1) [(H.restrict U.ι).IsFiniteType] :
    ∃ K : CategoryTheory.Subobject H, (K : Z.Modules).IsQuasicoherent ∧
      (K : Z.Modules).IsFiniteType ∧
      CategoryTheory.IsIso ((Scheme.Modules.restrictFunctor U.ι).map K.arrow) := by
  have hOIh : IsOpenImmersion Z.isoSpec.hom := IsOpenImmersion.of_isIso _
  have hOIi : IsOpenImmersion Z.isoSpec.inv := IsOpenImmersion.of_isIso _
  have hcont : Continuous Z.isoSpec.hom.base := Z.isoSpec.hom.base.hom.continuous
  have hU'c : IsCompact (Z.isoSpec.hom ''ᵁ U).1 := hU.image hcont
  have hqc' : ((Scheme.Modules.restrictFunctor Z.isoSpec.inv).obj H).IsQuasicoherent :=
    inferInstance
  have hft' : (((Scheme.Modules.restrictFunctor Z.isoSpec.inv).obj H).restrict
      (Z.isoSpec.hom ''ᵁ U).ι).IsFiniteType :=
    isFiniteType_restrict_image_of_iso Z.isoSpec H U inferInstance
  obtain ⟨K', hqc, hft, hiso⟩ :=
    exists_finiteTypeQuasicoherentSubobject_isIso_restrict_of_spec
      ((Scheme.Modules.restrictFunctor Z.isoSpec.inv).obj H) (Z.isoSpec.hom ''ᵁ U) hU'c
  exact transport_along_iso Z.isoSpec H U K' hqc hft hiso

end AlgebraicGeometry
