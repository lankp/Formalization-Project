/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/FiniteTypeSubobjectExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.CohomologyOfSchemes.IntegralReduction.Transport
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentLocal
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.AffineCoverOfOpen
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeSubobjectAffine
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.QuasiCoherentExtension
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.SubsheafGlueProperties
public import SchemeTheory.PropertiesOfSchemes.RestrictLocality

/-!
# Extension of quasi-coherent submodules of finite type

## Main results

* `AlgebraicGeometry.exists_finiteTypeQuasicoherentSubobject_extension`: let `F` be a quasi-coherent
  module on a quasi-compact and quasi-separated scheme and `U` a quasi-compact open. Every
  quasi-coherent submodule of finite type of `F|_U` extends to one of `F` ([Stacks, Tag 01PF]).

## References

* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
* [Stacks Project, Tag 01PE](https://stacks.math.columbia.edu/tag/01PE)
* [Stacks Project, Tag 01PB](https://stacks.math.columbia.edu/tag/01PB)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open DCAG.AlgebraicGeometry.Subsheaf
open DCAG.AlgebraicGeometry.CoherentTFAE

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}} {M A : X.Modules}

/-! ### Open immersions with the same image -/

/-- The restriction of a restriction is the restriction along the composite. -/
private noncomputable def restrictCompIso (M : X.Modules) {Y Z : Scheme.{u}} (f : Y ⟶ X)
    [IsOpenImmersion f] (h : Z ⟶ Y) [IsOpenImmersion h] :
    (M.restrict f).restrict h ≅ M.restrict (h ≫ f) :=
  ((Scheme.Modules.restrictFunctorComp h f).app M).symm

/-- Restrictions along two open immersions with the same image agree up to the isomorphism of their
sources. -/
private noncomputable def restrictRangeEqIso {Y Z : Scheme.{u}} (M : X.Modules)
    (f : Y ⟶ X) (g : Z ⟶ X) [IsOpenImmersion f] [IsOpenImmersion g]
    (hr : Set.range f.base = Set.range g.base) :
    M.restrict f ≅ (M.restrict g).restrict (IsOpenImmersion.isoOfRangeEq f g hr).hom :=
  ((Scheme.Modules.restrictFunctorCongr
      (IsOpenImmersion.isoOfRangeEq_hom_fac f g hr)).app M).symm ≪≫
    (Scheme.Modules.restrictFunctorComp (IsOpenImmersion.isoOfRangeEq f g hr).hom g).app M

/-- Finiteness of a restriction depends only on the image of the open immersion. -/
private theorem isFiniteType_restrict_of_range_eq {Y Z : Scheme.{u}} (M : X.Modules)
    (f : Y ⟶ X) (g : Z ⟶ X) [IsOpenImmersion f] [IsOpenImmersion g]
    (hr : Set.range f.base = Set.range g.base) (h : (M.restrict g).IsFiniteType) :
    (M.restrict f).IsFiniteType := by
  have hinst := h
  have hκ : IsOpenImmersion (IsOpenImmersion.isoOfRangeEq f g hr).hom :=
    IsOpenImmersion.of_isIso _
  have h1 : ((M.restrict g).restrict (IsOpenImmersion.isoOfRangeEq f g hr).hom).IsFiniteType :=
    DCAG.AlgebraicGeometry.CoherentTFAE.isFiniteType_restrict _ _
  exact DCAG.SheafOfModules.isFiniteType_of_iso.{u} (restrictRangeEqIso M f g hr).symm

/-- Quasi-coherence of a restriction depends only on the image of the open immersion. -/
private theorem isQuasicoherent_restrict_of_range_eq {Y Z : Scheme.{u}} (M : X.Modules)
    (f : Y ⟶ X) (g : Z ⟶ X) [IsOpenImmersion f] [IsOpenImmersion g]
    (hr : Set.range f.base = Set.range g.base) (h : (M.restrict g).IsQuasicoherent) :
    (M.restrict f).IsQuasicoherent := by
  have hinst := h
  have hκ : IsOpenImmersion (IsOpenImmersion.isoOfRangeEq f g hr).hom :=
    IsOpenImmersion.of_isIso _
  have h1 : ((M.restrict g).restrict (IsOpenImmersion.isoOfRangeEq f g hr).hom).IsQuasicoherent :=
    inferInstance
  exact (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso
    (restrictRangeEqIso M f g hr).symm h1

/-! ### Opens of an open subscheme -/

/-- The image in `X` of the preimage of `T` in `V` is `T ⊓ V`. -/
private theorem image_pre_eq_inf (V T : X.Opens) : V.ι ''ᵁ pre V T = T ⊓ V := by
  ext x
  exact ⟨by rintro ⟨y, hy, rfl⟩; exact ⟨hy, y.2⟩, fun ⟨hxT, hxV⟩ ↦ ⟨⟨x, hxV⟩, hxT, rfl⟩⟩

/-- The inclusion in `X` of the preimage of `T` in `V` has the same image as that of `T ⊓ V`. -/
private theorem range_pre_ι_comp (V T : X.Opens) :
    Set.range ((pre V T).ι ≫ V.ι).base = Set.range ((T ⊓ V : X.Opens)).ι.base := by
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Scheme.Opens.range_ι, Set.range_comp,
    ← image_pre_eq_inf V T]
  simp

/-- A module that is of finite type on `W` is so on the preimage of `W` in `V`. -/
private theorem isFiniteType_restrict_pre_of_restrict (N : X.Modules) (V W : X.Opens)
    [(N.restrict W.ι).IsFiniteType] : ((N.restrict V.ι).restrict (pre V W).ι).IsFiniteType := by
  have hft1 : ((N.restrict W.ι).restrict (pre W V).ι).IsFiniteType :=
    DCAG.AlgebraicGeometry.CoherentTFAE.isFiniteType_restrict (pre W V).ι (N.restrict W.ι)
  have hft2 : (N.restrict ((pre W V).ι ≫ W.ι)).IsFiniteType :=
    DCAG.SheafOfModules.isFiniteType_of_iso.{u} (restrictCompIso N W.ι (pre W V).ι)
  have hft3 : (N.restrict ((pre V W).ι ≫ V.ι)).IsFiniteType :=
    isFiniteType_restrict_of_range_eq N _ _
      (by rw [range_pre_ι_comp, range_pre_ι_comp, inf_comm]) hft2
  exact DCAG.SheafOfModules.isFiniteType_of_iso.{u} (restrictCompIso N V.ι (pre V W).ι).symm

/-- A module that is quasi-coherent on `W` is so on the preimage of `W` in `V`. -/
private theorem isQuasicoherent_restrict_pre_of_restrict (N : X.Modules) (V W : X.Opens)
    (h : (N.restrict W.ι).IsQuasicoherent) :
    ((N.restrict V.ι).restrict (pre V W).ι).IsQuasicoherent := by
  have hq1 : ((N.restrict W.ι).restrict (pre W V).ι).IsQuasicoherent := inferInstance
  have hq2 : (N.restrict ((pre W V).ι ≫ W.ι)).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (pre W V).toScheme.ringCatSheaf).prop_of_iso
      (restrictCompIso N W.ι (pre W V).ι) hq1
  have hq3 : (N.restrict ((pre V W).ι ≫ V.ι)).IsQuasicoherent :=
    isQuasicoherent_restrict_of_range_eq N _ _
      (by rw [range_pre_ι_comp, range_pre_ι_comp, inf_comm]) hq2
  exact (SheafOfModules.isQuasicoherent (pre V W).toScheme.ringCatSheaf).prop_of_iso
    (restrictCompIso N V.ι (pre V W).ι).symm hq3

/-- The preimages in `Y` of two opens with union `Y` cover `Y`. -/
private theorem pre_sup_eq_top {W V Y : X.Opens} (hWV : W ⊔ V = Y) : pre Y W ⊔ pre Y V = ⊤ := by
  refine top_le_iff.1 fun y _ ↦ ?_
  have hy : y.1 ∈ W ⊔ V := hWV ▸ y.2
  exact hy

/-! ### Comparing two submodules over an open -/

/-- The range of the inclusion of a submodule is the submodule. -/
private theorem mem_rangeObj_modι (N : SheafOfModules.Submodule M) (T : X.Opens) (s : Γ(M, T)) :
    s ∈ rangeObj (modι N) T ↔ s ∈ N.obj (op T) := by
  refine ⟨fun hs ↦ ?_, fun hs ↦ mem_rangeObj.mpr ⟨mkSection N s hs, rfl⟩⟩
  obtain ⟨w, hw⟩ := mem_rangeObj.mp hs
  rw [← hw]
  exact mem_modι_app N T w

/-- A monomorphism that is an isomorphism on `W` is surjective on sections over the opens of `W`. -/
private theorem mem_rangeObj_of_isIso_restrict (a : A ⟶ M) (W : X.Opens)
    (h : IsIso ((Scheme.Modules.restrictFunctor W.ι).map a)) {T : X.Opens} (hT : T ≤ W)
    (s : Γ(M, T)) : s ∈ rangeObj a T := by
  have hinst := h
  have hb : ∀ T' : W.toScheme.Opens, Function.Surjective (a.app (W.ι ''ᵁ T')) := by
    intro T'
    have h1 : IsIso (((Scheme.Modules.restrictFunctor W.ι).map a).app T') := inferInstance
    exact ((ConcreteCategory.isIso_iff_bijective _).mp h1).2
  have h3 := hb (pre W T)
  rw [image_pre_eq W hT] at h3
  exact mem_rangeObj.mpr (h3 s)

/-- Two monomorphisms into `M` that are isomorphic on `W` have the same range over the opens of `W`.
-/
private theorem rangeObj_eq_of_restrict_comp {A' : X.Modules} (a : A ⟶ M) (a' : A' ⟶ M)
    (W : X.Opens) (ψ : A'.restrict W.ι ≅ A.restrict W.ι)
    (hψ : ψ.hom ≫ (Scheme.Modules.restrictFunctor W.ι).map a =
      (Scheme.Modules.restrictFunctor W.ι).map a')
    {T : X.Opens} (hT : T ≤ W) : rangeObj a' T = rangeObj a T := by
  have key : ∀ T' : W.toScheme.Opens, rangeObj a' (W.ι ''ᵁ T') = rangeObj a (W.ι ''ᵁ T') := by
    intro T'
    have happ : ∀ x : Γ(A'.restrict W.ι, T'),
        a'.app (W.ι ''ᵁ T') x = a.app (W.ι ''ᵁ T') (ψ.hom.app T' x) := by
      intro x
      have h1 := congrArg (fun f : A'.restrict W.ι ⟶ M.restrict W.ι ↦ f.app T') hψ
      have h2 := congr($h1 x)
      simp only [Scheme.Modules.Hom.comp_app, comp_apply] at h2
      exact h2.symm
    have hinv : ∀ y : Γ(A.restrict W.ι, T'), ψ.hom.app T' (ψ.inv.app T' y) = y := by
      intro y
      have h3 := congrArg (fun f : A.restrict W.ι ⟶ A.restrict W.ι ↦ f.app T') ψ.inv_hom_id
      have h4 := congr($h3 y)
      simpa only [Scheme.Modules.Hom.comp_app, comp_apply, Scheme.Modules.Hom.id_app,
        id_apply] using h4
    refine SetLike.ext fun s ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
    · obtain ⟨x, hx⟩ := mem_rangeObj.mp hs
      exact mem_rangeObj.mpr ⟨ψ.hom.app T' x, (happ x).symm.trans hx⟩
    · obtain ⟨y, hy⟩ := mem_rangeObj.mp hs
      refine mem_rangeObj.mpr ⟨ψ.inv.app T' y, (happ (ψ.inv.app T' y)).trans ?_⟩
      exact (congrArg (fun z ↦ a.app (W.ι ''ᵁ T') z) (hinv y)).trans hy
  have h5 := key (pre W T)
  rwa [image_pre_eq W hT] at h5

/-- The inclusion of a submodule that is everything over the opens of `U` is an isomorphism on `U`.
-/
private theorem isIso_restrict_modι (N : SheafOfModules.Submodule M) (U : X.Opens)
    (h : ∀ T : X.Opens, T ≤ U → ∀ s : Γ(M, T), s ∈ N.obj (op T)) :
    IsIso ((Scheme.Modules.restrictFunctor U.ι).map (modι N)) := by
  refine isIso_of_bijective_app _ fun T ↦ ?_
  rw [app_restrict_map]
  refine ⟨fun x y hxy ↦ injective_app (modι N) _ hxy, fun y ↦ ?_⟩
  exact ⟨mkSection N y (h _ (U.ι_image_le T) y), rfl⟩

/-! ### Gluing -/

/-- Let `B` be contained in `C` over `W` and `C` in `B` over `V`. If `B` is of finite type on `W`
and `C` on `V`, then their intersection is of finite type on `W ⊔ V`. -/
private theorem isFiniteType_inter_restrict {W V Y : X.Opens} (hWV : W ⊔ V = Y)
    (B C : SheafOfModules.Submodule M)
    (h1 : ∀ T : X.Opens, T ≤ W → B.obj (op T) ≤ C.obj (op T))
    (h2 : ∀ T : X.Opens, T ≤ V → C.obj (op T) ≤ B.obj (op T))
    (hB : ((mod B).restrict W.ι).IsFiniteType)
    (hC : ((mod C).restrict V.ι).IsFiniteType) :
    ((mod (inter B C)).restrict Y.ι).IsFiniteType := by
  have hiW := isIso_restrict_inclusion_inf_left B C h1
  have hiV := isIso_restrict_inclusion_inf_right B C h2
  have hIW : ((mod (inter B C)).restrict W.ι).IsFiniteType := by
    have := hB
    exact DCAG.SheafOfModules.isFiniteType_of_iso.{u}
      (asIso ((Scheme.Modules.restrictFunctor W.ι).map
        (inclusion (N := inter B C) (N' := B) (fun _ ↦ inf_le_left)))).symm
  have hIV : ((mod (inter B C)).restrict V.ι).IsFiniteType := by
    have := hC
    exact DCAG.SheafOfModules.isFiniteType_of_iso.{u}
      (asIso ((Scheme.Modules.restrictFunctor V.ι).map
        (inclusion (N := inter B C) (N' := C) (fun _ ↦ inf_le_right)))).symm
  have hW3 := isFiniteType_restrict_pre_of_restrict (mod (inter B C)) Y W
  have hV3 := isFiniteType_restrict_pre_of_restrict (mod (inter B C)) Y V
  refine isFiniteType_of_iSup_eq_top _ (fun bb : Bool ↦ if bb then pre Y W else pre Y V) ?_ ?_
  · rw [iSup_bool_eq]
    simpa using pre_sup_eq_top hWV
  · intro bb
    cases bb
    · simpa using hV3
    · simpa using hW3

/-- Let `B` be contained in `C` over `W` and `C` in `B` over `V`. If `B` is quasi-coherent on `W`
and `C` on `V`, then their intersection is quasi-coherent on `W ⊔ V`. -/
private theorem isQuasicoherent_inter_restrict {W V Y : X.Opens} (hWV : W ⊔ V = Y)
    (B C : SheafOfModules.Submodule M)
    (h1 : ∀ T : X.Opens, T ≤ W → B.obj (op T) ≤ C.obj (op T))
    (h2 : ∀ T : X.Opens, T ≤ V → C.obj (op T) ≤ B.obj (op T))
    (hB : ((mod B).restrict W.ι).IsQuasicoherent)
    (hC : ((mod C).restrict V.ι).IsQuasicoherent) :
    ((mod (inter B C)).restrict Y.ι).IsQuasicoherent := by
  have hiW := isIso_restrict_inclusion_inf_left B C h1
  have hiV := isIso_restrict_inclusion_inf_right B C h2
  have hIW : ((mod (inter B C)).restrict W.ι).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent W.toScheme.ringCatSheaf).prop_of_iso
      (asIso ((Scheme.Modules.restrictFunctor W.ι).map
        (inclusion (N := inter B C) (N' := B) (fun _ ↦ inf_le_left)))).symm hB
  have hIV : ((mod (inter B C)).restrict V.ι).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent V.toScheme.ringCatSheaf).prop_of_iso
      (asIso ((Scheme.Modules.restrictFunctor V.ι).map
        (inclusion (N := inter B C) (N' := C) (fun _ ↦ inf_le_right)))).symm hC
  have hW3 := isQuasicoherent_restrict_pre_of_restrict (mod (inter B C)) Y W hIW
  have hV3 := isQuasicoherent_restrict_pre_of_restrict (mod (inter B C)) Y V hIV
  refine DCAG.Modules.isQuasicoherent_of_restrict _
    (fun bb : Bool ↦ if bb then pre Y W else pre Y V) ?_ ?_
  · rw [iSup_bool_eq]
    simpa using pre_sup_eq_top hWV
  · intro bb
    cases bb
    · simpa using hV3
    · simpa using hW3

/-! ### The two steps of the induction -/

/-- A submodule `N` of a quasi-coherent module that is quasi-coherent and of finite type on a
quasi-compact open `W` agrees on `W` with a quasi-coherent submodule. -/
private theorem exists_quasicoherentSubmodule_eq_of_le [QuasiSeparatedSpace X]
    (M : X.Modules) [M.IsQuasicoherent] (N : SheafOfModules.Submodule M)
    (W : X.Opens) (hW : IsCompact W.1)
    (hNqc : ((mod N).restrict W.ι).IsQuasicoherent)
    (hNft : ((mod N).restrict W.ι).IsFiniteType) :
    ∃ B : SheafOfModules.Submodule M, (mod B).IsQuasicoherent ∧
      ((mod B).restrict W.ι).IsFiniteType ∧
      ∀ T : X.Opens, T ≤ W → B.obj (op T) = N.obj (op T) := by
  have := quasiCompact_opens_ι hW
  let R := Scheme.Modules.restrictFunctor W.ι
  let φ := R.map (modι N)
  have : Mono φ := mono_restrictFunctor_map W.ι (modι N)
  let i := Subobject.underlyingIso φ
  obtain ⟨B, hBqc, e, he⟩ := exists_quasicoherentSubobject_restrict W.ι M (Subobject.mk φ)
    ((SheafOfModules.isQuasicoherent W.toScheme.ringCatSheaf).prop_of_iso i.symm hNqc)
  let ψ : (mod (ofMono B.arrow)).restrict W.ι ≅ (mod N).restrict W.ι :=
    (R.mapIso (isoOfMono B.arrow)).symm ≪≫ e ≪≫ i
  refine ⟨ofMono B.arrow, (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (isoOfMono B.arrow) hBqc, DCAG.SheafOfModules.isFiniteType_of_iso.{u} ψ.symm, fun T hT ↦ ?_⟩
  have hψ : ψ.hom ≫ φ = R.map (modι (ofMono B.arrow)) := by
    simp only [ψ, i, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Category.assoc,
      Subobject.underlyingIso_hom_comp_eq_mk]
    rw [he, ← Functor.map_comp, (Iso.inv_comp_eq _).mpr (isoOfMono_hom_comp B.arrow).symm]
  have h := rangeObj_eq_of_restrict_comp (modι N) (modι (ofMono B.arrow)) W ψ hψ hT
  refine SetLike.ext fun x : Γ(M, T) ↦ (mem_rangeObj_modι (ofMono B.arrow) T x).symm.trans ?_
  rw [h]
  exact mem_rangeObj_modι N T x

/-- Let `B` be a quasi-coherent submodule of `M`, of finite type on a quasi-compact open `W`, and
let `V` be an affine open. There is a submodule of `M`, quasi-coherent and of finite type on `V`,
that contains `B` over `W` and is contained in `B` over `V` ([EGA, I 9.4.3]). -/
private theorem exists_finiteTypeSubmodule_of_isAffineOpen [QuasiSeparatedSpace X] (M : X.Modules)
    (B : SheafOfModules.Submodule M) (hBqc : (mod B).IsQuasicoherent)
    (W : X.Opens) (hW : IsCompact W.1) (hBft : ((mod B).restrict W.ι).IsFiniteType)
    (V : X.Opens) (hVa : IsAffineOpen V) :
    ∃ C : SheafOfModules.Submodule M,
      ((mod C).restrict V.ι).IsQuasicoherent ∧
      ((mod C).restrict V.ι).IsFiniteType ∧
      (∀ T : X.Opens, T ≤ W → B.obj (op T) ≤ C.obj (op T)) ∧
      (∀ T : X.Opens, T ≤ V → C.obj (op T) ≤ B.obj (op T)) := by
  have := quasiCompact_opens_ι hVa.isCompact
  have : IsAffine V.toScheme := hVa
  have := isFiniteType_restrict_pre_of_restrict (mod B) V W
  obtain ⟨C, hCqc, hCft, hCiso⟩ :=
    exists_finiteTypeQuasicoherentSubobject_isIso_restrict_of_isAffine
      ((mod B).restrict V.ι) (pre V W) (V.ι.isCompact_preimage hW)
  let φ := C.arrow ≫ (Scheme.Modules.restrictFunctor V.ι).map (modι B)
  have : Mono φ := mono_comp _ _
  let i := isoOfMono φ ≪≫ pushRestrictIso V _
  refine ⟨push V (ofMono φ),
    (SheafOfModules.isQuasicoherent V.toScheme.ringCatSheaf).prop_of_iso i hCqc,
    DCAG.SheafOfModules.isFiniteType_of_iso.{u} i, le_push_of_le_image B _ fun T' hT'W s hs ↦ ?_,
    push_le_of_le_image B _ fun T' s hs ↦ ?_⟩
  · obtain ⟨x, hx⟩ := mem_rangeObj.mp (mem_rangeObj_of_isIso_restrict C.arrow (pre V W)
      hCiso (fun x hx ↦ hT'W ⟨x, hx, rfl⟩) (mkSection B s hs))
    refine mem_rangeObj.mpr ⟨x, ?_⟩
    simp only [φ, Scheme.Modules.Hom.comp_app, comp_apply]
    rw [app_restrict_map, hx]
    exact modι_app_mkSection B s hs
  · obtain ⟨x, rfl⟩ := mem_rangeObj.mp hs
    simp only [φ, Scheme.Modules.Hom.comp_app, comp_apply]
    rw [app_restrict_map]
    exact mem_modι_app B _ _

/-! ### The induction -/

/-- Let `M` be quasi-coherent, and of finite type on an open `U`. There is a submodule of `M` that
is everything on `U`, and quasi-coherent and of finite type on `U`. -/
private theorem exists_submodule_restrict_eq_top (M : X.Modules) [M.IsQuasicoherent] (U : X.Opens)
    [(M.restrict U.ι).IsFiniteType] :
    ∃ N : SheafOfModules.Submodule M,
      (∀ T : X.Opens, T ≤ U → ∀ x : Γ(M, T), x ∈ N.obj (op T)) ∧
      ((mod N).restrict U.ι).IsQuasicoherent ∧ ((mod N).restrict U.ι).IsFiniteType := by
  let i := isoOfMono (𝟙 (M.restrict U.ι)) ≪≫ pushRestrictIso U _
  exact ⟨push U (ofMono (𝟙 (M.restrict U.ι))), fun T _ x ↦ (mem_push_iff U _ x).mpr
      (mem_rangeObj.mpr ⟨res M (image_pre_le U T) x, rfl⟩),
    (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).prop_of_iso i inferInstance,
    DCAG.SheafOfModules.isFiniteType_of_iso.{u} i⟩

/-- Let `M` be quasi-coherent, and of finite type on a quasi-compact open `U`. For every finite set
of affine opens there is a submodule of `M` that is everything on `U`, and quasi-coherent and of
finite type on the union of `U` and the affine opens. -/
private theorem exists_submodule_of_finset_affineOpens [QuasiSeparatedSpace X] (M : X.Modules)
    [M.IsQuasicoherent] (U : X.Opens) (hU : IsCompact U.1)
    [(M.restrict U.ι).IsFiniteType] (s : Finset X.affineOpens) :
    ∃ N : SheafOfModules.Submodule M,
      (∀ T : X.Opens, T ≤ U → ∀ x : Γ(M, T), x ∈ N.obj (op T)) ∧
      ((mod N).restrict (U ⊔ ⨆ V ∈ s, (V : X.Opens)).ι).IsQuasicoherent ∧
      ((mod N).restrict (U ⊔ ⨆ V ∈ s, (V : X.Opens)).ι).IsFiniteType := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show U ⊔ (⨆ V ∈ (∅ : Finset X.affineOpens), (V : X.Opens)) = U by simp]
    exact exists_submodule_restrict_eq_top M U
  | @insert V s hV ih =>
    obtain ⟨N, hNU, hNqc, hNft⟩ := ih
    have hW := isCompact_sup_biSup_affineOpens hU s
    obtain ⟨B, hBqc, hBft, hBN⟩ := exists_quasicoherentSubmodule_eq_of_le M N _ hW hNqc hNft
    obtain ⟨C, hCqc, hCft, hBC, hCB⟩ :=
      exists_finiteTypeSubmodule_of_isAffineOpen M B hBqc _ hW hBft (V : X.Opens) V.2
    have hsup : (U ⊔ ⨆ V' ∈ s, (V' : X.Opens)) ⊔ (V : X.Opens)
        = U ⊔ ⨆ V' ∈ insert V s, (V' : X.Opens) := by
      rw [Finset.iSup_insert, sup_assoc, sup_comm (⨆ V' ∈ s, (V' : X.Opens))]
    have hBqcW : ((mod B).restrict (U ⊔ ⨆ V' ∈ s, (V' : X.Opens)).ι).IsQuasicoherent := by
      have := hBqc
      infer_instance
    refine ⟨inter B C, fun T hT x ↦ ?_, isQuasicoherent_inter_restrict hsup B C hBC hCB hBqcW hCqc,
      isFiniteType_inter_restrict hsup B C hBC hCB hBft hCft⟩
    have hTW : T ≤ U ⊔ ⨆ V' ∈ s, (V' : X.Opens) := hT.trans le_sup_left
    have hxB : x ∈ B.obj (op T) := (hBN T hTW).ge (hNU T hT x)
    exact ⟨hxB, hBC T hTW hxB⟩

/-! ### Extending a finite type quasi-coherent subobject -/

/-- Let `F` be a quasi-coherent module on a quasi-compact and quasi-separated scheme, `U` a
quasi-compact open and `G` a quasi-coherent subobject of `F|_U` of finite type. There is a
quasi-coherent subobject of `F` of finite type whose restriction to `U` is isomorphic to `G` over
`F|_U` ([Stacks, Tag 01PF], [EGA, I 9.4.7]). -/
@[stacks 01PF, ega "I 9.4.3" "qcqs scheme", ega "I 9.4.7" "(b)"]
theorem exists_finiteTypeQuasicoherentSubobject_extension
    {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
    (F : X.Modules) [F.IsQuasicoherent]
    (U : X.Opens) (hU : IsCompact U.1)
    (G : CategoryTheory.Subobject (F.restrict U.ι))
    [(G : U.toScheme.Modules).IsQuasicoherent]
    [(G : U.toScheme.Modules).IsFiniteType] :
    ∃ (G' : CategoryTheory.Subobject F), (G' : X.Modules).IsQuasicoherent ∧
      (G' : X.Modules).IsFiniteType ∧
      ∃ e : (G' : X.Modules).restrict U.ι ≅ (G : U.toScheme.Modules),
        (Scheme.Modules.restrictFunctor U.ι).map G'.arrow = e.hom ≫ G.arrow := by
  have hqcU : QuasiCompact U.ι := quasiCompact_opens_ι hU
  obtain ⟨H, hHqc, e0, he0⟩ := exists_quasicoherentSubobject_restrict U.ι F G inferInstance
  have hHqc' := hHqc
  have hMUft : ((H : X.Modules).restrict U.ι).IsFiniteType :=
    DCAG.SheafOfModules.isFiniteType_of_iso.{u} e0.symm
  obtain ⟨s, hs⟩ := exists_finset_affineOpens_sup_eq_top (X := X) U
  obtain ⟨N, hNU, hNqc, hNft⟩ :=
    exists_submodule_of_finset_affineOpens (H : X.Modules) U hU s
  rw [hs] at hNqc hNft
  have hNqcg : (mod N).IsQuasicoherent :=
    DCAG.Modules.isQuasicoherent_of_restrict (mod N) (fun _ : Unit ↦ (⊤ : X.Opens)) (by simp)
      (fun _ ↦ hNqc)
  have hNftg : (mod N).IsFiniteType := (isFiniteType_restrict_top_iff (mod N)).mp hNft
  have hiso : IsIso ((Scheme.Modules.restrictFunctor U.ι).map (modι N)) :=
    isIso_restrict_modι N U hNU
  have hmono : Mono (modι N ≫ H.arrow) := mono_comp _ _
  refine ⟨Subobject.mk (modι N ≫ H.arrow), ?_, ?_, ?_⟩
  · exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      (Subobject.underlyingIso (modι N ≫ H.arrow)).symm hNqcg
  · exact DCAG.SheafOfModules.isFiniteType_of_iso.{u}
      (Subobject.underlyingIso (modι N ≫ H.arrow)).symm
  · refine ⟨(Scheme.Modules.restrictFunctor U.ι).mapIso
      (Subobject.underlyingIso (modι N ≫ H.arrow)) ≪≫
      asIso ((Scheme.Modules.restrictFunctor U.ι).map (modι N)) ≪≫ e0, ?_⟩
    have harrow := (Subobject.underlyingIso_hom_comp_eq_mk (modι N ≫ H.arrow)).symm
    rw [harrow, Functor.map_comp, Functor.map_comp]
    simp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Category.assoc]
    rw [he0]

/-! ### Intersections of quasi-compact opens -/

section Pointwise

open CategoryTheory.Limits _root_.SheafOfModules
open DCAG.AlgebraicGeometry.IntegralReduction
  (isIso_restrictFunctor_map_of_forall_app isIso_app_of_isIso_restrictFunctor_map)

/-- The intersection of two quasi-compact opens of a quasi-separated scheme is quasi-compact, as an
open of the second one. -/
theorem isCompact_preimage_ι_of_quasiSeparatedSpace {X : Scheme.{u}} [QuasiSeparatedSpace X]
    (V Y : X.Opens)
    (hVc : IsCompact (V : Set X)) (hYc : IsCompact (Y : Set X)) :
    IsCompact ((Y.ι ⁻¹ᵁ V : Y.toScheme.Opens) : Set Y.toScheme) := by
  rw [(Y.ι.isOpenEmbedding.isEmbedding).isCompact_iff]
  have himg : (Y.ι.base '' ((Y.ι ⁻¹ᵁ V : Y.toScheme.Opens) : Set Y.toScheme)) =
      (V : Set X) ∩ (Y : Set X) := by
    change ⇑Y.ι '' (⇑Y.ι ⁻¹' (V : Set X)) = _
    rw [Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
  rw [himg]
  exact QuasiSeparatedSpace.inter_isCompact _ _ V.2 hVc Y.2 hYc

end Pointwise

end AlgebraicGeometry
