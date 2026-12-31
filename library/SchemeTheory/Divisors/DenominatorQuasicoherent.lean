/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Meromorphic/DenominatorQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Divisors.DenominatorSupport
public import SchemeTheory.Schemes.TorsionQuasicoherent.Local

/-!
# The ideal of denominators of a meromorphic section is quasi-coherent

Let `X` be a scheme, `L` an invertible sheaf of `𝒪_X`-modules and `s` a meromorphic section of `L`.
The ideal of denominators of `s` is quasi-coherent ([Stacks, Tag 02P0]).

## Main results

* `AlgebraicGeometry.denominatorIdeal_isQuasicoherent`
* `AlgebraicGeometry.exists_denominatorIdeal_inclusion_app_eq_iff_mul_eq`
* `AlgebraicGeometry.exists_isAffineOpen_nhds_denominator_numerator_isUnit`: the local normal form
  `b · s = a · g` with the denominator a unit in the meromorphic functions
* `AlgebraicGeometry.isLocalizedModule_restrictₗ_of_colon`
* `AlgebraicGeometry.isQuasicoherent_of_isLocalizedModule_restrictₗ_of_cover`: quasi-coherence is
  detected by localization on the basic opens of the affine opens of a covering family

## References

* [Stacks Project, Tag 02P0](https://stacks.math.columbia.edu/tag/02P0)
* [Stacks Project, Tag 02P1](https://stacks.math.columbia.edu/tag/02P1)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.AffinePushforward
open DCAG.AlgebraicGeometry.QuasicoherentBaseChange
open DCAG.AlgebraicGeometry.TorsionQuasicoherent

universe u

namespace AlgebraicGeometry

/-- The structure sheaf of `X`, as a sheaf of rings. -/
local notation "𝓡" X:max =>
  DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X) (Scheme.sheaf X)

/-- The sheaf `K_X` of meromorphic functions on `X`, as a sheaf of rings. -/
local notation "𝓚" X:max =>
  DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X)
    (Scheme.totalQuotientSheaf X)

/-! ### Two pieces of general quasi-coherence theory -/

/-- Quasi-coherence is detected by localization on the basic opens of the affine opens of a covering
family. -/
theorem isQuasicoherent_of_isLocalizedModule_restrictₗ_of_cover {X : Scheme.{u}} (N : X.Modules)
    (P : X.Opens → Prop) (hcov : ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ P U ∧ x ∈ U)
    (h : ∀ (U : X.Opens), IsAffineOpen U → P U → ∀ a : Γ(X, U),
      letI := moduleOfLE N (X.basicOpen_le a)
      IsLocalizedModule.Away a (restrictₗ N (X.basicOpen_le a))) :
    N.IsQuasicoherent := by
  refine isQuasicoherent_of_presentations N
    (fun V : {U : X.Opens // IsAffineOpen U ∧ P U} => (V : X.Opens)) ?_ fun V => ?_
  · refine top_le_iff.mp fun x _ => ?_
    obtain ⟨U, hU, hPU, hxU⟩ := hcov x
    exact Opens.mem_iSup.mpr ⟨⟨U, hU, hPU⟩, hxU⟩
  · obtain ⟨U, hU, hPU⟩ := V
    have h1 : (N.restrict hU.fromSpec).IsQuasicoherent :=
      isQuasicoherent_restrict_fromSpec N hU (h U hU hPU)
    have h2 : ((N.restrict hU.fromSpec).restrict hU.isoSpec.hom).IsQuasicoherent := inferInstance
    have iso : (N.restrict hU.fromSpec).restrict hU.isoSpec.hom ≅ N.restrict U.ι :=
      ((Scheme.Modules.restrictFunctorComp hU.isoSpec.hom hU.fromSpec).app N).symm ≪≫
        (Scheme.Modules.restrictFunctorCongr hU.isoSpec_hom_fromSpec).app N
    have : (N.restrict U.ι).IsQuasicoherent :=
      (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).prop_of_iso iso h2
    exact (nonempty_presentation_of_isoSpec hU.isoSpec _).some

/-- In a localization `R'` of `R` away from `a`, if `y α = β c`, then `y` is a fraction `x / t` with
`x α` a multiple of `β` in `R`. -/
private lemma exists_algebraMap_mul_eq_of_mul_eq {R R' : Type*} [CommRing R] [CommRing R']
    [Algebra R R'] (a : R) [IsLocalization.Away a R'] {α β : R} {y c : R'}
    (h : y * algebraMap R R' α = algebraMap R R' β * c) :
    ∃ (t : Submonoid.powers a) (x e : R),
      algebraMap R R' t * y = algebraMap R R' x ∧ x * α = β * e := by
  obtain ⟨⟨x, sx⟩, hx⟩ := IsLocalization.surj (Submonoid.powers a) y
  obtain ⟨⟨w, sw⟩, hw⟩ := IsLocalization.surj (Submonoid.powers a) c
  have key : algebraMap R R' (x * α * sw) = algebraMap R R' (β * w * sx) := by
    simp only [map_mul, ← hx, ← hw]
    linear_combination (algebraMap R R' sx * algebraMap R R' sw) * h
  obtain ⟨k, hk⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers a) R').mp key
  refine ⟨k * sx * sw, k * x * sw, k * w * sx, ?_, by linear_combination hk⟩
  simp only [Submonoid.coe_mul, map_mul, ← hx]
  ring

/-- Let `N` be an `𝒪_X`-module whose sections embed in those of the structure sheaf by a family of
maps `ιs`, compatibly with scalars and restriction, and let `U` be an affine open carrying sections
`α`, `β` of `𝒪_X` such that over `U` and over the basic open of `a` the sections of `N` are exactly
those `f` with `f · α` a multiple of `β`. Then the sections of `N` over `X.basicOpen a` are the
localization of its sections over `U` away from `a`. -/
theorem isLocalizedModule_restrictₗ_of_colon {X : Scheme.{u}} (N : X.Modules)
    (ιs : ∀ W : X.Opens, Γ(N, W) → Γ(X, W))
    (hinj : ∀ W : X.Opens, Function.Injective (ιs W))
    (hsmul : ∀ (W : X.Opens) (r : Γ(X, W)) (d : Γ(N, W)), ιs W (r • d) = r * ιs W d)
    (hnat : ∀ (W W' : X.Opens) (h : W' ≤ W) (d : Γ(N, W)),
      ιs W' (N.presheaf.map (homOfLE h).op d) = X.presheaf.map (homOfLE h).op (ιs W d))
    {U : X.Opens} (hU : IsAffineOpen U) (α β a : Γ(X, U))
    (hcolonU : ∀ f : Γ(X, U), (∃ d : Γ(N, U), ιs U d = f) ↔ ∃ c : Γ(X, U), f * α = β * c)
    (hcolonD : ∀ f : Γ(X, X.basicOpen a),
      (∃ d : Γ(N, X.basicOpen a), ιs (X.basicOpen a) d = f) ↔
        ∃ c : Γ(X, X.basicOpen a),
          f * algebraMap Γ(X, U) Γ(X, X.basicOpen a) α
            = algebraMap Γ(X, U) Γ(X, X.basicOpen a) β * c) :
    letI := moduleOfLE N (X.basicOpen_le a)
    IsLocalizedModule.Away a (restrictₗ N (X.basicOpen_le a)) := by
  let := moduleOfLE N (X.basicOpen_le a)
  have hloc : IsLocalization.Away a Γ(X, X.basicOpen a) := hU.isLocalization_basicOpen a
  have hnatD : ∀ d : Γ(N, U), ιs (X.basicOpen a) (restrictₗ N (X.basicOpen_le a) d)
      = algebraMap Γ(X, U) Γ(X, X.basicOpen a) (ιs U d) :=
    fun d => hnat U (X.basicOpen a) (X.basicOpen_le a) d
  refine ⟨?_, ?_, ?_⟩
  · intro x
    obtain ⟨n, hn⟩ := x.2
    have hua : IsUnit (algebraMap Γ(X, U) Γ(X, X.basicOpen a) (x : Γ(X, U))) := by
      rw [← hn, map_pow]
      exact (X.toRingedSpace.isUnit_res_basicOpen a).pow n
    exact (Module.End.isUnit_iff _).mpr hua.smul_bijective
  · intro y
    obtain ⟨c, hc⟩ := (hcolonD (ιs (X.basicOpen a) y)).mp ⟨y, rfl⟩
    obtain ⟨t, x, e, hx, he⟩ := exists_algebraMap_mul_eq_of_mul_eq a hc
    obtain ⟨d, hd⟩ := (hcolonU x).mpr ⟨e, he⟩
    exact ⟨⟨d, t⟩, hinj (X.basicOpen a) ((hsmul _ _ y).trans
      (hx.trans ((congrArg _ hd.symm).trans (hnatD d).symm)))⟩
  · intro d₁ d₂ hd
    have h1 : algebraMap Γ(X, U) Γ(X, X.basicOpen a) (ιs U d₁)
        = algebraMap Γ(X, U) Γ(X, X.basicOpen a) (ιs U d₂) := by
      rw [← hnatD d₁, ← hnatD d₂]
      exact congrArg (ιs (X.basicOpen a)) hd
    obtain ⟨k, hk⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers a)
      Γ(X, X.basicOpen a)).mp h1
    exact ⟨k, hinj U ((hsmul U (k : Γ(X, U)) d₁).trans
      (hk.trans (hsmul U (k : Γ(X, U)) d₂).symm))⟩

/-! ### The local normal form, with a basis and an invertible denominator -/

variable (X : Scheme.{u})
  (L : SheafOfModules.{u} (𝓡 X))
  (s : MeromorphicSection X.sheaf L)

/-- Multiplication of sections of the structure sheaf, regarded as a sheaf of rings, is commutative.
-/
theorem mul_comm_ringSheaf_sections (W : X.Opens)
    (r t : (𝓡 X).obj.obj (op W)) :
    r * t = t * r :=
  mul_comm (show Γ(X, W) from r) (show Γ(X, W) from t)

/-- An invertible sheaf of modules on a scheme has a single generator near every point, whose
restriction to each smaller open is a *basis* of the sections there. -/
theorem exists_nhds_section_forall_bijective_smul_of_isInvertible
    (hL : DCAG.SheafOfModules.IsInvertible X.sheaf.obj (𝓡 X).property L) (x : X) :
    ∃ (W : X.Opens) (_ : x ∈ W) (g : L.val.obj (op W)),
      ∀ (V : X.Opens) (hVW : V ≤ W), Function.Bijective
        (fun c : (𝓡 X).obj.obj (op V) => c • (L.val.restrictₛₗ (homOfLE hVW).op g)) := by
  have hloc : ∀ y : X.toRingedSpace.carrier,
      IsLocalRing (DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk X.toRingedSpace y) :=
    fun y => X.isLocalRing y
  have hinv : DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L := hL
  obtain ⟨W, hxW, g, hbij⟩ := DCAG.SheafOfModules.exists_bijective_smul_of_isInvertible
    (X := X.toRingedSpace) L x
  exact ⟨W, hxW, g, hbij⟩

/-- The local normal form `b · s = a · g` with the denominator a unit in the meromorphic functions.
-/
theorem exists_isAffineOpen_nhds_denominator_numerator_isUnit
    (hL : DCAG.SheafOfModules.IsInvertible X.sheaf.obj (𝓡 X).property L) (x : X) :
    ∃ V : X.Opens, x ∈ V ∧ IsAffineOpen V ∧ ∃ g : L.val.obj (op V),
      (∀ (U : X.Opens) (hUV : U ≤ V), Function.Bijective
        (fun c : (𝓡 X).obj.obj (op U) => c • (L.val.restrictₛₗ (homOfLE hUV).op g))) ∧
      ∃ b : Γ(X, V), IsUnit (X.toTotalQuotientSheaf.hom.app (op V) b) ∧
        ∃ a : (𝓡 X).obj.obj (op V),
          ((meromorphicSectionMul X L s).val.app (op V)).hom b
            = ((toMeromorphicSectionSheafAsModule X L).val.app (op V)).hom (a • g) := by
  obtain ⟨W₀, hxW₀, g₀, hbij⟩ := exists_nhds_section_forall_bijective_smul_of_isInvertible X L hL x
  obtain ⟨W₁, hxW₁, z₁, hz₁⟩ := exists_nhds_toSheafifyMeromorphicTensor_app_eq X L s x
  have hz := toSheafifyMeromorphicTensor_app_restrict_eq X L s
    (inf_le_right : W₀ ⊓ W₁ ≤ W₁) z₁ hz₁
  have hWW₀ : W₀ ⊓ W₁ ≤ W₀ := inf_le_left
  have hxW : x ∈ W₀ ⊓ W₁ := ⟨hxW₀, hxW₁⟩
  have h1 := DCAG.Meromorphic.exists_forall_smul_eval_eq_oneTmul
    (Opens.grothendieckTopology X) X.toTotalQuotientSheaf.hom
    (𝓚 X).property
    L.val (L.val.restrictₛₗ (homOfLE hWW₀).op g₀)
    ((hbij (W₀ ⊓ W₁) hWW₀).surjective) _ s hz
  obtain ⟨u, hgenu⟩ := h1
  have h2 := X.exists_isAffineOpen_nhds_isFraction_totalQuotientSheaf (U := W₀ ⊓ W₁) u hxW
  obtain ⟨V, hVW, hVaff, hxV, a, b, hb, hbu, heq⟩ := h2
  refine ⟨V, hxV, hVaff, L.val.restrictₛₗ (homOfLE (hVW.trans hWW₀)).op g₀,
    fun U hUV => ?_, b, hbu, a, ?_⟩
  · rw [PresheafOfModules.restrictₛₗ_restrictₛₗ]
    exact hbij U (hUV.trans (hVW.trans hWW₀))
  · have h3 := hgenu (op V) (homOfLE hVW).op b a heq
    have hrest : ((L.val.map (homOfLE hVW).op).hom
          (L.val.restrictₛₗ (homOfLE hWW₀).op g₀) : L.val.obj (op V))
        = L.val.restrictₛₗ (homOfLE (hVW.trans hWW₀)).op g₀ :=
      PresheafOfModules.restrictₛₗ_restrictₛₗ L.val _ _ g₀
    refine ((meromorphicSectionMul_val_app X L s (op V) b).trans
      ((DCAG.Meromorphic.unitHomEquiv_symm_val_app_apply _ _ s (op V) _).trans
        (h3.trans ?_)))
    exact oneTmulMeromorphicSectionSheaf_app_smul X L (op V) a hrest

/-! ### The colon-ideal description of the sections of the ideal -/

/-- If `b · s = a · g`, then `b · (f · s) = (f a) · g`. -/
private lemma smul_meromorphicSectionMul_app (W : X.Opens) (g : L.val.obj (op W))
    (b a f : (𝓡 X).obj.obj (op W))
    (heq : ((meromorphicSectionMul X L s).val.app (op W)).hom b
      = ((toMeromorphicSectionSheafAsModule X L).val.app (op W)).hom (a • g)) :
    b • (((meromorphicSectionMul X L s).val.app (op W)).hom f)
      = ((toMeromorphicSectionSheafAsModule X L).val.app (op W)).hom ((f * a) • g) := by
  let μ := ((meromorphicSectionMul X L s).val.app (op W)).hom
  let j := ((toMeromorphicSectionSheafAsModule X L).val.app (op W)).hom
  exact (μ.map_smul b f).symm.trans ((congrArg μ (mul_comm_ringSheaf_sections X W b f)).trans
    ((μ.map_smul f b).trans ((congrArg (fun z : (meromorphicSectionSheafAsModule X L).val.obj
      (op W) => f • z) heq).trans ((j.map_smul f (a • g)).symm.trans
        (congrArg j (smul_smul f a g))))))

/-- On an open set carrying a basis `g` of the sections of `L`, a denominator `b` which is
invertible in the meromorphic functions, and a numerator `a` with `b · s = a · g`, a section `f` of
the structure sheaf is a denominator of `s` exactly when `f · a` is a multiple of `b`. -/
theorem exists_denominatorIdeal_inclusion_app_eq_iff_mul_eq
    (hmono : Mono (toMeromorphicSectionSheafAsModule X L))
    (W : X.Opens) (g : L.val.obj (op W))
    (hbij : Function.Bijective (fun c : (𝓡 X).obj.obj (op W) => c • g))
    (b : (𝓡 X).obj.obj (op W))
    (hbu : IsUnit (X.toTotalQuotientSheaf.hom.app (op W) b))
    (a : (𝓡 X).obj.obj (op W))
    (heq : ((meromorphicSectionMul X L s).val.app (op W)).hom b
      = ((toMeromorphicSectionSheafAsModule X L).val.app (op W)).hom (a • g))
    (f : (𝓡 X).obj.obj (op W)) :
    (∃ d : (denominatorIdeal X L s).val.obj (op W),
        ((denominatorIdealι X L s).val.app (op W)).hom d = f) ↔
      ∃ c : (𝓡 X).obj.obj (op W),
        f * a = b * c := by
  have hinj : Function.Injective
      ((toMeromorphicSectionSheafAsModule X L).val.app (op W)).hom :=
    SheafOfModules.app_injective_of_mono hmono (op W)
  have hbinj : Function.Injective
      (fun z : (meromorphicSectionSheafAsModule X L).val.obj (op W) => b • z) := by
    have h : IsUnit (show (𝓚 X).obj.obj (op W) from X.toTotalQuotientSheaf.hom.app (op W) b) := hbu
    exact (h.smul_bijective (β := (meromorphicSectionSheaf X.sheaf L).val.obj (op W))).injective
  have hkey := smul_meromorphicSectionMul_app X L s W g b a f heq
  let j := ((toMeromorphicSectionSheafAsModule X L).val.app (op W)).hom
  refine (exists_denominatorIdeal_inclusion_app_eq_iff X L s W f).trans ⟨?_, ?_⟩
  · rintro ⟨t, ht⟩
    obtain ⟨c₀, rfl⟩ := hbij.surjective t
    refine ⟨c₀, hbij.injective (hinj (hkey.symm.trans ?_))⟩
    exact (congrArg (fun z : (meromorphicSectionSheafAsModule X L).val.obj (op W) => b • z)
      ht).trans ((j.map_smul b (c₀ • g)).symm.trans (congrArg j (smul_smul b c₀ g)))
  · rintro ⟨c, hc⟩
    refine ⟨c • g, hbinj (hkey.trans ?_)⟩
    exact (congrArg (fun r => j (r • g)) hc).trans
      ((congrArg j (smul_smul b c g).symm).trans (j.map_smul b (c • g)))

/-- `AlgebraicGeometry.exists_denominatorIdeal_inclusion_app_eq_iff_mul_eq` on every open set
inside the one carrying the normal form: the restricted generator is again a basis, the
restricted denominator is again invertible in the meromorphic functions, and the normal form
restricts by `AlgebraicGeometry.meromorphicSectionMul_app_res_smul_eq`. -/
theorem exists_denominatorIdeal_inclusion_app_eq_iff_mul_eq_of_le
    (hmono : Mono (toMeromorphicSectionSheafAsModule X L))
    {V : X.Opens} (g : L.val.obj (op V))
    (hbij : ∀ (U : X.Opens) (hUV : U ≤ V), Function.Bijective
      (fun c : (𝓡 X).obj.obj (op U) => c • (L.val.restrictₛₗ (homOfLE hUV).op g)))
    (b : Γ(X, V)) (hbu : IsUnit (X.toTotalQuotientSheaf.hom.app (op V) b))
    (a : (𝓡 X).obj.obj (op V))
    (heq : ((meromorphicSectionMul X L s).val.app (op V)).hom b
      = ((toMeromorphicSectionSheafAsModule X L).val.app (op V)).hom (a • g))
    {W : X.Opens} (hWV : W ≤ V) (f : Γ(X, W)) :
    (∃ d : (denominatorIdeal X L s).val.obj (op W),
        ((denominatorIdealι X L s).val.app (op W)).hom d = f) ↔
      ∃ c : Γ(X, W), f * X.presheaf.map (homOfLE hWV).op (show Γ(X, V) from a)
        = X.presheaf.map (homOfLE hWV).op b * c := by
  have hbuW : IsUnit (X.toTotalQuotientSheaf.hom.app (op W)
      (X.presheaf.map (homOfLE hWV).op b)) := by
    have hnat := X.toTotalQuotientSheaf.hom.naturality (homOfLE hWV).op
    have h1 : X.toTotalQuotientSheaf.hom.app (op W) (X.presheaf.map (homOfLE hWV).op b)
        = X.totalQuotientSheaf.presheaf.map (homOfLE hWV).op
            (X.toTotalQuotientSheaf.hom.app (op V) b) := congr($hnat b)
    rw [h1]
    exact hbu.map (X.totalQuotientSheaf.presheaf.map (homOfLE hWV).op).hom
  exact exists_denominatorIdeal_inclusion_app_eq_iff_mul_eq X L s hmono W
    (L.val.restrictₛₗ (homOfLE hWV).op g) (hbij W hWV)
    (X.presheaf.map (homOfLE hWV).op b) hbuW
    ((𝓡 X).obj.map (homOfLE hWV).op a) (meromorphicSectionMul_app_res_smul_eq X L s hWV b a g heq) f

/-! ### Quasi-coherence -/

/-- For an invertible sheaf of modules `L` and a meromorphic section `s` of `L`, the ideal of
denominators of `s` is a quasi-coherent sheaf of ideals ([Stacks, Tag 02P0]). -/
@[stacks 02P0 "quasi-coherence", ega "IV 20.2.14" "special case"]
theorem denominatorIdeal_isQuasicoherent
    (hL : DCAG.SheafOfModules.IsInvertible X.sheaf.obj (𝓡 X).property L) :
    (denominatorIdeal X L s).IsQuasicoherent := by
  have hmono := mono_toMeromorphicSectionSheafAsModule X L hL
  have hmonoι : Mono (denominatorIdealι X L s) := by
    have := hmono
    exact pullback.fst_of_mono
  choose V hxV hVaff g hbij b hbu a heq using
    fun x : X => exists_isAffineOpen_nhds_denominator_numerator_isUnit X L s hL x
  refine isQuasicoherent_of_isLocalizedModule_restrictₗ_of_cover (denominatorIdeal X L s)
    (fun U => ∃ y : X, U ≤ V y) (fun x => ⟨V x, hVaff x, ⟨x, le_rfl⟩, hxV x⟩) ?_
  intro U hU hPU c
  obtain ⟨y, hUV⟩ := hPU
  have hres : ∀ t : Γ(X, V y),
      X.presheaf.map (homOfLE ((X.basicOpen_le c).trans hUV)).op t
        = algebraMap Γ(X, U) Γ(X, X.basicOpen c)
            (X.presheaf.map (homOfLE hUV).op t) := fun t =>
    CategoryTheory.congr_fun
      (X.presheaf.map_comp (homOfLE hUV).op (homOfLE (X.basicOpen_le c)).op) t
  refine isLocalizedModule_restrictₗ_of_colon (denominatorIdeal X L s)
    (fun W d => ((denominatorIdealι X L s).val.app (op W)).hom d)
    (fun W => SheafOfModules.app_injective_of_mono hmonoι (op W))
    (fun W r d => ((denominatorIdealι X L s).val.app (op W)).hom.map_smul r d)
    (fun W W' h d => PresheafOfModules.naturality_apply (denominatorIdealι X L s).val
      (homOfLE h).op d)
    hU (X.presheaf.map (homOfLE hUV).op (show Γ(X, V y) from a y))
    (X.presheaf.map (homOfLE hUV).op (b y)) c
    (exists_denominatorIdeal_inclusion_app_eq_iff_mul_eq_of_le X L s hmono (g y)
      (hbij y) (b y) (hbu y) (a y) (heq y) hUV) fun f => ?_
  rw [← hres (show Γ(X, V y) from a y), ← hres (b y)]
  exact exists_denominatorIdeal_inclusion_app_eq_iff_mul_eq_of_le X L s hmono (g y)
    (hbij y) (b y) (hbu y) (a y) (heq y) ((X.basicOpen_le c).trans hUV) f

end AlgebraicGeometry

end
