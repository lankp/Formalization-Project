/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/FunctorialityQuasiCoherent/Basic/PresentationDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Topology.OpensMapFinal
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChange.Sections
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.SliceRestriction
import all SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.SliceRestriction

/-!
# Pushforward of quasi-coherent modules: basic-open presentation descent

Part 2 of the proof of `AlgebraicGeometry.pushforward_isQuasicoherent`.

On a basic open `D(r)` contained in a cover member of the quasi-coherence data, the restriction
of a sheaf of modules is a geometric tilde. The section-localization descent reduces the
basic-open localization of sections on `Spec R` to a finite cover, and the section isos of the
pullback along an open immersion transport `IsLocalizedModule` across ring isomorphisms.

## References

* [Stacks Project, Tag 01LC](https://stacks.math.columbia.edu/tag/01LC)
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry

open CategoryTheory Limits

/-! ## Supplementary results — basic-open presentation descent (the affine keystone)

This section assembles the the affine case per-element keystone
that statement
(`isIso_fromTildeΓ_restrict_basicOpen`): on a basic open `D(r)` contained in a cover member
`q.X i` of the quasi-coherence data, the restricted sheaf `M|_{D(r)}` is a geometric tilde, i.e.
its `fromTildeΓ` counit is an isomorphism.

The route follows the affine descent of the recipe, building on the slice-to-geometric presentation
transport of the previous section:

1. `presentationPullbackιOfQuasicoherentData M q i` is a *global* `Presentation` of the geometric
   restriction `N := (q.X i).ι^* M` on the open subscheme `Z := (q.X i).toScheme`.
2. For any open `W ⊆ Z`, the global presentation `PN` slices to a slice presentation `N.over W` via
   the single `Presentation.map` of the over-functor `pushforward (𝟙 …)` (the
   `QuasicoherentData.ofPresentation` template — no iterated-slice equivalence is needed because
   `PN` is already a global presentation on the genuine scheme `Z`).
3. `overRestrictPresentation W N PNW` transports it to a global presentation of the geometric
   restriction `(pullback W.ι).obj N` on the open subscheme `W.toScheme`.
4. For `W` *affine*, `IsAffineOpen.isoSpec` identifies `W.toScheme ≅ Spec Γ(Z, W)`; transporting
   the presentation across this iso (whose `Opens.map` is `Final`, so `pullbackObjUnitToUnit` is an
   iso) lands a global presentation on the genuine affine `Spec Γ(Z, W)`.
5. A global presentation forces `fromTildeΓ` to be an isomorphism
   (`isIso_fromTildeΓ_of_presentation`).

Mathlib (at the pinned commit) carries no `QCoh(Spec R) ≃ Mod R` essential-image bridge;
this descent
is -/

section BasicOpenPresentationDescent

open CategoryTheory Limits TopologicalSpace Topology

namespace Scheme.Modules

variable {X : Scheme.{u}}

/-! The three sheafification facts below are found by instance search in a clean context in
well under the default budget, but the goals that need them sit inside large elaborations where
the search no longer fits. Naming each one puts it in the discrimination tree, so the use sites
resolve immediately and need no `synthInstance` budget. -/

/-- Sheafification of abelian-group-valued presheaves exists on every slice of the opens site
of a scheme. -/
private instance hasSheafify_opensOver {Y : Scheme.{u}} (W : Y.Opens) :
    HasSheafify ((Opens.grothendieckTopology ↥Y).over W) AddCommGrpCat.{u} :=
  inferInstance

/-- The forgetful functor from abelian sheaves on the opens site of a scheme has a left
adjoint, i.e. that site admits weak sheafification. -/
private instance isRightAdjoint_sheafToPresheaf_opens {Y : Scheme.{u}} :
    (sheafToPresheaf (Opens.grothendieckTopology ↥Y) AddCommGrpCat.{u}).IsRightAdjoint :=
  inferInstance

/-- The same, on a doubly-sliced opens site of a scheme. -/
private instance isRightAdjoint_sheafToPresheaf_opensOverOver {Y : Scheme.{u}} (W : Y.Opens)
    (T : CategoryTheory.Over W) :
    (sheafToPresheaf (((Opens.grothendieckTopology ↥Y).over W).over T)
      AddCommGrpCat.{u}).IsRightAdjoint :=
  inferInstance

/-- On a slice of the opens site of a scheme, the weak-equivalence class of the abelian
sheafification is exactly the locally bijective maps. -/
private instance wEqualsLocallyBijective_opensOver {Y : Scheme.{u}} (W : Y.Opens) :
    ((Opens.grothendieckTopology ↥Y).over W).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  inferInstance

/-- The same, on a doubly-sliced opens site of a scheme. -/
private instance wEqualsLocallyBijective_opensOverOver {Y : Scheme.{u}} (W : Y.Opens)
    (T : CategoryTheory.Over W) :
    (((Opens.grothendieckTopology ↥Y).over W).over T).WEqualsLocallyBijective
      AddCommGrpCat.{u} :=
  inferInstance

/-- **The opens functor of an iso of schemes is final.** Immediate from
`opensMapEquivOfIso` (an equivalence is final); the `Final` fact needed by
`pullbackObjUnitToUnit`. Supplied via `haveI` at use sites (instance resolution cannot invert
`φ.inv.base`). -/
private theorem opensMap_final_of_schemeIso {Y Z : Scheme.{u}} (φ : Y ≅ Z) :
    (Opens.map φ.inv.base).Final :=
  DCAG.Topology.final_opensMap φ.inv.base

private instance final_opensMap_of_schemeIso {Y Z : Scheme.{u}} (φ : Y ≅ Z) :
    (Opens.map φ.inv.base).Final :=
  opensMap_final_of_schemeIso φ

/-- `Scheme.Modules.pullback`, with both ends spelled `SheafOfModules …` rather than `·.Modules`.

`SheafOfModules.Presentation.map` is stated over `SheafOfModules.{u} R ⥤ SheafOfModules.{u} S`, and
`Scheme.Modules` is a structure copy of `SheafOfModules` with its own `Category` instance, so an
instance proved about `Scheme.Modules.pullback k` at its own type is not the instance
`Presentation.map` asks for. Naming the functor here fixes the spelling for both. -/
noncomputable def pullbackFunctor {A B : Scheme.{u}} (k : A ⟶ B) :
    SheafOfModules.{u} B.ringCatSheaf ⥤ SheafOfModules.{u} A.ringCatSheaf :=
  Scheme.Modules.pullback k

/-- Pullback preserves colimits, being a left adjoint. -/
private instance pullbackFunctor_preservesColimitsOfSize {A B : Scheme.{u}} (k : A ⟶ B) :
    PreservesColimitsOfSize.{u, u} (pullbackFunctor k) :=
  (Scheme.Modules.pullbackPushforwardAdjunction k).leftAdjoint_preservesColimits

/-- The canonical comparison out of the pullback of the unit module along an iso of schemes is an
isomorphism.

Mathlib's `SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal` says exactly this, but search
cannot apply it here: it has to unify `pullbackObjUnitToUnit ?φ` against the goal, and the
`[(pushforward ?φ).IsRightAdjoint]` argument of `pullbackObjUnitToUnit` is a synthetic instance
metavariable, so unification must synthesize it before `?φ` is known and then compare the result at
reducible transparency. Restating the conclusion here, with the arguments the goal has, moves that
comparison into a term elaboration, where it is done at default transparency. -/
instance isIso_pullbackObjUnitToUnit_schemeIso {Y Z : Scheme.{u}} (φ : Y ≅ Z) :
    IsIso (SheafOfModules.pullbackObjUnitToUnit (φ.inv.toRingCatSheafHom)) :=
  SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal _

/-- **Pullback along an iso of schemes sends the unit module to the unit module**.

For an isomorphism of schemes `φ : Y ≅ Z`, the pullback functor along `φ.inv : Z ⟶ Y` carries the
structure-sheaf (unit) module of `Y` to that of `Z`. The underlying canonical comparison
`pullbackObjUnitToUnit` is an isomorphism because the site functor `Opens.map φ.inv.base` of an iso
of schemes is `Final` (`opensMap_final_of_schemeIso`). This is the `F.obj (unit R) ≅ unit S` datum
consumed by `Presentation.map` along `pullback φ.inv` in `presentationPullbackOfSchemeIso`. -/
private noncomputable def pullbackSchemeIsoUnitIso {Y Z : Scheme.{u}} (φ : Y ≅ Z) :
    (pullbackFunctor φ.inv).obj (SheafOfModules.unit Y.ringCatSheaf) ≅
      SheafOfModules.unit Z.ringCatSheaf :=
  @asIso _ _ _ _ (SheafOfModules.pullbackObjUnitToUnit (φ.inv.toRingCatSheafHom))
    (isIso_pullbackObjUnitToUnit_schemeIso φ)

-- Mapping the presentation through pullback requires the colimit-preservation instance chain.
/-- **A presentation transports across the pullback by an iso of schemes** (step 4).

Given an isomorphism of schemes `φ : Y ≅ Z` and a `SheafOfModules.Presentation` of a module `N` on
`Y`, the geometric pullback `(pullback φ.inv).obj N` of `N` to `Z` admits a presentation. It is
`Presentation.map` along the colimit-preserving pullback functor `pullback φ.inv`, using
the unit-iso
`pullbackSchemeIsoUnitIso φ`. This is the affine-identification transport step of the keystone:
applied with `φ` the `IsAffineOpen.isoSpec` of the affine restriction, it moves the
presentation onto
a genuine `Spec`. -/
private noncomputable def presentationPullbackOfSchemeIso {Y Z : Scheme.{u}} (φ : Y ≅ Z)
    (N : Y.Modules) (P : N.Presentation) :
    ((Scheme.Modules.pullback φ.inv).obj N).Presentation :=
  SheafOfModules.Presentation.map.{u} P (pullbackFunctor φ.inv)
    (pullbackSchemeIsoUnitIso φ).symm

/-! ## Supplementary results — : the section-localization descent

The keystone `isLocalizedModule_basicOpen_descent` reduces (Hartshorne II.5.3 / Stacks
`lemma-invert-f-sections`) to a finite-cover sheaf-gluing argument.  The single geometric input
is the **per-cover-element** fact that on each `D(r)` of a finite cover `{D(r_j)}` of `Spec R`
(with `D(r_j) ≤ q.X i`), the basic-open restriction `Γ(M, D(r)) → Γ(M, D(f) ⊓ D(r))` is a
localization at `powers f` — this is exactly the local-tilde data transported to sections, and
is the gated hypothesis `Hfr` below.  Given `Hfr` (for every `r` whose `D(r)` sits inside a cover
member, hence also for the overlaps `D(r r')`), the descent is pure sheaf theory: separatedness
gives the `exists_of_eq` field, gluing the patched compatible family gives `surj'`, and the global
`map_units` field holds for arbitrary `M` (`map_units_restrict_basicOpen`). -/

/-! ## Supplementary results — `IsLocalizedModule` transport for  Hfr

The section-transport iso `gammaPullbackImageIso` is only an additive-group (`Ab`) isomorphism,
semilinear over the *source-scheme* section ring, whereas the `Hfr` hypothesis of
`isLocalizedModule_basicOpen_descent_of_cover` is an `IsLocalizedModule` statement `R`-linear over
the base ring `R`. Two Mathlib-absent transport ingredients bridge the gap:

* **(I)** `isLocalizedModule_of_ringEquiv_semilinear` — transport `IsLocalizedModule S g` across a
  ring-iso-`σ`-semilinear `AddEquiv` pair. Mathlib only has the same-ring `of_linearEquiv` /
  `of_linearEquiv_right`; the section iso crosses a ring iso, so this is the genuine gap.
* **(II)** `isLocalizedModule_restrictScalars_powers_algebraMap` — a localization at
  `powers (algebraMap R Rr f)` over a base-changed ring `Rr` (here `R` localized at `r`) is, after
  restriction of scalars, a localization at `powers f` over `R`.

Both are pure module algebra and Mathlib-absent at the pinned commit; project-bespoke. -/

/-- **(I) Ring-iso-semilinear `IsLocalizedModule` transport.** Given a ring isomorphism
`σ : R ≃+* R'`, two `σ`-semilinear additive isomorphisms `e₁ : M₁ ≃+ N₁`, `e₂ : M₂ ≃+ N₂` (i.e.
`eᵢ (a • x) = σ a • eᵢ x`), and an `R'`-linear map `h : N₁ →ₗ[R'] N₂` intertwining a localization
map `g` with the `eᵢ` (`h (e₁ x) = e₂ (g x)`), the map `h` is a localization at the image submonoid
`S.map σ`. Mathlib only provides the same-ring `IsLocalizedModule.of_linearEquiv`; this crosses a
ring iso, the form needed to turn the `Ab`/semilinear section iso `gammaPullbackImageIso` into the
`R`-linear `Hfr` data. -/
private theorem isLocalizedModule_of_ringEquiv_semilinear
    {R R' : Type*} [CommRing R] [CommRing R'] (σ : R ≃+* R')
    {M₁ M₂ N₁ N₂ : Type*}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N₁] [Module R' N₁] [AddCommGroup N₂] [Module R' N₂]
    (S : Submonoid R)
    (g : M₁ →ₗ[R] M₂) [IsLocalizedModule S g]
    (e₁ : M₁ ≃+ N₁) (e₂ : M₂ ≃+ N₂)
    (he₁ : ∀ (a : R) (x : M₁), e₁ (a • x) = σ a • e₁ x)
    (he₂ : ∀ (a : R) (x : M₂), e₂ (a • x) = σ a • e₂ x)
    (h : N₁ →ₗ[R'] N₂)
    (hh : ∀ x, h (e₁ x) = e₂ (g x)) :
    IsLocalizedModule (S.map (σ : R →+* R')) h where
  map_units x := by
    obtain ⟨s, hs, hsx⟩ := x.2
    rw [Module.End.isUnit_iff]
    have hsrc := IsLocalizedModule.map_units g ⟨s, hs⟩
    rw [Module.End.isUnit_iff] at hsrc
    have hfun : (⇑(algebraMap R' (Module.End R' N₂) (↑x : R')))
        = ⇑e₂ ∘ ⇑(algebraMap R (Module.End R M₂) (⟨s, hs⟩ : S)) ∘ ⇑e₂.symm := by
      funext y
      rw [Module.algebraMap_end_apply, Function.comp_apply, Function.comp_apply,
        Module.algebraMap_end_apply, he₂, e₂.apply_symm_apply]
      congr 1
      exact hsx.symm
    rw [hfun]
    exact e₂.bijective.comp (hsrc.comp e₂.symm.bijective)
  surj y := by
    obtain ⟨⟨x, s⟩, hx⟩ := IsLocalizedModule.surj S g (e₂.symm y)
    refine ⟨⟨e₁ x, ⟨σ ↑s, ↑s, s.2, rfl⟩⟩, ?_⟩
    have he : e₂ ((↑s : R) • e₂.symm y) = e₂ (g x) := congrArg e₂ hx
    rw [he₂, e₂.apply_symm_apply, ← hh] at he
    exact he
  exists_of_eq {y₁ y₂} heq := by
    have h1 : e₂ (g (e₁.symm y₁)) = e₂ (g (e₁.symm y₂)) := by
      rwa [← hh, ← hh, e₁.apply_symm_apply, e₁.apply_symm_apply]
    obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := S) (f := g) (e₂.injective h1)
    refine ⟨⟨σ ↑c, ↑c, c.2, rfl⟩, ?_⟩
    have hc' : (↑c : R) • e₁.symm y₁ = (↑c : R) • e₁.symm y₂ := hc
    have hcc := congrArg e₁ hc'
    rw [he₁, he₁, e₁.apply_symm_apply, e₁.apply_symm_apply] at hcc
    exact hcc

/-- A power of `f` acts as its image `algebraMap R Rr f ^ n` in a scalar tower. -/
private lemma pow_smul_eq_of_algebraMap_pow_eq {R Rr V : Type*} [CommRing R] [CommRing Rr]
    [Algebra R Rr] [AddCommGroup V] [Module R V] [Module Rr V] [IsScalarTower R Rr V]
    {f : R} {n : ℕ} {s : Rr} (hn : algebraMap R Rr f ^ n = s) (y : V) :
    (f ^ n : R) • y = s • y := by
  rw [← hn, ← map_pow, algebraMap_smul]

/-- **(II) Localization at a base-changed submonoid descends to the base ring.** If `g` is
`Rr`-linear and exhibits a localization at `powers (algebraMap R Rr f)` over a base-changed ring
`Rr` (an algebra over `R` — here `R` localized at some `r`), then its restriction of scalars to `R`
is a localization
at `powers f` over `R`. This lets the `R_r`-level localization that the affine case (`IsIso
fromTildeΓ`) produces
on the slice `Spec R_r` be read back as the `R`-level `Hfr` data the cover-form descent consumes.
Mathlib-absent; -/
private theorem isLocalizedModule_restrictScalars_powers_algebraMap
    {R Rr : Type*} [CommRing R] [CommRing Rr] [Algebra R Rr]
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [Module Rr M₁] [IsScalarTower R Rr M₁]
    [AddCommGroup M₂] [Module R M₂] [Module Rr M₂] [IsScalarTower R Rr M₂]
    (f : R) (g : M₁ →ₗ[Rr] M₂)
    [IsLocalizedModule (Submonoid.powers (algebraMap R Rr f)) g] :
    IsLocalizedModule (Submonoid.powers f) (g.restrictScalars R) where
  map_units x := by
    obtain ⟨n, hn⟩ := x.2
    have hn' : f ^ n = ↑x := hn
    rw [Module.End.isUnit_iff]
    have hmem : (algebraMap R Rr f) ^ n ∈ Submonoid.powers (algebraMap R Rr f) := ⟨n, rfl⟩
    have hsrc := IsLocalizedModule.map_units g ⟨_, hmem⟩
    rw [Module.End.isUnit_iff] at hsrc
    have hfun : ⇑(algebraMap R (Module.End R M₂) (↑x : R))
        = ⇑(algebraMap Rr (Module.End Rr M₂) ((algebraMap R Rr f) ^ n)) := by
      funext z
      rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply, ← hn']
      exact pow_smul_eq_of_algebraMap_pow_eq rfl z
    rwa [hfun]
  surj y := by
    obtain ⟨⟨x, s⟩, hx⟩ := IsLocalizedModule.surj (Submonoid.powers (algebraMap R Rr f)) g y
    obtain ⟨n, hn⟩ := s.2
    have hn' : (algebraMap R Rr f) ^ n = ↑s := hn
    refine ⟨⟨x, ⟨f ^ n, n, rfl⟩⟩, ?_⟩
    change (f ^ n : R) • y = (g.restrictScalars R) x
    rwa [pow_smul_eq_of_algebraMap_pow_eq hn' y, LinearMap.coe_restrictScalars]
  exists_of_eq {x₁ x₂} heq := by
    obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers (algebraMap R Rr f))
      (f := g) heq
    obtain ⟨n, hn⟩ := c.2
    have hn' : (algebraMap R Rr f) ^ n = ↑c := hn
    refine ⟨⟨f ^ n, n, rfl⟩, ?_⟩
    change (f ^ n : R) • x₁ = (f ^ n : R) • x₂
    rwa [pow_smul_eq_of_algebraMap_pow_eq hn', pow_smul_eq_of_algebraMap_pow_eq hn']

/-! ## Supplementary results — Hfr: pullback-section transport

The remaining gated ingredient of the named keystone
`isLocalizedModule_basicOpen_descent` is the **section-level** analogue of the affine case's
object-level
transport: for an open immersion `f : X ⟶ Y` and a sheaf of modules `M` on `Y`, the sections of the
geometric pullback `(pullback f).obj M` over an open `U ⊆ X` are canonically identified with the
sections of `M` over the image `f ''ᵁ U`.

The construction is `Γ(-, U)` applied to the inverse of Mathlib's `restrictFunctorIsoPullback f`
(`restrictFunctor f ≅ pullback f`) at `M`, using the *definitional* identity
`Γ((restrictFunctor f).obj M, U) = Γ(M, f ''ᵁ U)` (`Scheme.Modules.restrict_obj`, `rfl`). Because
both sides are `Γ(-, U)` of a single fixed module isomorphism, naturality in `U` (intertwining the
presheaf restriction maps) is free: it is the naturality of the underlying abelian-presheaf
morphism. Mathlib-absent at the pinned commit; project-bespoke. -/

/-- **Global sections of a pullback along an open immersion are sections over the image**
(the affine case, Hfr section transport, general open). For an open immersion `f : X ⟶ Y`, a sheaf
of modules
`M` on `Y`, and an open `U ⊆ X`, the additive groups of sections satisfy
`Γ((pullback f).obj M, U) ≅ Γ(M, f ''ᵁ U)`. This is `Γ(-, U)` of `(restrictFunctorIsoPullback f)⁻¹`
at `M`; the codomain is `Γ((restrictFunctor f).obj M, U) = Γ(M, f ''ᵁ U)` definitionally.
Naturality in `U` is `gammaPullbackImageIso_hom_naturality`. -/
noncomputable def gammaPullbackImageIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (M : Y.Modules) (U : X.Opens) :
    Γ((Scheme.Modules.pullback f).obj M, U) ≅ Γ(M, f ''ᵁ U) :=
  (Scheme.Modules.toPresheaf X ⋙ (CategoryTheory.evaluation _ _).obj (Opposite.op U)).mapIso
    ((Scheme.Modules.restrictFunctorIsoPullback f).symm.app M)

/-- **The pullback-section comparison intertwines the restriction maps** (the affine case, Hfr,
naturality).
For opens `V ≤ U` of `X`, `gammaPullbackImageIso` commutes with the presheaf restriction maps of
`(pullback f).obj M` and of `M` (along the image inclusion `f ''ᵁ V ≤ f ''ᵁ U`). This is the
naturality of the underlying morphism of abelian presheaves. -/
theorem gammaPullbackImageIso_hom_naturality {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f]
    (M : Y.Modules) {U V : X.Opens} (i : V ⟶ U) :
    ((Scheme.Modules.pullback f).obj M).presheaf.map i.op ≫ (gammaPullbackImageIso f M V).hom
      = (gammaPullbackImageIso f M U).hom ≫ M.presheaf.map (f.opensFunctor.map i).op :=
    (((Scheme.Modules.restrictFunctorIsoPullback f).symm.app M).hom.mapPresheaf).naturality i.op

/- **Global sections of a pullback along an open immersion are sections over the range**
(the affine case, Hfr section transport). The `U = ⊤` instance of `gammaPullbackImageIso`:
`Γ((pullback f).obj M, ⊤) ≅ Γ(M, f.opensRange)`, using `f ''ᵁ ⊤ = f.opensRange`. Once this lands
the named-form descent `isLocalizedModule_basicOpen_descent` and the affine case follow. -/
/-- **Open-immersion structure-sheaf ring iso on an image open** (the affine case, Hfr
semilinearity).
For an open immersion `j : X ⟶ Y` and an open `V ⊆ X`, the immersion is an isomorphism onto its
image `j ''ᵁ V`, so pulling structure-sheaf sections back gives a ring isomorphism
`σ_V : Γ(X, V) ≃+* Γ(Y, j ''ᵁ V)`. This is `(j.appIso V)⁻¹` packaged as a `RingEquiv`; it is the
`σ` along which `gammaPullbackImageIso_hom_semilinear` is semilinear, the form bridge (I)
`isLocalizedModule_of_ringEquiv_semilinear` consumes.

The direction is source `→` image (so `σ_V a` lands in `Γ(Y, j ''ᵁ V)` for `a : Γ(X, V)`, the
section ring acting on the pullback module's sections). -/
noncomputable def gammaImageRingEquiv {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
    (V : X.Opens) : Γ(X, V) ≃+* Γ(Y, j ''ᵁ V) :=
  (j.appIso V).commRingCatIsoToRingEquiv.symm

/-- **Semilinearity of the pullback section transport** (semilinearity step). The forward map
of `gammaPullbackImageIso` is `σ_V`-semilinear (`σ_V = gammaImageRingEquiv`): for `a : Γ(X, V)` a
section of the structure sheaf and `x` a section of the pullback module,
`hom (a • x) = σ_V a • hom x`. The pullback-side action is the structure-sheaf action through
the pullback's `mapPresheaf`; the action on the `M` side is `M`'s action through `σ_V`. -/
theorem gammaPullbackImageIso_hom_semilinear {X Y : Scheme.{u}} (j : X ⟶ Y)
    [IsOpenImmersion j]
    (M : Y.Modules) (V : X.Opens) (a : Γ(X, V))
    (x : Γ((Scheme.Modules.pullback j).obj M, V)) :
    (gammaPullbackImageIso j M V).hom (a • x)
      = gammaImageRingEquiv j V a • (gammaPullbackImageIso j M V).hom x := by
  -- `gammaPullbackImageIso j M V`'s forward map is `Γ(-, V)` of the `Ab`-morphism
  -- `ψ := ((restrictFunctorIsoPullback j).symm.app M).hom`, i.e. the section map `ψ.app V`.
  simp only [gammaPullbackImageIso, Functor.mapIso_hom, Functor.comp_map,
    Scheme.Modules.toPresheaf_map]
  -- `ψ.app V` is `Γ(X, V)`-linear (`Hom.app_smul`): `ψ.app V (a • x) = a • ψ.app V x`, the
  -- `Γ(X, V)`-action being `restrictFunctor`'s `restrictScalars`-action along `(j.appIso V).inv`.
  -- `refine … .trans ?_` rather than `erw`: the final defeq check of `refine` absorbs the
  -- instance-path mismatch in the `Γ(X, V)`-action that `rw` cannot abstract across.
  refine (Scheme.Modules.Hom.app_smul _ a x).trans ?_
  -- The `restrictScalars` action `a •_{restrict} m` is defeq to `(j.appIso V).inv a •_M m`,
  -- and `σ_V a = gammaImageRingEquiv j V a = (j.appIso V).inv a`, so the two sides agree by `rfl`.
  rfl

end Scheme.Modules

end BasicOpenPresentationDescent

end AlgebraicGeometry
