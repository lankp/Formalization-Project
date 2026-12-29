/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/FunctorialityQuasiCoherent/Basic/BasicOpenLocalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.PresentationDescent
import all SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.PresentationDescent

/-!
# Pushforward of quasi-coherent modules: basic-open section localization

Part 3 of the proof of `AlgebraicGeometry.pushforward_isQuasicoherent`.

For a quasi-coherent sheaf of modules `M` on a scheme `X`, an affine open `U` and
`f : Γ(X, U)`, the section restriction `Γ(M, U) → Γ(M, X.basicOpen f)` is a localization at
`powers f`: first on `Spec R`, then on an arbitrary scheme through the pullback along
`hU.fromSpec`, which preserves quasi-coherence.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.restrictBasicOpenₗ`: the `Γ(X, U)`-linear section
  restriction `Γ(M, U) → Γ(M, X.basicOpen f)`.

## References

* [Stacks Project, Tag 01LC](https://stacks.math.columbia.edu/tag/01LC)
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry

open CategoryTheory Limits

section BasicOpenPresentationDescent

open CategoryTheory Limits TopologicalSpace Topology

namespace Scheme.Modules

variable {X : Scheme.{u}}

/-! ## Supplementary results — Hfr: combined algebra transport

The two `IsLocalizedModule` bridges (I) `isLocalizedModule_of_ringEquiv_semilinear` and (II)
`isLocalizedModule_restrictScalars_powers_algebraMap` are chained into a single transport lemma:
the localization that the affine case (`IsIso fromTildeΓ`) produces on the slice `Spec R_r` (a
localization at
`powers f'` over the section ring `S`) is read back, across the `σ`-semilinear section isos and the
base change `R → A` (`A = R_r`), as a localization at `powers f` over the base ring `R`. -/

/-- **(I)+(II) combined: ring-iso-semilinear localization transport descending to the base ring.**

Given a base ring `R`, an `R`-algebra `A`, a ring iso `σ : S ≃+* A` carrying `f' : S` to
`algebraMap R A f`, a localization `g` at `powers f'` over `S`, two `σ`-semilinear additive
isomorphisms `e₁, e₂` onto `A`-modules (also `R`-modules via the scalar tower `R → A`), and an
`A`-linear map `h` intertwining `g` with the `eᵢ` (`h (e₁ x) = e₂ (g x)`), the restriction of
scalars of `h` to `R` is a localization at `powers f` over `R`.

This is the algebra core of the the affine case `Hfr` transport: bridge (I)
(`isLocalizedModule_of_ringEquiv_semilinear`) moves the localization across the ring iso to
`powers (algebraMap R A f)` over `A`, then bridge (II)
(`isLocalizedModule_restrictScalars_powers_algebraMap`) descends it to `powers f` over `R`. -/
@[ega "0 1.5.2" "special case"]
private theorem isLocalizedModule_powers_transport
    {R A S : Type*} [CommRing R] [CommRing A] [CommRing S] [Algebra R A]
    (σ : S ≃+* A) (f : R) (f' : S) (hf : σ f' = algebraMap R A f)
    {M₁ M₂ N₁ N₂ : Type*}
    [AddCommGroup M₁] [Module S M₁] [AddCommGroup M₂] [Module S M₂]
    [AddCommGroup N₁] [Module A N₁] [Module R N₁] [IsScalarTower R A N₁]
    [AddCommGroup N₂] [Module A N₂] [Module R N₂] [IsScalarTower R A N₂]
    (g : M₁ →ₗ[S] M₂) [IsLocalizedModule (Submonoid.powers f') g]
    (e₁ : M₁ ≃+ N₁) (e₂ : M₂ ≃+ N₂)
    (he₁ : ∀ (a : S) (x : M₁), e₁ (a • x) = σ a • e₁ x)
    (he₂ : ∀ (a : S) (x : M₂), e₂ (a • x) = σ a • e₂ x)
    (h : N₁ →ₗ[A] N₂)
    (hh : ∀ x, h (e₁ x) = e₂ (g x)) :
    IsLocalizedModule (Submonoid.powers f) (h.restrictScalars R) := by
  have hI : IsLocalizedModule ((Submonoid.powers f').map (σ : S →+* A)) h :=
    isLocalizedModule_of_ringEquiv_semilinear σ (Submonoid.powers f') g e₁ e₂ he₁ he₂ h hh
  have key : (Submonoid.powers f').map (σ : S →+* A) = Submonoid.powers (algebraMap R A f) := by
    rw [Submonoid.map_powers]
    exact congrArg Submonoid.powers hf
  rw [key] at hI
  have := hI
  exact isLocalizedModule_restrictScalars_powers_algebraMap f h

/-! ## Supplementary results — the affine case section-transport producer

The geometric producer chain manufacturing the basic-open `Hfr` datum from the per-element
transport. -/

/-! ## Supplementary results — the affine case section-transport producer (b-flocus/c/d/TOP)

The remaining producer chain assembling the basic-open `Hfr` datum (consumed by
`isLocalizedModule_basicOpen_descent_of_basicOpen_cover`) from the per-element transport
`pullback_composite_immersion_isIso_fromTildeΓ` via the algebra combiner
`isLocalizedModule_powers_transport`.   -/

/- **(producer, b-flocus, image of a basic open).** The image under
`j = compositeBasicOpenImmersion`
of a basic open `D(f')` of the affine slice is the `Spec R` basic open of the transported section
`(j.appIso ⊤).inv ((ΓSpecIso _).inv f')`.  Instantiates `image_basicOpen_of_affine` at the concrete
composite immersion. -/

/-- **The `Γ(X,U)`-linear section restriction map of a sheaf of modules.** For `M : X.Modules` and
an inclusion of opens `i : V ⟶ U`, the presheaf restriction `Γ(M, U) → Γ(M, V)` is `Γ(X, U)`-linear
when `Γ(M, V)` carries the `Γ(X, U)`-module structure restricted along `X.presheaf.map i.op`
(`Module.compHom`). Linearity is `Scheme.Modules.map_smul`. the linear-map packaging
of the section restriction needed to state `IsLocalizedModule` for a general scheme (Mathlib's
presheaf-of-modules restriction is semilinear, not bundled this way). -/
private noncomputable def restrictₗ {X : Scheme.{u}} (M : X.Modules) {U V : X.Opens} (i : V ⟶ U) :
    letI : Module Γ(X, U) Γ(M, V) := Module.compHom _ (X.presheaf.map i.op).hom
    Γ(M, U) →ₗ[Γ(X, U)] Γ(M, V) :=
  letI : Module Γ(X, U) Γ(M, V) := Module.compHom _ (X.presheaf.map i.op).hom
  { toFun := fun x => M.presheaf.map i.op x
    map_add' := map_add _
    map_smul' := fun r x => Scheme.Modules.map_smul M i r x }

/-- **Basic-open section localization along an abstract affine open immersion.** For an open
immersion `j : Spec S ⟶ X` with the datum `IsIso (fromTildeΓ ((pullback j).obj M))`, a slice
element `f' : S`, and `f : Γ(X, j ''ᵁ ⊤)` with `σ f' = f`
(`σ = (ΓSpecIso S)⁻¹ ≫ gammaImageRingEquiv j ⊤`), the section restriction
`Γ(M, j ''ᵁ ⊤) → Γ(M, j ''ᵁ D(f'))` is `IsLocalizedModule (powers f)` over `Γ(X, j ''ᵁ ⊤)`.

The proof mirrors `section_localization_hfr_aux` but over an arbitrary ambient scheme `X` (so the
localization ring is the *local* section ring `A = Γ(X, j ''ᵁ ⊤)`, not a global `R`): the engine
`isLocalizedModule_restrict_of_isIso_fromTildeΓ` localizes the slice restriction `g` over `S`, the
`σ`-semilinear section comparisons `e₁, e₂` (`gammaPullbackImageIso`) intertwine `g` with the
`M`-side restriction `h = restrictₗ M ii`, and `isLocalizedModule_powers_transport` (with base
ring `R = A`, so the base change is trivial) transports the localization across `σ` to
`powers (σ f') = powers f`. -/
private theorem section_localization_hfr_aux_general {X : Scheme.{u}} {S : CommRingCat.{u}}
    (M : X.Modules) (j : Spec S ⟶ X) [IsOpenImmersion j]
    (hP1 : IsIso (Scheme.Modules.fromTildeΓ ((Scheme.Modules.pullback j).obj M)))
    (f : Γ(X, j ''ᵁ (⊤ : (Spec S).Opens))) (f' : S)
    (hf' : (gammaImageRingEquiv j ⊤) ((Scheme.ΓSpecIso S).inv f') = f) :
    letI : Module Γ(X, j ''ᵁ (⊤ : (Spec S).Opens)) Γ(M, j ''ᵁ (PrimeSpectrum.basicOpen f')) :=
      Module.compHom _ (X.presheaf.map (j.opensFunctor.map (homOfLE le_top)).op).hom
    IsLocalizedModule (Submonoid.powers f)
      (show Γ(M, j ''ᵁ (⊤ : (Spec S).Opens)) →ₗ[Γ(X, j ''ᵁ (⊤ : (Spec S).Opens))]
          Γ(M, j ''ᵁ (PrimeSpectrum.basicOpen f')) from
        restrictₗ M (j.opensFunctor.map (homOfLE (le_top : PrimeSpectrum.basicOpen f' ≤ ⊤)))) := by
  let M' := (Scheme.Modules.pullback j).obj M
  have : IsIso (Scheme.Modules.fromTildeΓ M') := hP1
  let σ : (S : Type _) ≃+* (Γ(X, j ''ᵁ (⊤ : (Spec S).Opens)) : Type _) :=
    (Scheme.ΓSpecIso S).symm.commRingCatIsoToRingEquiv.trans (gammaImageRingEquiv j ⊤)
  have hf : σ f' = algebraMap _ _ f := hf'
  let ii : (j ''ᵁ (PrimeSpectrum.basicOpen f') : X.Opens) ⟶ j ''ᵁ (⊤ : (Spec S).Opens) :=
    j.opensFunctor.map (homOfLE le_top)
  let iAN₂ : Module (Γ(X, j ''ᵁ (⊤ : (Spec S).Opens)) : Type _)
      (ToType Γ(M, j ''ᵁ (PrimeSpectrum.basicOpen f'))) :=
    Module.compHom _ (X.presheaf.map ii.op).hom
  let e₁ := (gammaPullbackImageIso j M ⊤).addCommGroupIsoToAddEquiv
  let e₂ := (gammaPullbackImageIso j M (PrimeSpectrum.basicOpen f')).addCommGroupIsoToAddEquiv
  let g := ((modulesSpecToSheaf.obj M').presheaf.map
    (homOfLE (le_top : PrimeSpectrum.basicOpen f' ≤ ⊤)).op).hom
  have : IsLocalizedModule (Submonoid.powers f') g :=
    isLocalizedModule_restrict_of_isIso_fromTildeΓ M' f'
  let h : ToType Γ(M, j ''ᵁ (⊤ : (Spec S).Opens)) →ₗ[(Γ(X, j ''ᵁ (⊤ : (Spec S).Opens)) : Type _)]
      ToType Γ(M, j ''ᵁ (PrimeSpectrum.basicOpen f')) :=
    { toFun := fun m => (M.presheaf.map ii.op) m
      map_add' := fun x y => map_add _ x y
      map_smul' := fun a m => Scheme.Modules.map_smul M ii a m }
  have he₁ : ∀ (a : (S : Type _))
      (x : ToType ((modulesSpecToSheaf.obj M').presheaf.obj (.op ⊤))),
      e₁ (a • x) = σ a • e₁ x :=
    fun a x => gammaPullbackImageIso_hom_semilinear j M ⊤ ((Scheme.ΓSpecIso S).inv a) x
  have key0 := j.appIso_inv_naturality (U := (⊤ : (Spec S).Opens))
    (V := PrimeSpectrum.basicOpen f') (homOfLE le_top).op
  have he₂ : ∀ (a : (S : Type _))
      (x : ToType ((modulesSpecToSheaf.obj M').presheaf.obj (.op (PrimeSpectrum.basicOpen f')))),
      e₂ (a • x) = σ a • e₂ x := by
    intro a x
    have h1 := gammaPullbackImageIso_hom_semilinear j M (PrimeSpectrum.basicOpen f')
      ((Spec S).presheaf.map (homOfLE le_top).op ((Scheme.ΓSpecIso S).inv a)) x
    have key : (gammaImageRingEquiv j (PrimeSpectrum.basicOpen f'))
          ((Spec S).presheaf.map (homOfLE le_top).op ((Scheme.ΓSpecIso S).inv a))
        = (X.presheaf.map ii.op).hom (σ a) :=
      congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso S).inv a)) key0
    exact h1.trans (congrArg (· • e₂ x) key)
  have hh : ∀ x, h (e₁ x) = e₂ (g x) := by
    intro x
    have hn := ConcreteCategory.congr_hom
      (gammaPullbackImageIso_hom_naturality j M
        (homOfLE (le_top : PrimeSpectrum.basicOpen f' ≤ ⊤))) x
    -- `exact` rather than `simp only [comp_apply] at hn`: `PrimeSpectrum.basicOpen f'` appears at
    -- `Opens (PrimeSpectrum ↑S)` where the presheaf wants `Opens ↥(Spec S)`, so `hn` is not
    -- type-correct at `implicit` transparency and `simp` refuses silently. The composition is
    -- unfolded by the final defeq check instead.
    exact hn.symm
  exact isLocalizedModule_powers_transport σ f f' hf g e₁ e₂ he₁ he₂ h hh

/-! ## Supplementary results — the open-immersion case single-chart transport

The general-scheme keystone that statement
(`isLocalizedModule_basicOpen`): for a quasi-coherent sheaf of modules `M` on an *arbitrary* scheme
`X`, an affine open `U`, and `f : Γ(X, U)`, the section restriction `Γ(M, U) → Γ(M, D(f))` is
`IsLocalizedModule (powers f)` over `Γ(X, U)`.

It is the single-chart affine transport on top of the core construction: pull `M` back along the
affine immersion
`hU.fromSpec : Spec Γ(X, U) ⟶ X` (range `U`), so the pullback `M'` is quasi-coherent on
`Spec Γ(X, U)`, where the affine case gives `IsIso M'.fromTildeΓ`; the engine
`isLocalizedModule_restrict_of_isIso_fromTildeΓ` localizes the slice restriction over `Γ(X, U)`,
and the `σ`-semilinear section comparison `gammaPullbackImageIso` (bridge (I)
`isLocalizedModule_of_ringEquiv_semilinear`) transports it to the `M`-side restriction. No
cover-and-glue: `U` is already affine, so there is a single chart. -/

/-- **The `Γ(X,U)`-linear restriction of sections to a basic open `D(f)`** (`f : Γ(X, U)`). The
section restriction `Γ(M, U) → Γ(M, X.basicOpen f)` is `Γ(X, U)`-linear, where
`Γ(M, X.basicOpen f)` carries any `Γ(X, U)`-module structure compatible (via `IsScalarTower`)
with its native `Γ(X, X.basicOpen f)`-module structure and the canonical `Γ(X, U)`-algebra map
`Γ(X, U) → Γ(X, X.basicOpen f)` (the restriction `X.presheaf.map`). Linearity combines
`Scheme.Modules.map_smul` with the scalar tower. -/
noncomputable def restrictBasicOpenₗ {X : Scheme.{u}} (M : X.Modules) {U : X.Opens}
    (f : Γ(X, U))
    [Module Γ(X, U) Γ(M, X.basicOpen f)]
    [IsScalarTower Γ(X, U) Γ(X, X.basicOpen f) Γ(M, X.basicOpen f)] :
    Γ(M, U) →ₗ[Γ(X, U)] Γ(M, X.basicOpen f) where
  toFun := fun x => M.presheaf.map (homOfLE (X.basicOpen_le f)).op x
  map_add' := map_add _
  map_smul' := fun r x => by
    change M.presheaf.map (homOfLE (X.basicOpen_le f)).op (r • x) = r • _
    rw [Scheme.Modules.map_smul M (homOfLE (X.basicOpen_le f)) r x,
      ← algebraMap_smul Γ(X, X.basicOpen f) r (M.presheaf.map (homOfLE (X.basicOpen_le f)).op x)]
    rfl

/-- **`fromSpec`-section coherence.** For an affine open `U` of a scheme `X`, the
`eqToHom`-transport `Γ(X, hU.fromSpec ''ᵁ ⊤) → Γ(X, U)` (along the equality
`hU.fromSpec ''ᵁ ⊤ = U`) equals the composite ring iso
`(hU.fromSpec.appIso ⊤).hom ≫ (ΓSpecIso Γ(X, U)).hom`. Equivalently, the section ring iso
`σ = (ΓSpecIso)⁻¹ ≫ gammaImageRingEquiv (fromSpec) ⊤` is, up to this `eqToHom` transport, the
identity. -/
private theorem fromSpec_image_top_section_coherence {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U)
    (eT : hU.fromSpec ''ᵁ (⊤ : (Spec Γ(X, U)).Opens) = U) :
    X.presheaf.map (eqToHom eT.symm).op
      = (hU.fromSpec.appIso (⊤ : (Spec Γ(X, U)).Opens)).hom ≫ (Scheme.ΓSpecIso Γ(X, U)).hom := by
  rw [← cancel_epi (X.presheaf.map (eqToHom eT).op),
    ← X.presheaf.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id, X.presheaf.map_id]
  rw [Scheme.Hom.appIso_hom', Scheme.Hom.appLE]
  have hnat := hU.fromSpec.naturality (eqToHom eT).op
  simp only [Category.assoc]
  rw [reassoc_of% hnat, hU.fromSpec_app_self]
  simp only [eqToHom_unop, eqToHom_map, eqToHom_op]
  simp only [Category.assoc]
  rw [eqToHom_trans_assoc, ← eqToHom_map (Spec Γ(X, U)).presheaf,
    ← (Spec Γ(X, U)).presheaf.map_comp_assoc]
  · rw [Subsingleton.elim (eqToHom _ ≫ (homOfLE _).op)
      (𝟙 (Opposite.op (⊤ : (Spec Γ(X, U)).Opens))),
      (Spec Γ(X, U)).presheaf.map_id, Category.id_comp, Iso.inv_hom_id]
  · rw [eT, hU.fromSpec_preimage_self]

/- **Section-localization for a quasi-coherent sheaf on `Spec R`.** For a quasi-coherent sheaf of
modules `M` on `Spec R` and
`f : R`, the section restriction `Γ(M, ⊤) → Γ(M, D(f))` exhibits the target as the localized module
`(powers f)⁻¹ Γ(M, ⊤)`, i.e. it is `IsLocalizedModule (powers f)` over `R`.

This is the clean named form of the affine case's downstream corollary: the affine case
(`isIso_fromTildeΓ_of_isQuasicoherent`) makes `M.fromTildeΓ` an isomorphism, and the affine engine
`isLocalizedModule_restrict_of_isIso_fromTildeΓ` then delivers all three `IsLocalizedModule` fields
at once. Mathlib has no `QCoh(Spec R) → section-localization` bridge. It is the
affine `X = Spec R`, `U = ⊤` instance of the general-scheme keystone
`isLocalizedModule_basicOpen` (the open-immersion case). -/
-- The multi-step eqToHom open-transport + bridge-(I) ring-iso assembly needs heartbeat headroom.
/-- **** Basic-open section localization from the the core construction,
given the datum directly.  For a sheaf of modules `M` on a scheme `X`, an affine open `U`, the the
affine case
hypothesis `hP1 : IsIso (fromTildeΓ ((pullback hU.fromSpec).obj M))`, and `f : Γ(X, U)`, the
consumer-facing basic-open section restriction `restrictBasicOpenₗ M f` is
`IsLocalizedModule (powers f)` over `Γ(X, U)`.

This is the mechanical eqToHom bridge from `section_localization_hfr_aux_general` (instantiated at
the affine immersion `j = hU.fromSpec`, slice element `f' = f`, image section `f_im = σ f`) to
`restrictBasicOpenₗ`: the open identifications `j ''ᵁ ⊤ = U` (`eT`) and
`j ''ᵁ D(f) = X.basicOpen f` (`IsAffineOpen.fromSpec_image_basicOpen`) plus the section ring iso
`ρ = X.presheaf.map (eqToHom eT.symm).op : Γ(X, j ''ᵁ ⊤) ≃+* Γ(X, U)` transport the localization
across (bridge (I) `isLocalizedModule_of_ringEquiv_semilinear`), the only non-trivial coherence
being `ρ (σ f) = f`, supplied by the crux `fromSpec_image_top_section_coherence`.  :
separates the genuinely-new QC-pullback from the mechanical transport. -/
private theorem isLocalizedModule_basicOpen_of_hP1 {X : Scheme.{u}} (M : X.Modules)
    {U : X.Opens} (hU : IsAffineOpen U)
    (hP1 : IsIso (Scheme.Modules.fromTildeΓ ((Scheme.Modules.pullback hU.fromSpec).obj M)))
    (f : Γ(X, U))
    [Module Γ(X, U) Γ(M, X.basicOpen f)]
    [IsScalarTower Γ(X, U) Γ(X, X.basicOpen f) Γ(M, X.basicOpen f)] :
    IsLocalizedModule (Submonoid.powers f) (restrictBasicOpenₗ M f) := by
  set j := hU.fromSpec with hj
  have eT : (j ''ᵁ (⊤ : (Spec Γ(X, U)).Opens)) = U :=
    (Scheme.Hom.image_top_eq_opensRange j).trans hU.opensRange_fromSpec
  have eB : (j ''ᵁ (PrimeSpectrum.basicOpen f)) = X.basicOpen f := hU.fromSpec_image_basicOpen f
  -- the image section `f_im = σ f` and the `hf'` discharge (rfl)
  set f_im : Γ(X, j ''ᵁ (⊤ : (Spec Γ(X, U)).Opens)) :=
    (gammaImageRingEquiv j ⊤) ((Scheme.ΓSpecIso Γ(X, U)).inv f) with hf_im
  have hf' : (gammaImageRingEquiv j ⊤) ((Scheme.ΓSpecIso Γ(X, U)).inv f) = f_im := rfl
  -- `ii : j ''ᵁ D(f) ⟶ j ''ᵁ ⊤` and the core localization over `A = Γ(X, j ''ᵁ ⊤)`
  set ii : (j ''ᵁ (PrimeSpectrum.basicOpen f) : X.Opens) ⟶ j ''ᵁ (⊤ : (Spec Γ(X, U)).Opens) :=
    j.opensFunctor.map (homOfLE (le_top : PrimeSpectrum.basicOpen f ≤ ⊤)) with hii
  let : Module Γ(X, j ''ᵁ (⊤ : (Spec Γ(X, U)).Opens))
      Γ(M, j ''ᵁ (PrimeSpectrum.basicOpen f)) :=
    Module.compHom _ (X.presheaf.map ii.op).hom
  have core : IsLocalizedModule (Submonoid.powers f_im)
      (show Γ(M, j ''ᵁ (⊤ : (Spec Γ(X, U)).Opens)) →ₗ[Γ(X, j ''ᵁ (⊤ : (Spec Γ(X, U)).Opens))]
          Γ(M, j ''ᵁ (PrimeSpectrum.basicOpen f)) from restrictₗ M ii) :=
    section_localization_hfr_aux_general M j hP1 f_im f hf'
  -- the ring iso `ρ : Γ(X, j ''ᵁ ⊤) ≃+* Γ(X, U)`
  have : IsIso (X.presheaf.map (eqToHom eT.symm).op) := inferInstance
  set ρ : Γ(X, j ''ᵁ (⊤ : (Spec Γ(X, U)).Opens)) ≃+* Γ(X, U) :=
    (asIso (X.presheaf.map (eqToHom eT.symm).op)).commRingCatIsoToRingEquiv with hρ
  -- `ρ (σ f) = f`, the crux coherence
  have hρf : ρ f_im = f := by
    have hcrux := fromSpec_image_top_section_coherence hU eT
    change (X.presheaf.map (eqToHom eT.symm).op).hom f_im = f
    rw [hcrux, hf_im, CommRingCat.comp_apply]
    change (Scheme.ΓSpecIso Γ(X, U)).hom.hom ((j.appIso ⊤).hom.hom
        ((j.appIso ⊤).inv.hom ((Scheme.ΓSpecIso Γ(X, U)).inv.hom f))) = f
    rw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
  -- additive isos `e₁ : Γ(M, j ''ᵁ ⊤) ≃+ Γ(M, U)`, `e₂ : Γ(M, j ''ᵁ D(f)) ≃+ Γ(M, X.basicOpen f)`
  have : IsIso (M.presheaf.map (eqToHom eT.symm).op) := inferInstance
  have : IsIso (M.presheaf.map (eqToHom eB.symm).op) := inferInstance
  set e₁ := (asIso (M.presheaf.map (eqToHom eT.symm).op)).addCommGroupIsoToAddEquiv with he₁def
  set e₂ := (asIso (M.presheaf.map (eqToHom eB.symm).op)).addCommGroupIsoToAddEquiv with he₂def
  -- semilinearity of `e₁`, `e₂` over `ρ`
  have he₁ : ∀ (a : Γ(X, j ''ᵁ (⊤ : (Spec Γ(X, U)).Opens)))
      (x : ToType Γ(M, j ''ᵁ (⊤ : (Spec Γ(X, U)).Opens))),
      e₁ (a • x) = ρ a • e₁ x := by
    intro a x
    exact Scheme.Modules.map_smul M (eqToHom eT.symm) a x
  have he₂ : ∀ (a : Γ(X, j ''ᵁ (⊤ : (Spec Γ(X, U)).Opens)))
      (x : ToType Γ(M, j ''ᵁ (PrimeSpectrum.basicOpen f))),
      e₂ (a • x) = ρ a • e₂ x := by
    intro a x
    change (M.presheaf.map (eqToHom eB.symm).op).hom
        ((X.presheaf.map ii.op).hom a • x) = ρ a • e₂ x
    rw [Scheme.Modules.map_smul M (eqToHom eB.symm) ((X.presheaf.map ii.op).hom a) x,
      ← algebraMap_smul Γ(X, X.basicOpen f) (ρ a) (e₂ x)]
    refine congrArg (· • (e₂ x)) ?_
    change (X.presheaf.map (eqToHom eB.symm).op).hom ((X.presheaf.map ii.op).hom a)
      = (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom (ρ a)
    change ((X.presheaf.map ii.op) ≫ (X.presheaf.map (eqToHom eB.symm).op)).hom a
      = ((X.presheaf.map (eqToHom eT.symm).op) ≫
          (X.presheaf.map (homOfLE (X.basicOpen_le f)).op)).hom a
    rw [← X.presheaf.map_comp, ← X.presheaf.map_comp]
    exact congrArg (fun m => (X.presheaf.map m).hom a) (Subsingleton.elim _ _)
  -- the intertwining `restrictBasicOpenₗ M f (e₁ x) = e₂ (g x)`
  have hh : ∀ x, restrictBasicOpenₗ M f (e₁ x)
      = e₂ ((show Γ(M, j ''ᵁ (⊤ : (Spec Γ(X, U)).Opens)) →ₗ[Γ(X, j ''ᵁ (⊤ : (Spec Γ(X, U)).Opens))]
          Γ(M, j ''ᵁ (PrimeSpectrum.basicOpen f)) from restrictₗ M ii) x) := by
    intro x
    change (M.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
        ((M.presheaf.map (eqToHom eT.symm).op).hom x)
      = (M.presheaf.map (eqToHom eB.symm).op).hom ((M.presheaf.map ii.op).hom x)
    change ((M.presheaf.map (eqToHom eT.symm).op) ≫
          (M.presheaf.map (homOfLE (X.basicOpen_le f)).op)).hom x
      = ((M.presheaf.map ii.op) ≫ (M.presheaf.map (eqToHom eB.symm).op)).hom x
    rw [← M.presheaf.map_comp, ← M.presheaf.map_comp]
    exact congrArg (fun m => (M.presheaf.map m).hom x) (Subsingleton.elim _ _)
  -- assemble bridge (I)
  have := core
  exact isLocalizedModule_powers_transport ρ f f_im hρf
    (show Γ(M, j ''ᵁ (⊤ : (Spec Γ(X, U)).Opens)) →ₗ[Γ(X, j ''ᵁ (⊤ : (Spec Γ(X, U)).Opens))]
          Γ(M, j ''ᵁ (PrimeSpectrum.basicOpen f)) from restrictₗ M ii)
    e₁ e₂ he₁ he₂ (restrictBasicOpenₗ M f) hh

/-! ## Supplementary results — pullback of QC along an open immersion

Route-1 chain L1–L6 building `isQuasicoherent_pullback_fromSpec`: the pullback of a quasi-coherent
sheaf of modules along the affine immersion `hU.fromSpec : Spec Γ(X, U) → X` is again
quasi-coherent.
This is the QC-pullback input the the open-immersion case final close `isLocalizedModule_basicOpen`
feeds to the affine case
(`isIso_fromTildeΓ_of_isQuasicoherent`). -/

/-- The inverse of `overRestrictEquiv`, with its domain spelled
`SheafOfModules V.toScheme.ringCatSheaf`. The companion of `overRestrictFunctor`, and named for
the same reason. -/
private noncomputable def overRestrictFunctorInv (V : X.Opens) :
    SheafOfModules.{u} V.toScheme.ringCatSheaf ⥤ SheafOfModules.{u} (X.ringCatSheaf.over V) :=
  (overRestrictEquiv V).inverse

/-- The inverse slice-to-geometric functor preserves colimits, being one half of an
equivalence. -/
private instance overRestrictFunctorInv_preservesColimitsOfSize (V : X.Opens) :
    PreservesColimitsOfSize.{u, u} (overRestrictFunctorInv V) :=
  Adjunction.leftAdjoint_preservesColimits (overRestrictEquiv V).symm.toAdjunction

/-- **The inverse slice-equivalence functor sends `unit` to `unit`.**
Dual to `overRestrictUnitIso`: the inverse functor of `overRestrictEquiv V` carries the
private structure-sheaf (unit) module of the open subscheme `V.toScheme` to the unit module of the
over-site `X.ringCatSheaf.over V`. Built by transport across the equivalence: apply the inverse
functor to `(overRestrictUnitIso V).symm`, then collapse the `functor ⋙ inverse` round trip via the
unit isomorphism of the equivalence. This avoids the `unitToPushforwardObjUnit`/`IsContinuous`
coercion friction of a direct construction. -/
private noncomputable def overRestrictUnitIsoInv (V : X.Opens) :
    (overRestrictFunctorInv V).obj (SheafOfModules.unit V.toScheme.ringCatSheaf) ≅
      SheafOfModules.unit (X.ringCatSheaf.over V) :=
  V.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf

/-- **Geometric presentation back-transported to a slice presentation.**
Dual to `overRestrictPresentation`: a presentation of the geometric pullback `(V.ι^*) M` yields a
presentation of the abstract Grothendieck slice `M.over V`. Transport the given presentation across
`(overRestrictPullbackIso V M).inv` (`Presentation.ofIsIso`), `Presentation.map` along the inverse
slice-equivalence functor (using `overRestrictUnitIsoInv V`), then collapse the round trip
across the
equivalence unit iso. -/
private noncomputable def overRestrictPresentationInv (V : X.Opens) (M : X.Modules)
    (P : ((Scheme.Modules.pullback V.ι).obj M).Presentation) : (M.over V).Presentation :=
  SheafOfModules.Presentation.ofIsIso.{u}
    ((overRestrictEquiv V).unitIso.symm.app (M.over V)).hom
    (SheafOfModules.Presentation.map.{u}
      (@SheafOfModules.Presentation.ofIsIso _ _ _ _ _ _ _ _
        (overRestrictPullbackIso V M).inv (overRestrictPullbackIso V M).isIso_inv P)
      (overRestrictFunctorInv V) (overRestrictUnitIsoInv V).symm)

/-- The opens functor of an open immersion is `Final`: it is a right adjoint, the underlying map
being open. -/
private instance final_opensMap_of_isOpenImmersion {A B : Scheme.{u}} (k : A ⟶ B)
    [IsOpenImmersion k] : (Opens.map k.base).Final :=
  haveI : (Opens.map k.base).IsRightAdjoint :=
    k.isOpenEmbedding.isOpenMap.adjunction.isRightAdjoint
  inferInstance

/-- The comparison out of the pullback of the unit module along an open immersion is an
isomorphism. Restated from `SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal` for the same
reason as `isIso_pullbackObjUnitToUnit_schemeIso`. -/
private instance isIso_pullbackObjUnitToUnit_openImmersion {A B : Scheme.{u}} (k : A ⟶ B)
    [IsOpenImmersion k] :
    IsIso (SheafOfModules.pullbackObjUnitToUnit (k.toRingCatSheafHom)) :=
  SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal _

-- Heartbeat headroom for the slice-site `of_coversTop` `bind` synthesis.
/-- **Quasi-coherence is preserved under pullback along `fromSpec`.**
For `M` quasi-coherent on `X` and an affine open `U`, the pullback of `M` along the affine
immersion `hU.fromSpec : Spec Γ(X, U) ⟶ X` is quasi-coherent. -/
private theorem isQuasicoherent_pullback_fromSpec (M : X.Modules) [M.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) :
    ((Scheme.Modules.pullback hU.fromSpec).obj M).IsQuasicoherent :=
    DCAG.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback_of_isOpenImmersion
      hU.fromSpec M

/-- **the open-immersion case keystone : basic-open section localization for
a quasi-coherent sheaf on an arbitrary scheme.** For `M` quasi-coherent on `X`, an affine open `U`,
and `f : Γ(X, U)`, the section restriction `Γ(M, U) → Γ(M, X.basicOpen f)` is
`IsLocalizedModule (powers f)` over `Γ(X, U)`. Assembles the QC-pullback → the affine case
(`isIso_fromTildeΓ_of_isQuasicoherent`) → the eqToHom
bridge. closes the open-immersion case. -/
@[ega "III 1.2.2" "special case"]
private theorem isLocalizedModule_basicOpen (M : X.Modules) [M.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) (f : Γ(X, U))
    [Module Γ(X, U) Γ(M, X.basicOpen f)]
    [IsScalarTower Γ(X, U) Γ(X, X.basicOpen f) Γ(M, X.basicOpen f)] :
    IsLocalizedModule (Submonoid.powers f) (restrictBasicOpenₗ M f) :=
  have := isQuasicoherent_pullback_fromSpec M hU
  isLocalizedModule_basicOpen_of_hP1 M hU
    (isIso_fromTildeΓ_of_isQuasicoherent ((Scheme.Modules.pullback hU.fromSpec).obj M)) f

end Scheme.Modules

end BasicOpenPresentationDescent

end AlgebraicGeometry
