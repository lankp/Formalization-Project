/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.StalkProduct.Defs
public import Mathlib.RingTheory.RingHom.Flat
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.ExtendClassComp
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.ExtensionLocalization
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.ProductBaseChange
import Preliminaries.DerivedCategories.DerivedCategory.Ext.BoundedBelowSplitting

/-!
# Derived base change of the stalks of a derived pullback

Let `p : W → Y` be a morphism of schemes, `M` a module on `Y`, `v` a point of `W` and
`σ : 𝒪_{W,v} → R` a homomorphism.  The derived tensor product `(Lp^*M)_v ⊗ᴸ R` is the derived tensor
product of the module `M_{p(v)}` with `R` over `𝒪_{Y,p(v)}`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isLE_derivedStalk_pullback`: `(Lp^*M)_v` has no cohomology in
  positive degrees.
* `AlgebraicGeometry.Scheme.Hom.span_range_extendClass_pullbackStalkClass`: `M_{p(v)}` generates
  `H⁰((Lp^*M)_v ⊗ᴸ R)`.
* `AlgebraicGeometry.Scheme.Hom.exists_linearMap_extendClass_pullbackStalkClass`: semilinear maps
  from `M_{p(v)}` extend to `H⁰((Lp^*M)_v ⊗ᴸ R)`.
* `AlgebraicGeometry.Scheme.Hom.isZero_homology_extendScalars_pullback`: if `R` is flat over
  `𝒪_{Y,p(v)}`, then `(Lp^*M)_v ⊗ᴸ R` is concentrated in degree zero.

## Tags

derived pullback, stalk, base change
-/

public section

open AlgebraicGeometry.Scheme.Modules (derivedPullback)
open CategoryTheory CategoryTheory.Limits DerivedCategory RingTheory.TorProducts
  CochainComplex.DerivedExtensionScalars
open DCAG.ModuleSkyscraper (modulesStalkFunctor)
open DCAG.Duality hiding derivedPullback

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry.Scheme.Hom

variable {W Y : Scheme.{u}} (p : W ⟶ Y) (v : W) (M : Y.Modules)

/-- The stalks of the derived pullback of a module have no cohomology in positive degrees. -/
theorem isLE_derivedStalk_pullback :
    ((derivedStalkFunctor v).obj ((derivedPullback p).obj ((singleFunctor Y.Modules 0).obj M))).IsLE
      0 :=
  have := (totalDerivedExtensionScalars.{u, u, u} (p.stalkMap v).hom).maps_t_le
    ((singleFunctor (ModuleCat.{u} (Y.presheaf.stalk (p v))) 0).obj
      ((modulesStalkFunctor Y (p v)).obj M)) 0
  TStructure.t.isLE_of_iso (p.derivedPullbackSingleStalkIso v M).symm 0

/-- The classes `m ⊗ 1` for `m` in `M_{p(v)}` generate `H⁰((Lp^*M)_v)`. -/
private theorem span_range_pullbackStalkClass :
    Submodule.span (W.presheaf.stalk v) (Set.range (p.pullbackStalkClass v M)) = ⊤ := by
  let O := W.presheaf.stalk v
  let N := (modulesStalkFunctor Y (p v)).obj M
  let e := ((homologyFunctor (ModuleCat.{u} O) 0).mapIso
    (p.derivedPullbackSingleStalkIso v M).symm).toLinearEquiv
  let σ := ((singleFunctorCompHomologyFunctorIso
    (ModuleCat.{u} (Y.presheaf.stalk (p v))) 0).symm.app N).toLinearEquiv
  have h : Set.range (p.pullbackStalkClass v M) =
      e '' Set.range (extendClass (p.stalkMap v).hom ((singleFunctor _ 0).obj N) 0) := by
    rw [← Set.range_comp]
    exact σ.surjective.range_comp (e ∘ extendClass (p.stalkMap v).hom _ 0)
  rw [h, ← LinearEquiv.coe_coe, ← Submodule.map_span, span_range_extendClass_eq_top,
    Submodule.map_top, LinearEquiv.range]

variable {R : Type u} [CommRing R] (σ : W.presheaf.stalk v →+* R)

/-- The images of the elements of `M_{p(v)}` generate `H⁰((Lp^*M)_v ⊗ᴸ R)`. -/
theorem span_range_extendClass_pullbackStalkClass :
    Submodule.span R (Set.range fun m ↦ extendClass σ _ 0 (p.pullbackStalkClass v M m)) = ⊤ := by
  have := p.isLE_derivedStalk_pullback v M
  rw [eq_top_iff, ← span_range_extendClass_eq_top σ _ 0, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  have hx := (p.span_range_pullbackStalkClass v M).ge (Submodule.mem_top (x := x))
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    exact Submodule.subset_span ⟨m, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul t x _ hx => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ hx

/-- A semilinear map from `M_{p(v)}` to an `R`-module extends to `H⁰((Lp^*M)_v ⊗ᴸ R)`. -/
theorem exists_linearMap_extendClass_pullbackStalkClass {V : Type u} [AddCommGroup V] [Module R V]
    (j : (modulesStalkFunctor Y (p v)).obj M →ₛₗ[σ.comp (p.stalkMap v).hom] V) :
    ∃ b : (homologyFunctor (ModuleCat.{u} R) 0).obj
        ((totalDerivedExtensionScalars.{u, u, u} σ).functor.obj ((derivedStalkFunctor v).obj
          ((derivedPullback p).obj ((singleFunctor Y.Modules 0).obj M)))) →ₗ[R] V,
      ∀ m, b (extendClass σ _ 0 (p.pullbackStalkClass v M m)) = j m := by
  have := p.isLE_derivedStalk_pullback v M
  let O := W.presheaf.stalk v
  let V' := (ModuleCat.restrictScalars.{u, u, u} σ).obj (ModuleCat.of R V)
  let s := ((singleFunctorCompHomologyFunctorIso (ModuleCat.{u} (Y.presheaf.stalk (p v))) 0).app
    ((modulesStalkFunctor Y (p v)).obj M)).toLinearEquiv
  let ν := p.derivedPullbackSingleStalkIso v M
  let j' : (homologyFunctor (ModuleCat.{u} (Y.presheaf.stalk (p v))) 0).obj
      ((singleFunctor _ 0).obj ((modulesStalkFunctor Y (p v)).obj M)) →ₛₗ[(p.stalkMap v).hom] V' :=
    { toFun := fun x ↦ j (s x)
      map_add' := fun x y ↦ (congrArg j (map_add s x y)).trans (map_add j _ _)
      map_smul' := fun c x ↦ (congrArg j (s.map_smul c x)).trans (map_smulₛₗ j c _) }
  obtain ⟨b₀, hb₀⟩ := exists_linearMap_extendClass_eq (p.stalkMap v).hom _ 0 j'
  let b₁ : (homologyFunctor (ModuleCat.{u} O) 0).obj _ →ₛₗ[σ] V :=
    { toFun := fun x ↦ b₀ ((homologyFunctor (ModuleCat.{u} O) 0).map ν.hom x)
      map_add' := fun x y ↦ by rw [map_add, map_add]; rfl
      map_smul' := fun t x ↦ by rw [map_smul, map_smul]; rfl }
  obtain ⟨b, hb⟩ := exists_linearMap_extendClass_eq σ _ 0 b₁
  refine ⟨b, fun m ↦ (hb _).trans ?_⟩
  have h : (homologyFunctor (ModuleCat.{u} O) 0).map ν.hom (p.pullbackStalkClass v M m) =
      extendClass _ _ 0 (s.symm m) :=
    congr($(((homologyFunctor (ModuleCat.{u} O) 0).mapIso ν).inv_hom_id) _)
  exact (congrArg b₀ h).trans ((hb₀ _).trans (congrArg j (s.apply_symm_apply m)))

/-- If `R` is flat over `𝒪_{Y,p(v)}`, then `(Lp^*M)_v ⊗ᴸ R` is concentrated in degree zero. -/
theorem isZero_homology_extendScalars_pullback (hσ : (σ.comp (p.stalkMap v).hom).Flat) {i : ℤ}
    (hi : i ≠ 0) : IsZero ((homologyFunctor (ModuleCat.{u} R) i).obj
      ((totalDerivedExtensionScalars.{u, u, u} σ).functor.obj ((derivedStalkFunctor v).obj
        ((derivedPullback p).obj ((singleFunctor Y.Modules 0).obj M))))) :=
  (isZero_homology_derivedExtensionScalars_of_flat hσ
    (isZero_homologyFunctor_obj_singleFunctor_obj _ hi.symm)).of_iso
      ((homologyFunctor (ModuleCat.{u} R) i).mapIso
        ((totalDerivedExtensionScalars.{u, u, u} σ).functor.mapIso
          (p.derivedPullbackSingleStalkIso v M) ≪≫
            ((derivedExtensionScalarsCompIso rfl).app _).symm))

end AlgebraicGeometry.Scheme.Hom
