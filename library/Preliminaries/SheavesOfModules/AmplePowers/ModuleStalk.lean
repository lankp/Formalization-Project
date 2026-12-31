/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmplePowers/ModuleStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Stalks of modules on a scheme

## Main definitions

* `DCAG.ModuleStalk.map`: the homomorphism of stalks of a morphism of modules.
* `DCAG.ModuleStalk.equivOfIso`: the isomorphism of stalks of an isomorphism of modules.
* `DCAG.ModuleStalk.maximalSmul`: the submodule `𝔪_x M_x` of the stalk.

## Main results

* `DCAG.ModuleStalk.smul_mem_maximalSmul_iff`: the product `r • m` is in `𝔪_x M_x` if and only if
  `r` is not a unit or `m` is in `𝔪_x M_x`.
* `DCAG.ModuleStalk.maximalSmul_map`: an isomorphism of modules sends `𝔪_x M_x` onto `𝔪_x N_x`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

universe u

namespace DCAG.ModuleStalk

variable {X : Scheme.{u}} {M N K : X.Modules}

/-- The `𝒪_{X,x}`-module structure on the stalk of an `𝒪_X`-module at `x`. This is Mathlib's
stalk-module instance for presheaves of modules over a sheaf of commutative rings, applied with
the base presheaf written as `X.presheaf`; see the implementation notes for why instance search
does not find it through the `Scheme.Modules` wrapper. -/
noncomputable scoped instance stalkModule (M : X.Modules) (x : X) :
    Module (X.presheaf.stalk x) (TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf x) :=
  PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (R := X.presheaf) M.val x

/-- The germ of a product `a • t` is the product of the germs. -/
theorem germ_smul (M : X.Modules) (x : X) (U : X.Opens) (hx : x ∈ U)
    (a : Γ(X, U)) (t : Γ(M, U)) :
    (M.presheaf.germ U x hx).hom (a • t) =
      (X.presheaf.germ U x hx).hom a • (M.presheaf.germ U x hx).hom t :=
  PresheafOfModules.germ_smul (R := X.presheaf) M.val x U hx a t

/-- The statement of `germ_smul` for global sections. -/
theorem Γgerm_smul (M : X.Modules) (x : X) (a : Γ(X, ⊤)) (t : Γ(M, ⊤)) :
    (M.presheaf.Γgerm x).hom (a • t) =
      (X.presheaf.Γgerm x).hom a • (M.presheaf.Γgerm x).hom t :=
  germ_smul M x ⊤ True.intro a t

/-- The map of stalks of a morphism of modules. -/
noncomputable def mapFun (φ : M ⟶ N) (x : X) :
    TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf x →
      TopCat.Presheaf.stalk (C := Ab.{u}) N.presheaf x :=
  fun m ↦ ((TopCat.Presheaf.stalkFunctor Ab.{u} x).map φ.mapPresheaf).hom m

/-- The map of stalks sends the germ of `t` to that of its image. -/
theorem mapFun_germ (φ : M ⟶ N) (x : X) (U : X.Opens) (hx : x ∈ U) (t : Γ(M, U)) :
    mapFun φ x ((M.presheaf.germ U x hx).hom t) =
      (N.presheaf.germ U x hx).hom (φ.app U t) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx φ.mapPresheaf t

/-- The statement of `mapFun_germ` for global sections. -/
theorem mapFun_Γgerm (φ : M ⟶ N) (x : X) (t : Γ(M, ⊤)) :
    mapFun φ x ((M.presheaf.Γgerm x).hom t) = (N.presheaf.Γgerm x).hom (φ.app ⊤ t) :=
  mapFun_germ φ x ⊤ True.intro t

/-- The map of stalks is additive. -/
theorem mapFun_add (φ : M ⟶ N) (x : X)
    (m m' : TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf x) :
    mapFun φ x (m + m') = mapFun φ x m + mapFun φ x m' :=
  map_add _ m m'

/-- The map of stalks is linear. -/
theorem mapFun_smul (φ : M ⟶ N) (x : X) (r : X.presheaf.stalk x)
    (m : TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf x) :
    mapFun φ x (r • m) = r • mapFun φ x m := by
  obtain ⟨V, hxV, t, ht⟩ := TopCat.Presheaf.exists_germ_eq M.presheaf m
  obtain ⟨W, hxW, a, ha⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf r
  have hxU : x ∈ V ⊓ W := ⟨hxV, hxW⟩
  rw [← ht, ← ha, ← TopCat.Presheaf.germ_res_apply M.presheaf
      (homOfLE (inf_le_left : V ⊓ W ≤ V)) x hxU,
    ← TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE (inf_le_right : V ⊓ W ≤ W)) x hxU,
    ← germ_smul, mapFun_germ, mapFun_germ, Scheme.Modules.Hom.app_smul, germ_smul]

/-- The map of stalks of a composition is the composition. -/
theorem mapFun_comp (φ : M ⟶ N) (ψ : N ⟶ K) (x : X)
    (m : TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf x) :
    mapFun (φ ≫ ψ) x m = mapFun ψ x (mapFun φ x m) := by
  obtain ⟨U, hx, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.presheaf m
  rw [mapFun_germ, mapFun_germ, mapFun_germ, Scheme.Modules.Hom.comp_app,
    CategoryTheory.comp_apply]

/-- The map of stalks of the identity is the identity. -/
theorem mapFun_id (M : X.Modules) (x : X)
    (m : TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf x) : mapFun (𝟙 M) x m = m := by
  obtain ⟨U, hx, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.presheaf m
  rw [mapFun_germ, Scheme.Modules.Hom.id_app, CategoryTheory.id_apply]

/-- The homomorphism of stalks of a morphism of modules. -/
noncomputable def map (φ : M ⟶ N) (x : X) :
    TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf x →ₗ[X.presheaf.stalk x]
      TopCat.Presheaf.stalk (C := Ab.{u}) N.presheaf x where
  toFun := mapFun φ x
  map_add' := mapFun_add φ x
  map_smul' := mapFun_smul φ x

/-- The homomorphism `map` is `mapFun`. -/
@[simp] theorem map_apply (φ : M ⟶ N) (x : X)
    (m : TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf x) : map φ x m = mapFun φ x m := rfl

/-- The isomorphism of stalks of an isomorphism of modules. -/
noncomputable def equivOfIso (e : M ≅ N) (x : X) :
    TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf x ≃ₗ[X.presheaf.stalk x]
      TopCat.Presheaf.stalk (C := Ab.{u}) N.presheaf x where
  toFun := mapFun e.hom x
  map_add' := mapFun_add e.hom x
  map_smul' := mapFun_smul e.hom x
  invFun := mapFun e.inv x
  left_inv m := by rw [← mapFun_comp, e.hom_inv_id, mapFun_id]
  right_inv m := by rw [← mapFun_comp, e.inv_hom_id, mapFun_id]

/-- The isomorphism `equivOfIso` is `mapFun`. -/
@[simp] theorem equivOfIso_apply (e : M ≅ N) (x : X)
    (m : TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf x) :
    equivOfIso e x m = mapFun e.hom x m := rfl

/-- The submodule `𝔪_x M_x` of the stalk. -/
noncomputable def maximalSmul (M : X.Modules) (x : X) :
    Submodule (X.presheaf.stalk x) (TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf x) :=
  IsLocalRing.maximalIdeal (X.presheaf.stalk x) • ⊤

/-- If `r` is in `𝔪_x`, then `r • m` is in `𝔪_x M_x`. -/
theorem smul_mem_maximalSmul_of_mem_maximalIdeal {x : X} {r : X.presheaf.stalk x}
    (hr : r ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x))
    (m : TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf x) : r • m ∈ maximalSmul M x :=
  Submodule.smul_mem_smul hr Submodule.mem_top

/-- The product `r • m` is in `𝔪_x M_x` if and only if `r` is not a unit or `m` is in `𝔪_x M_x`. -/
theorem smul_mem_maximalSmul_iff {x : X} (r : X.presheaf.stalk x)
    (m : TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf x) :
    r • m ∈ maximalSmul M x ↔ ¬ IsUnit r ∨ m ∈ maximalSmul M x := by
  refine ⟨fun h ↦ (em' (IsUnit r)).imp_right fun hr ↦ ?_, ?_⟩
  · obtain ⟨v, rfl⟩ := hr
    have : (↑v⁻¹ : X.presheaf.stalk x) • ((v : X.presheaf.stalk x) • m) ∈ maximalSmul M x :=
      Submodule.smul_mem _ _ h
    rwa [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at this
  · rintro (hr | hm)
    · exact smul_mem_maximalSmul_of_mem_maximalIdeal
        ((IsLocalRing.mem_maximalIdeal r).mpr hr) m
    · exact Submodule.smul_mem _ _ hm

/-- An isomorphism of modules sends `𝔪_x M_x` onto `𝔪_x N_x`. -/
theorem maximalSmul_map (e : M ≅ N) (x : X) :
    Submodule.map (equivOfIso e x : TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf x →ₗ[_] _)
      (maximalSmul M x) = maximalSmul N x := by
  rw [maximalSmul, maximalSmul, Submodule.map_smul'', Submodule.map_top,
    LinearMap.range_eq_top.mpr (equivOfIso e x).surjective]

/-- Under an isomorphism of modules, `m` is in `𝔪_x M_x` if and only if its image is in `𝔪_x N_x`.
-/
theorem mem_maximalSmul_mapFun_iff (e : M ≅ N) (x : X)
    (m : TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf x) :
    mapFun e.hom x m ∈ maximalSmul N x ↔ m ∈ maximalSmul M x := by
  rw [← maximalSmul_map e x, Submodule.mem_map_equiv]
  exact Iff.of_eq (congrArg (· ∈ maximalSmul M x) ((equivOfIso e x).symm_apply_apply m))

end DCAG.ModuleStalk

end
