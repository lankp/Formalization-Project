/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Modules.StalkPullback.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Modules.StalkSpecialization.Defs
public import Mathlib.RingTheory.RingHom.Flat
import FourierMukai.ForStacks.AlgebraicGeometry.Modules.StalkSpecialization.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackStalkGerm
import StacksFrontier.AlgebraicGeometry.Scheme.Points.ModuleStalkSpecialization

/-!
# The map from the stalk of a module to the stalk of its pullback

The map $F_{h(y)} \to (h^*F)_y$ is natural in the module, compatible with specializations, and maps
generators to generators.  It is injective if the map of the local rings is flat, and bijective if
this map is an isomorphism.

## Main results

* `AlgebraicGeometry.Scheme.Modules.specializationMap_stalkPullbackMap`: specializations.
* `AlgebraicGeometry.Scheme.Modules.span_stalkPullbackMap_eq_top`: generators.
* `AlgebraicGeometry.Scheme.Modules.stalkPullbackMap_injective`,
  `AlgebraicGeometry.Scheme.Modules.stalkPullbackMap_bijective`: the flat case.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0098.
-/

public section

open CategoryTheory Opposite TopologicalSpace
open scoped ChangeOfRings TensorProduct
open Stacks.ModuleSkyscraper

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {W Y : Scheme.{u}} (h : Y ⟶ W)

/-- The maps of stalks are natural in the module. -/
theorem stalkPullbackMap_naturality {F G : W.Modules} (φ : F ⟶ G) (y : Y) :
    (modulesStalkFunctor W (h y)).map φ ≫ stalkPullbackMap h G y =
      stalkPullbackMap h F y ≫ (ModuleCat.restrictScalars (h.stalkMap y).hom).map
        ((modulesStalkFunctor Y y).map ((Scheme.Modules.pullback h).map φ)) := by
  simp only [stalkPullbackMap]
  rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_right]
  exact congrArg _ ((pullbackStalkIso h y).hom.naturality φ)

/-- The germ of a section `t` is mapped to the germ of its pullback. -/
theorem stalkPullbackMap_germ (F : W.Modules) (y : Y) {V : W.Opens} (hV : h y ∈ V) (t : Γ(F, V)) :
    (stalkPullbackMap h F y) (F.presheaf.germ V (h y) hV t) =
      (((Scheme.Modules.pullback h).obj F).presheaf.germ (h ⁻¹ᵁ V) y hV).hom
        ((((Scheme.Modules.pullbackPushforwardAdjunction h).unit.app F).val.app (op V)).hom t) :=
  pullbackStalkIso_hom_app_one_tmul_germ h y F V hV t

/-- The maps of stalks are compatible with the specialization maps. -/
theorem specializationMap_stalkPullbackMap (F : W.Modules) {z y : Y} (hzy : z ⤳ y)
    (a : (modulesStalkFunctor W (h y)).obj F) :
    specializationMap ((Scheme.Modules.pullback h).obj F) hzy (stalkPullbackMap h F y a) =
      stalkPullbackMap h F z (specializationMap F (hzy.map h.continuous) a) := by
  obtain ⟨V, hV, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.presheaf a
  have hz : h z ∈ V := (hzy.map h.continuous).mem_open V.isOpen hV
  have h1 := Stacks.ModuleStalkSpecialization.germ_stalkSpecializes_apply F hV
    (hzy.map h.continuous) t
  have h2 := Stacks.ModuleStalkSpecialization.germ_stalkSpecializes_apply
    ((Scheme.Modules.pullback h).obj F) (U := h ⁻¹ᵁ V) hV hzy
    ((((Scheme.Modules.pullbackPushforwardAdjunction h).unit.app F).val.app (op V)).hom t)
  exact (congrArg _ (stalkPullbackMap_germ h F y hV t)).trans (h2.trans
    ((stalkPullbackMap_germ h F z hz t).symm.trans (congrArg (stalkPullbackMap h F z) h1.symm)))

/-- A generator of the stalk is mapped to a generator of the stalk of the pullback. -/
theorem span_stalkPullbackMap_eq_top {F : W.Modules} {y : Y}
    {a : (modulesStalkFunctor W (h y)).obj F}
    (ha : Submodule.span (W.presheaf.stalk (h y)) {a} = ⊤) :
    Submodule.span (Y.presheaf.stalk y) {(show (modulesStalkFunctor Y y).obj
      ((Scheme.Modules.pullback h).obj F) from stalkPullbackMap h F y a)} = ⊤ := by
  let e := ((pullbackStalkIso h y).app F).toLinearEquiv
  let b : (ModuleCat.extendScalars (h.stalkMap y).hom).obj ((modulesStalkFunctor W (h y)).obj F) :=
    (1 : Y.presheaf.stalk y) ⊗ₜ[W.presheaf.stalk (h y), (h.stalkMap y).hom] a
  have hb : Submodule.span (Y.presheaf.stalk y) {b} = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun m ↦ ?_
    induction m using TensorProduct.inductionOn with
    | add m n hm hn => exact Submodule.add_mem _ hm hn
    | tmul s m =>
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (ha ▸ Submodule.mem_top : m ∈ _)
      let s' : Y.presheaf.stalk y := s
      refine Submodule.mem_span_singleton.2 ⟨h.stalkMap y r * s', ?_⟩
      refine (ModuleCat.ExtendScalars.smul_tmul (h.stalkMap y).hom (h.stalkMap y r * s')
        (1 : Y.presheaf.stalk y) a).trans ?_
      rw [mul_one]
      exact TensorProduct.smul_tmul (R := W.presheaf.stalk (h y)) r s a
  have := congrArg (Submodule.map e.toLinearMap) hb
  rw [Submodule.map_span, Set.image_singleton, Submodule.map_top, LinearEquiv.range] at this
  exact this

/-- The map of stalks is injective if the map of the local rings is flat. -/
theorem stalkPullbackMap_injective (F : W.Modules) {y : Y} (hy : (h.stalkMap y).hom.Flat) :
    Function.Injective (stalkPullbackMap h F y) := by
  algebraize [(h.stalkMap y).hom]
  have : IsLocalHom (algebraMap (W.presheaf.stalk (h y)) (Y.presheaf.stalk y)) :=
    inferInstanceAs (IsLocalHom (h.stalkMap y).hom)
  have : Module.FaithfullyFlat (W.presheaf.stalk (h y)) (Y.presheaf.stalk y) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact ((pullbackStalkIso h y).app F).toLinearEquiv.injective.comp
    (Module.FaithfullyFlat.tensorProduct_mk_injective (A := W.presheaf.stalk (h y))
      (B := Y.presheaf.stalk y) ((modulesStalkFunctor W (h y)).obj F))

/-- The map of stalks is bijective if the map of the local rings is an isomorphism. -/
theorem stalkPullbackMap_bijective (F : W.Modules) (y : Y) [IsIso (h.stalkMap y)] :
    Function.Bijective (stalkPullbackMap h F y) := by
  have hb : Function.Bijective (h.stalkMap y).hom :=
    ConcreteCategory.bijective_of_isIso (h.stalkMap y)
  refine ⟨stalkPullbackMap_injective h F (.of_bijective hb), fun b ↦ ?_⟩
  let e := ((pullbackStalkIso h y).app F).toLinearEquiv
  obtain ⟨m, rfl⟩ := e.surjective b
  induction m using TensorProduct.inductionOn with
  | add m n hm hn =>
    obtain ⟨a, ha⟩ := hm
    obtain ⟨b, hb⟩ := hn
    exact ⟨a + b, (map_add _ a b).trans ((congrArg₂ _ ha hb).trans (map_add e m n).symm)⟩
  | tmul s m =>
    obtain ⟨r, hr⟩ := hb.surjective s
    let o : (ModuleCat.restrictScalars (h.stalkMap y).hom).obj
      (ModuleCat.of (Y.presheaf.stalk y) (Y.presheaf.stalk y)) := (1 : Y.presheaf.stalk y)
    refine ⟨r • m, congrArg e ?_⟩
    refine (TensorProduct.smul_tmul (R := W.presheaf.stalk (h y)) r o m).symm.trans ?_
    exact congrArg (· ⊗ₜ m) ((mul_one (h.stalkMap y r)).trans hr)

end AlgebraicGeometry.Scheme.Modules
