/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Descent.FlatBaseChange
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.StalkMaps.Defs
public import SchemeTheory.Schemes.Modules.StalkSpecialization.Defs
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CohomologyPullback.Basic
import SchemeTheory.Schemes.Modules.StalkPullback.Basic
import SchemeTheory.Schemes.Modules.StalkSpecialization.Basic

/-!
# The stalks of a derived pullback

The map $M_{h(y)} \to (\mathbf{L}h^*M)_y$ on $H^m$ is natural in `M` and compatible with
specializations.  If the map of the local rings at `y` is flat, then it is injective and maps
generators to generators; if this map is an isomorphism, then so is the map of the stalks.

## Main results

* `AlgebraicGeometry.specializationMap_pullbackStalkMap`,
  `AlgebraicGeometry.pullbackStalkMap_naturality`.
* `AlgebraicGeometry.span_pullbackStalkMap_eq_top`, `AlgebraicGeometry.pullbackStalkMap_injective`,
  `AlgebraicGeometry.isIso_pullbackStalkMap`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.9 (1).
* [Stacks Project](https://stacks.math.columbia.edu), Tag 0098.
-/

public section

open CategoryTheory
open DCAG.Duality DCAG.ModuleSkyscraper AlgebraicGeometry.Scheme.Modules

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W Y : Scheme.{u}} (h : Y ⟶ W)

/-- The value of `pullbackStalkMap` at $a$: the image of $1 \otimes a$ under the stalk at $y$ of
$h^*H^m(M) \to H^m(\mathbf{L}h^*M)$. -/
theorem pullbackStalkMap_apply (M : quasiCoherentDerivedCategory W) (y : Y) (m : ℤ)
    (a : (modulesStalkFunctor W (h y)).obj (cohomologySheaf M.obj m)) :
    pullbackStalkMap h M y m a =
      (modulesStalkFunctor Y y).map ((cohomologyPullbackMap h m).app M.obj)
      (show (modulesStalkFunctor Y y).obj ((Scheme.Modules.pullback h).obj
        (cohomologySheaf M.obj m)) from stalkPullbackMap h (cohomologySheaf M.obj m) y a) :=
  rfl

variable {M : quasiCoherentDerivedCategory W} {y : Y} {m : ℤ}

/-- The map of stalks is semilinear. -/
theorem pullbackStalkMap_smul (r : W.presheaf.stalk (h y))
    (a : (modulesStalkFunctor W (h y)).obj (cohomologySheaf M.obj m)) :
    pullbackStalkMap h M y m (r • a) = h.stalkMap y r •
      (show (modulesStalkFunctor Y y).obj (cohomologySheaf ((pullbackQCoh h).obj M).obj m) from
        pullbackStalkMap h M y m a) :=
  (pullbackStalkMap h M y m).hom.map_smul r a

/-- The maps of stalks are compatible with the specialization maps. -/
theorem specializationMap_pullbackStalkMap {z : Y} (hzy : z ⤳ y)
    (a : (modulesStalkFunctor W (h y)).obj (cohomologySheaf M.obj m)) :
    specializationMap (cohomologySheaf ((pullbackQCoh h).obj M).obj m) hzy
        (pullbackStalkMap h M y m a) =
      pullbackStalkMap h M z m (specializationMap _ (hzy.map h.continuous) a) := by
  rw [pullbackStalkMap_apply, pullbackStalkMap_apply]
  exact (specializationMap_map hzy ((cohomologyPullbackMap h m).app M.obj) _).trans
    (congrArg _ (specializationMap_stalkPullbackMap h (cohomologySheaf M.obj m) hzy a))

/-- The maps of stalks are natural in the complex. -/
theorem pullbackStalkMap_naturality {N : quasiCoherentDerivedCategory W} (φ : M ⟶ N) :
    (modulesStalkFunctor W (h y)).map ((DerivedCategory.homologyFunctor W.Modules m).map φ.hom) ≫
        pullbackStalkMap h N y m =
      pullbackStalkMap h M y m ≫ (ModuleCat.restrictScalars (h.stalkMap y).hom).map
        ((modulesStalkFunctor Y y).map ((DerivedCategory.homologyFunctor Y.Modules m).map
          ((pullbackQCoh h).map φ).hom)) := by
  have h1 := (cohomologyPullbackMap h m).naturality φ.hom
  rw [pullbackStalkMap, ← Category.assoc, stalkPullbackMap_naturality, Category.assoc,
    pullbackStalkMap, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
    ← Functor.map_comp]
  exact congrArg (fun k ↦ stalkPullbackMap h (cohomologySheaf M.obj m) y ≫
    (ModuleCat.restrictScalars (h.stalkMap y).hom).map ((modulesStalkFunctor Y y).map k)) h1

/-- If the map of the local rings is flat, then a generator of the stalk is mapped to a
generator. -/
theorem span_pullbackStalkMap_eq_top (hy : (h.stalkMap y).hom.Flat)
    {a : (modulesStalkFunctor W (h y)).obj (cohomologySheaf M.obj m)}
    (ha : Submodule.span (W.presheaf.stalk (h y)) {a} = ⊤) :
    Submodule.span (Y.presheaf.stalk y) {(show (modulesStalkFunctor Y y).obj
      (cohomologySheaf ((pullbackQCoh h).obj M).obj m) from pullbackStalkMap h M y m a)} = ⊤ := by
  have := isIso_stalk_cohomologyPullbackMap h m y hy M.obj
  let e := (asIso ((modulesStalkFunctor Y y).map
    ((cohomologyPullbackMap h m).app M.obj))).toLinearEquiv
  have := congrArg (Submodule.map e.toLinearMap) (span_stalkPullbackMap_eq_top h ha)
  rw [Submodule.map_span, Set.image_singleton, Submodule.map_top, LinearEquiv.range] at this
  exact this

variable (M m) in
/-- The map of stalks is injective if the map of the local rings is flat. -/
theorem pullbackStalkMap_injective (hy : (h.stalkMap y).hom.Flat) :
    Function.Injective (pullbackStalkMap h M y m) := by
  have := isIso_stalk_cohomologyPullbackMap h m y hy M.obj
  exact (asIso ((modulesStalkFunctor Y y).map
    ((cohomologyPullbackMap h m).app M.obj))).toLinearEquiv.injective.comp
      (stalkPullbackMap_injective h _ hy)

variable (M y m) in
/-- The map of stalks is an isomorphism if the map of the local rings is one. -/
theorem isIso_pullbackStalkMap [IsIso (h.stalkMap y)] : IsIso (pullbackStalkMap h M y m) := by
  have := isIso_stalk_cohomologyPullbackMap h m y
    (.of_bijective (ConcreteCategory.bijective_of_isIso (h.stalkMap y))) M.obj
  have h1 : IsIso (stalkPullbackMap h (cohomologySheaf M.obj m) y) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (stalkPullbackMap_bijective h _ y)
  exact IsIso.comp_isIso' h1 inferInstance

/-- A morphism of complexes whose pullback along `h` is an isomorphism is an isomorphism on the
stalks at `h y`, if `h` induces an isomorphism of the local rings at `y`. -/
theorem isIso_modulesStalkFunctor_map_of_isIso_pullbackQCoh_map
    {M N : quasiCoherentDerivedCategory W} (φ : M ⟶ N) (y : Y) [IsIso (h.stalkMap y)]
    [IsIso ((pullbackQCoh h).map φ)] (m : ℤ) :
    IsIso ((modulesStalkFunctor W (h y)).map
      ((DerivedCategory.homologyFunctor W.Modules m).map φ.hom)) := by
  have h1 := pullbackStalkMap_naturality h (y := y) (m := m) φ
  have := isIso_pullbackStalkMap h M y m
  have := isIso_pullbackStalkMap h N y m
  have h2 : IsIso (((pullbackQCoh h).map φ).hom) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _).map ((pullbackQCoh h).map φ)))
  have h3 : IsIso (((modulesStalkFunctor W (h y)).map
    ((DerivedCategory.homologyFunctor W.Modules m).map φ.hom)) ≫ pullbackStalkMap h N y m) := by
    rw [h1]; infer_instance
  exact IsIso.of_isIso_comp_right _ (pullbackStalkMap h N y m)

end AlgebraicGeometry
