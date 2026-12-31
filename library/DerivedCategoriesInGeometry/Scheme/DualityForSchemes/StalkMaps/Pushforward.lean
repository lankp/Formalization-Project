/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

import SchemeTheory.Divisors.ReflexiveStalk.Basic
import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Descent.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperTrace.Defs
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.StalkMaps.Defs
public import SchemeTheory.MorphismsOfSchemes.Birational.Defs
public import SchemeTheory.Schemes.Modules.StalkSpecialization.Defs
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperTrace.Basic
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperTrace.Counit
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.StalkMaps.Basic
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.ProperRestriction
import SchemeTheory.MorphismsOfSchemes.Birational.Basic
import SchemeTheory.Schemes.Modules.StalkSpecialization.Basic
import SchemeTheory.Varieties.BirationalCodimensionOne

/-!
# The stalks of a derived direct image

Let $h \colon Y \to W$ be a morphism of Noetherian schemes and $U_h$ the largest open subset of `W`
over which `h` is an isomorphism.  The map $(\mathbf{R}h_*L)_{h(y)} \to L_y$ on $H^m$ is natural in
`L` and compatible with specializations, and an isomorphism if $h(y) \in U_h$.  For `h` proper the
trace is an isomorphism on the stalks at the points of $U_h$.

## Main results

* `AlgebraicGeometry.isIso_pushforwardStalkMap`, `AlgebraicGeometry.isIso_stalk_qcqsTrace`.
* `AlgebraicGeometry.exists_isTraceLift_iff`: the relation `AlgebraicGeometry.IsTraceLift` is the
  graph of an isomorphism over $U_h$.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.9 (1).
-/

public section

open CategoryTheory
open DCAG.Duality DCAG.ModuleSkyscraper AlgebraicGeometry.Scheme.Modules

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W Y : Scheme.{u}} [IsNoetherian W] [IsNoetherian Y] (h : Y ⟶ W)
  {G : quasiCoherentDerivedCategory Y} {ω : quasiCoherentDerivedCategory W}

/-- The map of stalks is an isomorphism at the points above $U_h$. -/
theorem isIso_pushforwardStalkMap (L : quasiCoherentDerivedCategory Y) {y : Y}
    (hy : h y ∈ h.isoOpen) (m : ℤ) : IsIso (pushforwardStalkMap h L y m) := by
  have : IsNoetherian h.isoOpen.toScheme :=
    DCAG.Duality.isNoetherian_of_isOpenImmersion h.isoOpen.ι
  have : IsNoetherian (h ⁻¹ᵁ h.isoOpen).toScheme :=
    DCAG.Duality.isNoetherian_of_isOpenImmersion (h ⁻¹ᵁ h.isoOpen).ι
  have := isIso_stalkMap_of_isIso_restrict h h.isoOpen hy
  have := isIso_pullbackStalkMap h ((pushforwardQCoh h).obj L) y m
  have := isIso_pullbackQCoh_map_counit h h.isoOpen L
  let y' : (h ⁻¹ᵁ h.isoOpen).toScheme := ⟨y, hy⟩
  have := isIso_modulesStalkFunctor_map_of_isIso_pullbackQCoh_map (h ⁻¹ᵁ h.isoOpen).ι
    ((adjunctionQCoh h).counit.app L) y' m
  have : IsIso ((modulesStalkFunctor Y y).map ((DerivedCategory.homologyFunctor Y.Modules m).map
    ((adjunctionQCoh h).counit.app L).hom)) := this
  exact IsIso.comp_isIso' (isIso_pullbackStalkMap h ((pushforwardQCoh h).obj L) y m) inferInstance

/-- The maps of stalks are natural in the complex. -/
theorem pushforwardStalkMap_naturality {G' : quasiCoherentDerivedCategory Y}
    (φ : G ⟶ G') (y : Y) (m : ℤ) :
    (modulesStalkFunctor W (h y)).map ((DerivedCategory.homologyFunctor W.Modules m).map
        ((pushforwardQCoh h).map φ).hom) ≫ pushforwardStalkMap h G' y m =
      pushforwardStalkMap h G y m ≫ (ModuleCat.restrictScalars (h.stalkMap y).hom).map
        ((modulesStalkFunctor Y y).map ((DerivedCategory.homologyFunctor Y.Modules m).map
          φ.hom)) := by
  rw [pushforwardStalkMap, ← Category.assoc, pullbackStalkMap_naturality, Category.assoc,
    pushforwardStalkMap, Category.assoc]
  simp only [← Functor.map_comp, ← ObjectProperty.FullSubcategory.comp_hom]
  exact congrArg (fun k ↦ pullbackStalkMap h ((pushforwardQCoh h).obj G) y m ≫
    (ModuleCat.restrictScalars (h.stalkMap y).hom).map ((modulesStalkFunctor Y y).map
      ((DerivedCategory.homologyFunctor Y.Modules m).map (InducedCategory.Hom.hom k))))
    ((adjunctionQCoh h).counit.naturality φ)

/-- The maps of stalks are compatible with the specialization maps. -/
theorem specializationMap_pushforwardStalkMap {z y : Y} (hzy : z ⤳ y) (m : ℤ)
    (a : (modulesStalkFunctor W (h y)).obj (cohomologySheaf ((pushforwardQCoh h).obj G).obj m)) :
    specializationMap (cohomologySheaf G.obj m) hzy (pushforwardStalkMap h G y m a) =
      pushforwardStalkMap h G z m (specializationMap _ (hzy.map h.continuous) a) :=
  (specializationMap_map hzy ((DerivedCategory.homologyFunctor Y.Modules m).map
    ((adjunctionQCoh h).counit.app G).hom) _).trans
      (congrArg _ (specializationMap_pullbackStalkMap h hzy a))

/-- The trace of a proper morphism is an isomorphism on the stalks at the points of $U_h$, by
[Lan26m, Lemma 9.8 (3)] (`DCAG.Duality.isIso_pullbackQCoh_map_qcqsTrace`). -/
theorem isIso_stalk_qcqsTrace [IsProper h] (M : quasiCoherentDerivedCategory W)
    (hM : DerivedCategoryB.IsBoundedBelow M.obj) {w : W} (hw : w ∈ h.isoOpen) (m : ℤ) :
    IsIso ((modulesStalkFunctor W w).map
      ((DerivedCategory.homologyFunctor W.Modules m).map ((qcqsTrace h).app M).hom)) := by
  let w' : h.isoOpen.toScheme := ⟨w, hw⟩
  have := isIso_pullbackQCoh_map_qcqsTrace h h.isoOpen M hM
  exact isIso_modulesStalkFunctor_map_of_isIso_pullbackQCoh_map h.isoOpen.ι
    ((qcqsTrace h).app M) w' m

/-- Over $U_h$ the relation `AlgebraicGeometry.IsTraceLift` is the graph of an isomorphism, the
inverse of the isomorphism $\tau$ of [Lan26m, Definition 9.9 (1)], if the morphism `t` is an
isomorphism on the stalks at `h y`. -/
theorem exists_isTraceLift_iff (t : (pushforwardQCoh h).obj G ⟶ ω)
    {y : Y} (hy : h y ∈ h.isoOpen) (m : ℤ)
    (ht : IsIso ((modulesStalkFunctor W (h y)).map
      ((DerivedCategory.homologyFunctor W.Modules m).map t.hom))) :
    ∃ a : (modulesStalkFunctor W (h y)).obj (cohomologySheaf ω.obj m) ≅
      (ModuleCat.restrictScalars (h.stalkMap y).hom).obj
        ((modulesStalkFunctor Y y).obj (cohomologySheaf G.obj m)),
      ∀ s' s, IsTraceLift h t y m s' s ↔ a.hom s = s' := by
  have := isIso_pushforwardStalkMap h G hy m
  refine ⟨asIso (inv ((modulesStalkFunctor W (h y)).map
    ((DerivedCategory.homologyFunctor W.Modules m).map t.hom)) ≫ pushforwardStalkMap h G y m),
    fun s' s ↦ ⟨?_, fun hs ↦ ?_⟩⟩
  · rintro ⟨u, rfl, rfl⟩
    exact congrArg (pushforwardStalkMap h G y m)
      (ConcreteCategory.congr_hom (IsIso.hom_inv_id ((modulesStalkFunctor W (h y)).map
        ((DerivedCategory.homologyFunctor W.Modules m).map t.hom))) u)
  · exact ⟨_, hs, ConcreteCategory.congr_hom (IsIso.inv_hom_id ((modulesStalkFunctor W (h y)).map
        ((DerivedCategory.homologyFunctor W.Modules m).map t.hom))) s⟩

end AlgebraicGeometry
