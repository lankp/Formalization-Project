/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CohomologyPullback.ShiftQCoh
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.StalkMaps.Defs
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.StalkMaps.Basic
import SchemeTheory.Schemes.Modules.StalkPullback.Basic

/-!
# The maps of stalks for derived pullback and direct image and shifts

## Main results

* `AlgebraicGeometry.pullbackStalkMap_shift`, `AlgebraicGeometry.pushforwardStalkMap_shift`: the
  maps $M_{h(y)} \to (\mathbf{L}h^*M)_y$ and $(\mathbf{R}h_*L)_{h(y)} \to L_y$ are compatible with
  the isomorphisms $H^a(M[n]) \cong H^{n + a}(M)$.
* `AlgebraicGeometry.IsTraceLift.shift`: the relation $\tau(s') = s$ for a morphism $t \colon
  \mathbf{R}h_*G \to \omega$ gives the one for `t[n]`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.10 (3).
-/

public section

open CategoryTheory
open DCAG.Duality DCAG.ModuleSkyscraper AlgebraicGeometry.Scheme.Modules

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

/-- The diagram of `AlgebraicGeometry.pushforwardStalkMap_shift`. -/
private theorem comp_eq_of_shift {C : Type*} [Category C] {A B D E F G H I : C} {x : A ⟶ B}
    {y : B ⟶ D} {p : D ⟶ E} {ε : E ⟶ F} {p₁ : B ⟶ G} {c : G ⟶ E} {p₂ : A ⟶ H} {c' : H ⟶ G}
    {ε' : H ⟶ I} {z : I ⟶ F} (h₁ : y ≫ p = p₁ ≫ c) (h₂ : x ≫ p₁ = p₂ ≫ c')
    (h₃ : c' ≫ c ≫ ε = ε' ≫ z) :
    (x ≫ y) ≫ p ≫ ε = (p₂ ≫ ε') ≫ z := by
  rw [Category.assoc, reassoc_of% h₁, reassoc_of% h₂, h₃, Category.assoc]

/-- The maps of stalks of an isomorphism of sheaves and of its inverse are inverse. -/
private theorem modulesStalkFunctor_map_inv_hom_apply {X : Scheme.{u}} {F G : X.Modules} (i : F ≅ G)
    (x : X) (v : (modulesStalkFunctor X x).obj F) :
    (modulesStalkFunctor X x).map i.inv ((modulesStalkFunctor X x).map i.hom v) = v :=
  ConcreteCategory.congr_hom ((modulesStalkFunctor X x).mapIso i).hom_inv_id v

attribute [local instance] commShiftPullbackQCoh

variable {W Y : Scheme.{u}} [CompactSpace W] [QuasiSeparatedSpace W] [CompactSpace Y]
  [QuasiSeparatedSpace Y] (h : Y ⟶ W)

/-- The map $M_{h(y)} \to (\mathbf{L}h^*M)_y$ is compatible with shifts of `M`. -/
theorem pullbackStalkMap_shift (M : quasiCoherentDerivedCategory W) (y : Y) {n a a' : ℤ}
    (e : n + a = a') :
    (modulesStalkFunctor W (h y)).map (cohomologyShiftIso M e).hom ≫ pullbackStalkMap h M y a' =
      pullbackStalkMap h (M⟦n⟧) y a ≫ (ModuleCat.restrictScalars (h.stalkMap y).hom).map
        ((modulesStalkFunctor Y y).map ((DerivedCategory.homologyFunctor Y.Modules a).map
          (((pullbackQCoh h).commShiftIso n).hom.app M).hom ≫
            (cohomologyShiftIso ((pullbackQCoh h).obj M) e).hom)) := by
  rw [pullbackStalkMap, ← Category.assoc, stalkPullbackMap_naturality, Category.assoc,
    pullbackStalkMap, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
    ← Functor.map_comp]
  exact congrArg (fun k ↦ stalkPullbackMap h (cohomologySheaf (M⟦n⟧).obj a) y ≫
    (ModuleCat.restrictScalars (h.stalkMap y).hom).map ((modulesStalkFunctor Y y).map k))
      (cohomologyPullbackMap_shiftQCoh h M e)

/-- The counit $\mathbf{L}h^*\mathbf{R}h_*L \to L$ is compatible with shifts of `L`. -/
theorem adjunctionQCoh_counit_shift (L : quasiCoherentDerivedCategory Y) (n : ℤ) :
    (adjunctionQCoh h).counit.app (L⟦n⟧) =
      (pullbackQCoh h).map (((pushforwardQCoh h).commShiftIso n).hom.app L) ≫
        ((pullbackQCoh h).commShiftIso n).hom.app _ ≫ ((adjunctionQCoh h).counit.app L)⟦n⟧' := by
  have : (adjunctionQCoh h).CommShift ℤ := (adjunctionQCoh h).commShift_of_rightAdjoint ℤ
  have h1 := NatTrans.shift_app_comm (adjunctionQCoh h).counit n L
  rw [Functor.commShiftIso_comp_hom_app, Category.assoc, Functor.commShiftIso_id_hom_app] at h1
  exact (Category.comp_id _).symm.trans h1.symm

/-- The map $(\mathbf{R}h_*L)_{h(y)} \to L_y$ is compatible with shifts of `L`. -/
theorem pushforwardStalkMap_shift (L : quasiCoherentDerivedCategory Y) (y : Y) {n a a' : ℤ}
    (e : n + a = a') :
    (modulesStalkFunctor W (h y)).map ((DerivedCategory.homologyFunctor W.Modules a).map
        (((pushforwardQCoh h).commShiftIso n).hom.app L).hom ≫
          (cohomologyShiftIso ((pushforwardQCoh h).obj L) e).hom) ≫ pushforwardStalkMap h L y a' =
      pushforwardStalkMap h (L⟦n⟧) y a ≫ (ModuleCat.restrictScalars (h.stalkMap y).hom).map
        ((modulesStalkFunctor Y y).map (cohomologyShiftIso L e).hom) := by
  have h1 := pullbackStalkMap_shift h ((pushforwardQCoh h).obj L) y e
  have h2 := pullbackStalkMap_naturality h (y := y) (m := a)
    (((pushforwardQCoh h).commShiftIso n).hom.app L)
  have h3 := cohomologyShiftIso_hom_naturality ((adjunctionQCoh h).counit.app L) e
  have h4 := adjunctionQCoh_counit_shift h L n
  let H : quasiCoherentDerivedCategory Y ⥤ Y.Modules := ObjectProperty.ι _ ⋙
    DerivedCategory.homologyFunctor Y.Modules a
  let K := modulesStalkFunctor Y y ⋙ ModuleCat.restrictScalars (h.stalkMap y).hom
  have key : H.map ((pullbackQCoh h).map (((pushforwardQCoh h).commShiftIso n).hom.app L)) ≫
      (H.map (((pullbackQCoh h).commShiftIso n).hom.app ((pushforwardQCoh h).obj L)) ≫
        (cohomologyShiftIso ((pullbackQCoh h).obj ((pushforwardQCoh h).obj L)) e).hom) ≫
        (DerivedCategory.homologyFunctor Y.Modules a').map ((adjunctionQCoh h).counit.app L).hom =
      H.map ((adjunctionQCoh h).counit.app (L⟦n⟧)) ≫ (cohomologyShiftIso L e).hom := by
    rw [h4, H.map_comp, H.map_comp, Category.assoc, Category.assoc, Category.assoc]
    exact congrArg (fun k ↦ _ ≫ _ ≫ k) h3.symm
  exact (((modulesStalkFunctor W (h y)).map_comp _ _) =≫ _).trans
    (comp_eq_of_shift h1 h2 ((congrArg _ (K.map_comp _ _).symm).trans ((K.map_comp _ _).symm.trans
      ((K.congr_map key).trans (K.map_comp _ _)))))

/-- The relation $\tau(s') = s$ for a morphism $t \colon \mathbf{R}h_*G \to \omega$ gives the one
for the morphism $\mathbf{R}h_*(G[n]) \cong (\mathbf{R}h_*G)[n] \to \omega[n]$. -/
theorem IsTraceLift.shift {G : quasiCoherentDerivedCategory Y}
    {ω : quasiCoherentDerivedCategory W}
    {t : (pushforwardQCoh h).obj G ⟶ ω} {y : Y} {n a a' : ℤ} (e : n + a = a')
    {s' : (modulesStalkFunctor Y y).obj (cohomologySheaf G.obj a')}
    {s : (modulesStalkFunctor W (h y)).obj (cohomologySheaf ω.obj a')}
    (hs : IsTraceLift h t y a' s' s) :
    IsTraceLift h (((pushforwardQCoh h).commShiftIso n).hom.app G ≫ t⟦n⟧') y a
      ((modulesStalkFunctor Y y).map (cohomologyShiftIso G e).inv s')
      ((modulesStalkFunctor W (h y)).map (cohomologyShiftIso ω e).inv s) := by
  obtain ⟨u, rfl, rfl⟩ := hs
  let i : cohomologySheaf ((pushforwardQCoh h).obj (G⟦n⟧)).obj a ≅
      cohomologySheaf ((pushforwardQCoh h).obj G).obj a' :=
    (ObjectProperty.ι _ ⋙ DerivedCategory.homologyFunctor W.Modules a).mapIso
      (((pushforwardQCoh h).commShiftIso n).app G) ≪≫ cohomologyShiftIso _ e
  let S := modulesStalkFunctor W (h y)
  have hu := modulesStalkFunctor_map_inv_hom_apply i.symm (h y) u
  refine ⟨S.map i.inv u, ?_, ?_⟩
  · have h1 := ConcreteCategory.congr_hom (pushforwardStalkMap_shift h G y e) (S.map i.inv u)
    have h2 := (congrArg (pushforwardStalkMap h G y a') hu).symm.trans h1
    exact ((congrArg ((modulesStalkFunctor Y y).map (cohomologyShiftIso G e).inv) h2).trans
      (modulesStalkFunctor_map_inv_hom_apply (cohomologyShiftIso G e) y _)).symm
  · have h1 : (DerivedCategory.homologyFunctor W.Modules a).map
        (((pushforwardQCoh h).commShiftIso n).hom.app G ≫ t⟦n⟧').hom ≫
          (cohomologyShiftIso ω e).hom =
        i.hom ≫ (DerivedCategory.homologyFunctor W.Modules a').map t.hom :=
      (((ObjectProperty.ι _ ⋙ DerivedCategory.homologyFunctor W.Modules a).map_comp _ _) =≫
        _).trans ((Category.assoc _ _ _).trans ((congrArg _
          (cohomologyShiftIso_hom_naturality t e)).trans (Category.assoc _ _ _).symm))
    have h2 := ConcreteCategory.congr_hom ((S.map_comp _ _).symm.trans ((S.congr_map h1).trans
      (S.map_comp _ _))) (S.map i.inv u)
    have h3 := h2.trans (congrArg (S.map ((DerivedCategory.homologyFunctor W.Modules a').map
      t.hom)) hu)
    exact (modulesStalkFunctor_map_inv_hom_apply (cohomologyShiftIso ω e) (h y) _).symm.trans
      (congrArg (S.map (cohomologyShiftIso ω e).inv) h3)

end AlgebraicGeometry
