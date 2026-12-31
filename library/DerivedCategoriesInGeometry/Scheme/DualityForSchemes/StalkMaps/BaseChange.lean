/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Descent.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.StalkMaps.Defs
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.Composition
public import SchemeTheory.Schemes.Modules.StalkSpecialization.Defs
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperTrace.BaseChangeCounit
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.StalkMaps.Basic
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.StalkMaps.Composition
import SchemeTheory.Schemes.Modules.StalkSpecialization.Basic

/-!
# The maps of stalks for derived direct images and base change

In a cartesian square with $h \circ p' = p \circ h'$, the points $p(h'(x))$ and $h(p'(x))$ are
equal. The stalks at the two points are identified by the specialization map.

## Main results

* `AlgebraicGeometry.pushforwardStalkMap_baseChangeQCoh`: the base change map is compatible with
  the maps of stalks.
* `AlgebraicGeometry.IsTraceLift.baseChange`: the relation $\tau(s') = s$ is compatible with base
  change.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.10 (2).
-/

public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Duality DCAG.ModuleSkyscraper AlgebraicGeometry.Scheme.Modules

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

/-- The maps $M_{k(x)} \to (\mathbf{L}k^*M)_x$ agree for equal morphisms. -/
theorem pullbackStalkMap_congr {X Z : Scheme.{u}} {k k' : X ⟶ Z} (e : k = k')
    (M : quasiCoherentDerivedCategory Z) (x : X) (m : ℤ) (hx : k' x ⤳ k x)
    (a : (modulesStalkFunctor Z (k x)).obj (cohomologySheaf M.obj m)) :
    (modulesStalkFunctor X x).map ((DerivedCategory.homologyFunctor X.Modules m).map
        ((quasiCoherentDerivedPullbackCongr e).hom.app M).hom) (pullbackStalkMap k M x m a) =
      pullbackStalkMap k' M x m (specializationMap _ hx a) := by
  subst e
  rw [specializationMap_rfl]
  exact ConcreteCategory.congr_hom (((DerivedCategory.homologyFunctor X.Modules m ⋙
    modulesStalkFunctor X x).map_id _)) (pullbackStalkMap k M x m a)

/-- Two isomorphisms are moved to the other side of an equality of elements. -/
private theorem map_comp_inv_inv_apply {C : Type*} [Category C] {R : Type u} [CommRing R]
    (T : C ⥤ ModuleCat.{u} R) {X₁ X₂ X₃ X₄ : C} (a : X₁ ⟶ X₂) (b : X₃ ≅ X₂) (c : X₄ ≅ X₃)
    {x : T.obj X₁} {y : T.obj X₄} (hxy : T.map a x = T.map b.hom (T.map c.hom y)) :
    T.map (a ≫ b.inv ≫ c.inv) x = y := by
  have h1 := congrArg (T.map c.inv) (congrArg (T.map b.inv) hxy)
  simpa [← ConcreteCategory.comp_apply, ← T.map_comp, -Functor.map_comp] using h1

variable {W W' V V' : Scheme.{u}} [CompactSpace W] [QuasiSeparatedSpace W]
    [CompactSpace W'] [QuasiSeparatedSpace W'] [CompactSpace V] [QuasiSeparatedSpace V]
    [CompactSpace V'] [QuasiSeparatedSpace V'] {p' : V' ⟶ V} {h' : V' ⟶ W'} {h : V ⟶ W}
    {p : W' ⟶ W}

/-- The map $(\mathbf{R}h_*L)_{h(p'(x))} \to L_{p'(x)} \to (\mathbf{L}(p')^*L)_x$ is also the
composite through the stalk of $\mathbf{L}p^*\mathbf{R}h_*L$ and the base change map to
$\mathbf{R}h'_*\mathbf{L}(p')^*L$. -/
theorem pushforwardStalkMap_baseChangeQCoh (sq : IsPullback p' h' h p)
    (L : quasiCoherentDerivedCategory V) (x : V') (m : ℤ) (hx : p (h' x) ⤳ h (p' x))
    (u : (modulesStalkFunctor W (h (p' x))).obj
      (cohomologySheaf ((pushforwardQCoh h).obj L).obj m)) :
    pushforwardStalkMap h' ((pullbackQCoh p').obj L) x m ((modulesStalkFunctor W' (h' x)).map
      ((DerivedCategory.homologyFunctor W'.Modules m).map (baseChangeQCoh sq L).hom)
        (pullbackStalkMap p ((pushforwardQCoh h).obj L) (h' x) m (specializationMap _ hx u))) =
      pullbackStalkMap p' L x m (pushforwardStalkMap h L (p' x) m u) := by
  let A := (pushforwardQCoh h).obj L
  let T : quasiCoherentDerivedCategory V' ⥤ _ :=
    ObjectProperty.ι _ ⋙ DerivedCategory.homologyFunctor V'.Modules m ⋙ modulesStalkFunctor V' x
  let P₁ : T.obj ((pullbackQCoh p').obj ((pullbackQCoh h).obj A)) :=
    pullbackStalkMap p' ((pullbackQCoh h).obj A) x m (pullbackStalkMap h A (p' x) m u)
  let P₂ : T.obj ((pullbackQCoh h').obj ((pullbackQCoh p).obj A)) :=
    pullbackStalkMap h' ((pullbackQCoh p).obj A) x m
      (pullbackStalkMap p A (h' x) m (specializationMap _ hx u))
  have i₁ : T.map ((quasiCoherentDerivedPullbackCompIso p' h).hom.app A) P₁ =
      pullbackStalkMap (p' ≫ h) A x m u := pullbackStalkMap_comp p' h A x m u
  have i₂ : T.map ((quasiCoherentDerivedPullbackCompIso h' p).hom.app A) P₂ =
      pullbackStalkMap (h' ≫ p) A x m (specializationMap _ hx u) :=
    pullbackStalkMap_comp h' p A x m _
  have i₃ := pullbackStalkMap_congr sq.w A x m hx u
  have hP : T.map ((quasiCoherentDerivedPullbackCompIso h' p).hom.app A ≫
      (quasiCoherentDerivedPullbackCongr sq.w).inv.app A ≫
        (quasiCoherentDerivedPullbackCompIso p' h).inv.app A) P₂ = P₁ :=
    map_comp_inv_inv_apply T _ ((quasiCoherentDerivedPullbackCongr sq.w).app A)
      ((quasiCoherentDerivedPullbackCompIso p' h).app A)
        (i₂.trans (i₃.symm.trans (congrArg _ i₁.symm)))
  have h1 := ConcreteCategory.congr_hom (pullbackStalkMap_naturality h' (y := x) (m := m)
    (baseChangeQCoh sq L)) (pullbackStalkMap p A (h' x) m (specializationMap _ hx u))
  have h2 := ConcreteCategory.congr_hom (pullbackStalkMap_naturality p' (y := x) (m := m)
    ((adjunctionQCoh h).counit.app L)) (pullbackStalkMap h A (p' x) m u)
  have h3 := ConcreteCategory.congr_hom ((T.map_comp _ _).symm.trans
    ((T.congr_map (pullbackQCoh_map_baseChangeQCoh_comp_counit sq L)))) P₂
  refine (congrArg (T.map ((adjunctionQCoh h').counit.app _)) h1).trans (h3.trans ?_)
  refine Eq.trans ?_ h2.symm
  refine Eq.trans ?_ (congrArg (T.map ((pullbackQCoh p').map ((adjunctionQCoh h).counit.app L))) hP)
  have h4 : ((quasiCoherentDerivedPullbackCompIso h' p).hom.app A ≫
      (quasiCoherentDerivedPullbackCongr sq.w).inv.app A ≫
        (quasiCoherentDerivedPullbackCompIso p' h).inv.app A ≫
          (pullbackQCoh p').map ((adjunctionQCoh h).counit.app L)) =
      ((quasiCoherentDerivedPullbackCompIso h' p).hom.app A ≫
      (quasiCoherentDerivedPullbackCongr sq.w).inv.app A ≫
        (quasiCoherentDerivedPullbackCompIso p' h).inv.app A) ≫
          (pullbackQCoh p').map ((adjunctionQCoh h).counit.app L) := by
    simp only [Category.assoc]
  exact ConcreteCategory.congr_hom ((T.congr_map h4).trans (T.map_comp _ _)) P₂

/-- The relation $\tau(s') = s$ for a morphism $t \colon \mathbf{R}h_*G \to \omega$ implies the one
for the images of `s'` and `s` and the morphism $\mathbf{R}h'_*\mathbf{L}(p')^*G \to
\mathbf{L}p^*\omega$ which corresponds to $\mathbf{L}p^*t$ under base change. -/
theorem IsTraceLift.baseChange (sq : IsPullback p' h' h p)
    {G : quasiCoherentDerivedCategory V} {ω : quasiCoherentDerivedCategory W}
    {t : (pushforwardQCoh h).obj G ⟶ ω}
    {t' : (pushforwardQCoh h').obj ((pullbackQCoh p').obj G) ⟶ (pullbackQCoh p).obj ω}
    (ht : (pullbackQCoh p).map t = baseChangeQCoh sq G ≫ t') {x : V'} {m : ℤ}
    (hx : p (h' x) ⤳ h (p' x)) {s' : (modulesStalkFunctor V (p' x)).obj (cohomologySheaf G.obj m)}
    {s : (modulesStalkFunctor W (h (p' x))).obj (cohomologySheaf ω.obj m)}
    (h1 : IsTraceLift h t (p' x) m s' s) :
    IsTraceLift h' t' x m (pullbackStalkMap p' G x m s')
      (pullbackStalkMap p ω (h' x) m (specializationMap _ hx s)) := by
  obtain ⟨u, rfl, rfl⟩ := h1
  refine ⟨_, pushforwardStalkMap_baseChangeQCoh sq G x m hx u, ?_⟩
  let S := modulesStalkFunctor W' (h' x)
  let H := DerivedCategory.homologyFunctor W'.Modules m
  have h2 := ConcreteCategory.congr_hom (pullbackStalkMap_naturality p (y := h' x) (m := m) t)
    (specializationMap _ hx u)
  have h3 := ConcreteCategory.congr_hom (((ObjectProperty.ι _ ⋙ H ⋙ S).map_comp _ _).symm.trans
    ((ObjectProperty.ι _ ⋙ H ⋙ S).congr_map ht.symm))
      (pullbackStalkMap p ((pushforwardQCoh h).obj G) (h' x) m (specializationMap _ hx u))
  rw [specializationMap_map]
  exact h3.trans h2.symm

end AlgebraicGeometry
