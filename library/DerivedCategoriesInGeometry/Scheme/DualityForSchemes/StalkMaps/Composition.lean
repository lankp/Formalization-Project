/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Descent.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.StalkMaps.Defs
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.Composition
public import SchemeTheory.MorphismsOfSchemes.Birational.Defs
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CohomologyPullback.Composition
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperTrace.CounitComposition
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.StalkMaps.Basic
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.StalkMaps.Pushforward
import SchemeTheory.Schemes.Modules.StalkPullback.Basic
import SchemeTheory.Schemes.Modules.StalkPullback.Composition

/-!
# The maps of stalks for derived pullback and direct image along a composite

## Main results

* `AlgebraicGeometry.pullbackStalkMap_comp`, `AlgebraicGeometry.pushforwardStalkMap_comp`: the maps
  $M_{h(g(x))} \to (\mathbf{L}(h \circ g)^*M)_x$ and $(\mathbf{R}(h \circ g)_*L)_{h(g(x))} \to L_x$
  are the composites of the ones for `g` and `h`.
* `AlgebraicGeometry.IsTraceLift.comp`: the identity $\tau^{h \circ g} = \tau^h \circ \tau^g$.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.10 (1).
-/

public section

open CategoryTheory
open DCAG.Duality DCAG.ModuleSkyscraper AlgebraicGeometry.Scheme.Modules

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

section Pullback

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The map $M_{g(f(x))} \to (\mathbf{L}(g \circ f)^*M)_x$ is the composite of the maps for `g`
and for `f`. -/
theorem pullbackStalkMap_comp (M : quasiCoherentDerivedCategory Z) (x : X) (m : ℤ)
    (a : (modulesStalkFunctor Z (g (f x))).obj (cohomologySheaf M.obj m)) :
    (modulesStalkFunctor X x).map ((DerivedCategory.homologyFunctor X.Modules m).map
        ((derivedPullbackCompIso f g).hom.app M.obj))
        (pullbackStalkMap f ((pullbackQCoh g).obj M) x m (pullbackStalkMap g M (f x) m a)) =
      pullbackStalkMap (f ≫ g) M x m a := by
  let S := modulesStalkFunctor X x
  have h1 := (S.map_comp _ _).symm.trans
    ((congrArg S.map (cohomologyPullbackMap_comp f g m M.obj)).trans
      ((S.map_comp _ _).trans (congrArg _ (S.map_comp _ _))))
  let b := stalkPullbackMap g (cohomologySheaf M.obj m) (f x) a
  have h2 := ConcreteCategory.congr_hom h1 (stalkPullbackMap f _ x b)
  have h3 := stalkPullbackMap_comp f g (cohomologySheaf M.obj m) x a
  have h4 := ConcreteCategory.congr_hom
    (stalkPullbackMap_naturality f ((cohomologyPullbackMap g m).app M.obj) x) b
  refine Eq.trans ?_ (h2.symm.trans
    (congrArg (S.map ((cohomologyPullbackMap (f ≫ g) m).app M.obj)) h3))
  exact congrArg (fun c ↦ S.map ((DerivedCategory.homologyFunctor X.Modules m).map
    ((derivedPullbackCompIso f g).hom.app M.obj)) (S.map ((cohomologyPullbackMap f m).app
      ((derivedPullback g).obj M.obj)) c)) h4

end Pullback

variable {X Y Z : Scheme.{u}} (g : X ⟶ Y) (h : Y ⟶ Z)

section Pushforward

variable [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y]
  [CompactSpace Z] [QuasiSeparatedSpace Z]

/-- The map $(\mathbf{R}(h \circ g)_*L)_{h(g(x))} \to L_x$ is the composite of the maps for `h` and
for `g`. -/
theorem pushforwardStalkMap_comp (L : quasiCoherentDerivedCategory X) (x : X) (m : ℤ)
    (v : (modulesStalkFunctor Z (h (g x))).obj
      (cohomologySheaf ((pushforwardQCoh h).obj ((pushforwardQCoh g).obj L)).obj m)) :
    pushforwardStalkMap (g ≫ h) L x m ((modulesStalkFunctor Z (h (g x))).map
        ((DerivedCategory.homologyFunctor Z.Modules m).map
          ((pushforwardQCohComp g h).hom.app L).hom) v) =
      pushforwardStalkMap g L x m
        (pushforwardStalkMap h ((pushforwardQCoh g).obj L) (g x) m v) := by
  let S := modulesStalkFunctor X x
  let H := DerivedCategory.homologyFunctor X.Modules m
  have h1 := ConcreteCategory.congr_hom (pullbackStalkMap_naturality (g ≫ h) (y := x) (m := m)
    ((pushforwardQCohComp g h).hom.app L)) v
  have h2 := pullbackStalkMap_comp g h
    ((pushforwardQCoh h).obj ((pushforwardQCoh g).obj L)) x m v
  have h3 := ConcreteCategory.congr_hom (pullbackStalkMap_naturality g (y := x) (m := m)
    ((adjunctionQCoh h).counit.app ((pushforwardQCoh g).obj L)))
      (pullbackStalkMap h ((pushforwardQCoh h).obj ((pushforwardQCoh g).obj L)) (g x) m v)
  have h4 := pullbackQCoh_map_comp_counit g h L
  let w := pullbackStalkMap g ((pullbackQCoh h).obj
    ((pushforwardQCoh h).obj ((pushforwardQCoh g).obj L))) x m
      (pullbackStalkMap h ((pushforwardQCoh h).obj ((pushforwardQCoh g).obj L)) (g x) m v)
  have h5 : S.map (H.map ((adjunctionQCoh (g ≫ h)).counit.app L).hom)
      (S.map (H.map ((pullbackQCoh (g ≫ h)).map ((pushforwardQCohComp g h).hom.app L)).hom)
        (S.map (H.map ((derivedPullbackCompIso g h).hom.app
          ((pushforwardQCoh h).obj ((pushforwardQCoh g).obj L)).obj)) w)) =
      S.map (H.map ((adjunctionQCoh g).counit.app L).hom) (S.map (H.map ((pullbackQCoh g).map
        ((adjunctionQCoh h).counit.app ((pushforwardQCoh g).obj L))).hom) w) :=
    (ConcreteCategory.congr_hom (((H ⋙ S).map_comp _ _).symm.trans
    (((H ⋙ S).congr_map h4.symm).trans (((H ⋙ S).map_comp _ _).trans
      (congrArg _ ((H ⋙ S).map_comp _ _))))) w).symm
  refine (congrArg (S.map (H.map ((adjunctionQCoh (g ≫ h)).counit.app L).hom)) h1).trans ?_
  refine (congrArg (fun c ↦ S.map (H.map ((adjunctionQCoh (g ≫ h)).counit.app L).hom)
    (S.map (H.map ((pullbackQCoh (g ≫ h)).map ((pushforwardQCohComp g h).hom.app L)).hom) c))
      h2.symm).trans ?_
  refine h5.trans ?_
  exact congrArg (S.map (H.map ((adjunctionQCoh g).counit.app L).hom)) h3.symm

end Pushforward

/-- If `h` is an isomorphism over a neighbourhood of $h(g(x))$, then the relations $\tau^g(s'') =
s'$ and $\tau^h(s') = s$ imply $\tau^{h \circ g}(s'') = s$, where $\tau^{h \circ g}$ is defined by
the composite $\mathbf{R}(h \circ g)_*G' \cong \mathbf{R}h_*\mathbf{R}g_*G' \to \mathbf{R}h_*G \to
\omega$. -/
theorem IsTraceLift.comp [CompactSpace X] [QuasiSeparatedSpace X] [IsNoetherian Y] [IsNoetherian Z]
    {G' : quasiCoherentDerivedCategory X} {G : quasiCoherentDerivedCategory Y}
    {ω : quasiCoherentDerivedCategory Z} {t' : (pushforwardQCoh g).obj G' ⟶ G}
    {t : (pushforwardQCoh h).obj G ⟶ ω} {x : X} (hx : h (g x) ∈ h.isoOpen) {m : ℤ}
    {s'' : (modulesStalkFunctor X x).obj (cohomologySheaf G'.obj m)}
    {s' : (modulesStalkFunctor Y (g x)).obj (cohomologySheaf G.obj m)}
    {s : (modulesStalkFunctor Z (h (g x))).obj (cohomologySheaf ω.obj m)}
    (h' : IsTraceLift g t' x m s'' s') (h'' : IsTraceLift h t (g x) m s' s) :
    IsTraceLift (g ≫ h) ((pushforwardQCohComp g h).inv.app G' ≫ (pushforwardQCoh h).map t' ≫ t)
      x m s'' s := by
  obtain ⟨u, hu, hu'⟩ := h'
  obtain ⟨u₁, hu₁, hu₁'⟩ := h''
  have := isIso_pushforwardStalkMap h ((pushforwardQCoh g).obj G') hx m
  have := isIso_pushforwardStalkMap h G hx m
  obtain ⟨v, hv⟩ := (ConcreteCategory.bijective_of_isIso
    (pushforwardStalkMap h ((pushforwardQCoh g).obj G') (g x) m)).surjective u
  have h1 := ConcreteCategory.congr_hom (pushforwardStalkMap_naturality h t' (g x) m) v
  have h2 : (modulesStalkFunctor Z (h (g x))).map ((DerivedCategory.homologyFunctor Z.Modules m).map
      ((pushforwardQCoh h).map t').hom) v = u₁ :=
    (ConcreteCategory.bijective_of_isIso (pushforwardStalkMap h G (g x) m)).injective
      (h1.trans ((congrArg _ hv).trans (hu'.trans hu₁.symm)))
  refine ⟨_, (pushforwardStalkMap_comp g h G' x m v).trans ((congrArg _ hv).trans hu), ?_⟩
  let S := modulesStalkFunctor Z (h (g x))
  let H := DerivedCategory.homologyFunctor Z.Modules m
  have h3 : ((pushforwardQCohComp g h).hom.app G').hom ≫ ((pushforwardQCohComp g h).inv.app G' ≫
      (pushforwardQCoh h).map t' ≫ t).hom = ((pushforwardQCoh h).map t').hom ≫ t.hom := by
    simp only [← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id_app_assoc]
  have h4 := ConcreteCategory.congr_hom (((H ⋙ S).map_comp _ _).symm.trans
    (((H ⋙ S).congr_map h3).trans ((H ⋙ S).map_comp _ _))) v
  exact h4.trans ((congrArg (S.map (H.map t.hom)) h2).trans hu₁')

end AlgebraicGeometry
