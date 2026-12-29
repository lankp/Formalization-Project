/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CohomologyPullback.Defs
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CohomologySheaf
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperTrace.Defs
public import SchemeTheory.Schemes.Modules.StalkPullback.Defs

/-!
# The stalks of a derived pullback and of a derived direct image

## Main definitions

* `AlgebraicGeometry.pullbackStalkMap`: the map $M_{h(y)} \to (\mathbf{L}h^*M)_y$ on $H^m$.
* `AlgebraicGeometry.pushforwardStalkMap`: the map $(\mathbf{R}h_*L)_{h(y)} \to L_y$ on $H^m$.
* `AlgebraicGeometry.IsTraceLift`: the relation between the stalks of `G` and of $\omega$ given by a
  morphism $\mathbf{R}h_*G \to \omega$.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.9 (1).
* [Stacks Project](https://stacks.math.columbia.edu), Tag 0098.
-/

@[expose] public noncomputable section

open CategoryTheory
open DCAG.Duality DCAG.ModuleSkyscraper AlgebraicGeometry.Scheme.Modules

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W Y : Scheme.{u}} (h : Y ⟶ W)

/-- The canonical map $M_{h(y)} \to (\mathbf{L}h^*M)_y$, on $H^m$: the map
$a \mapsto 1 \otimes a$ to the stalk of $h^*H^m(M)$, followed by the canonical map
$h^*H^m(M) \to H^m(\mathbf{L}h^*M)$.  It is linear over $\mathcal{O}_{W,h(y)}$. -/
def pullbackStalkMap (M : quasiCoherentDerivedCategory W) (y : Y) (m : ℤ) :
    (modulesStalkFunctor W (h y)).obj (cohomologySheaf M.obj m) ⟶
      (ModuleCat.restrictScalars (h.stalkMap y).hom).obj
        ((modulesStalkFunctor Y y).obj (cohomologySheaf ((pullbackQCoh h).obj M).obj m)) :=
  stalkPullbackMap h (cohomologySheaf M.obj m) y ≫
    (ModuleCat.restrictScalars (h.stalkMap y).hom).map
      ((modulesStalkFunctor Y y).map ((cohomologyPullbackMap h m).app M.obj))

section Pushforward

variable [CompactSpace W] [QuasiSeparatedSpace W] [CompactSpace Y] [QuasiSeparatedSpace Y]

/-- The canonical map $(\mathbf{R}h_*L)_{h(y)} \to L_y$, on $H^m$: the map to the stalk of
$\mathbf{L}h^*\mathbf{R}h_*L$, followed by the counit of the adjunction of $\mathbf{L}h^*$ with
$\mathbf{R}h_*$. -/
def pushforwardStalkMap (L : quasiCoherentDerivedCategory Y) (y : Y) (m : ℤ) :
    (modulesStalkFunctor W (h y)).obj (cohomologySheaf ((pushforwardQCoh h).obj L).obj m) ⟶
      (ModuleCat.restrictScalars (h.stalkMap y).hom).obj
        ((modulesStalkFunctor Y y).obj (cohomologySheaf L.obj m)) :=
  pullbackStalkMap h ((pushforwardQCoh h).obj L) y m ≫
    (ModuleCat.restrictScalars (h.stalkMap y).hom).map ((modulesStalkFunctor Y y).map
      ((DerivedCategory.homologyFunctor Y.Modules m).map
        ((adjunctionQCoh h).counit.app L).hom))

/-- **Definition 9.9 (1)** (`def:pairs`), the relation $\tau(s') = s$, for a morphism $t \colon
\mathbf{R}h_*G \to \omega$ in place of the trace, a point `y` of `Y` and stalks of $H^m$.  Here
$\tau$ is the inverse of the map $(\mathbf{R}h_*G)_{h(y)} \to G_y$ followed by the map
$(\mathbf{R}h_*G)_{h(y)} \to \omega_{h(y)}$ given by `t`.  Over the open subset $U_h$ over which `h`
is an isomorphism the first map is an isomorphism, and the relation is the graph of $\tau$
(`AlgebraicGeometry.exists_isTraceLift_iff`). -/
def IsTraceLift {G : quasiCoherentDerivedCategory Y} {ω : quasiCoherentDerivedCategory W}
    (t : (pushforwardQCoh h).obj G ⟶ ω) (y : Y) (m : ℤ)
    (s' : (modulesStalkFunctor Y y).obj (cohomologySheaf G.obj m))
    (s : (modulesStalkFunctor W (h y)).obj (cohomologySheaf ω.obj m)) : Prop :=
  ∃ u : (modulesStalkFunctor W (h y)).obj (cohomologySheaf ((pushforwardQCoh h).obj G).obj m),
    pushforwardStalkMap h G y m u = s' ∧
      (modulesStalkFunctor W (h y)).map
        ((DerivedCategory.homologyFunctor W.Modules m).map t.hom) u = s

end Pushforward

end AlgebraicGeometry
