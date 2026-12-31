/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Topology.Sheaves.CommRingCat
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOnSpaces.Category.ModuleCat.Sheaf.PullbackStalkColimit

/-!
# The map from the stalk of a module to the stalk of its pullback

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.stalkPullbackMap`: the map $F_{h(y)} \to (h^*F)_y$,
  $a \mapsto 1 \otimes a$, for a morphism $h \colon Y \to W$ and an $\mathcal{O}_W$-module `F`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0098.
-/

@[expose] public noncomputable section

open CategoryTheory
open DCAG.ModuleSkyscraper

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {W Y : Scheme.{u}} (h : Y ⟶ W)

/-- The canonical map $F_{h(y)} \to (h^*F)_y$, $a \mapsto 1 \otimes a$, for AxiomMath's isomorphism
$(h^*F)_y \cong \mathcal{O}_{Y,y} \otimes F_{h(y)}$ ([Stacks, Tag 0098]).  It is linear over
$\mathcal{O}_{W,h(y)}$. -/
def stalkPullbackMap (F : W.Modules) (y : Y) :
    (modulesStalkFunctor W (h y)).obj F ⟶
      (ModuleCat.restrictScalars (h.stalkMap y).hom).obj
        ((modulesStalkFunctor Y y).obj ((Scheme.Modules.pullback h).obj F)) :=
  (ModuleCat.extendRestrictScalarsAdj (h.stalkMap y).hom).homEquiv _ _
    ((pullbackStalkIso h y).hom.app F)

end AlgebraicGeometry.Scheme.Modules
