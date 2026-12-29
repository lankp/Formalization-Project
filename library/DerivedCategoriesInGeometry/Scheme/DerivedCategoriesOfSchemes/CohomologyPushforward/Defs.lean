/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CohomologyPullback.Defs
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Duality.TwistedInverseImage.QuasiCoherentPullback

/-!
# Cohomology sheaves of the derived direct image

For a morphism `g : X ⟶ Y` of schemes and an object `L` of the derived category of `X`, the map
$H^m(\mathbf{R}g_*L) \to g_*H^m(L)$.

## Main definitions

* `DCAG.Duality.cohomologyPushforwardMap`: the map, natural in `L`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory DerivedCategory

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace DCAG.Duality

variable {X Y : Scheme.{u}} (g : X ⟶ Y)

/-- The canonical map $H^m(\mathbf{R}g_*L) \to g_*H^m(L)$, natural in the object `L` of the derived
category: the adjoint of
$g^*H^m(\mathbf{R}g_*L) \to H^m(\mathbf{L}g^*\mathbf{R}g_*L) \to H^m(L)$. -/
def cohomologyPushforwardMap (m : ℤ) :
    derivedPushforward g ⋙ homologyFunctor Y.Modules m ⟶
      homologyFunctor X.Modules m ⋙ Scheme.Modules.pushforward g where
  app L := (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
    ((cohomologyPullbackMap g m).app _ ≫
      (homologyFunctor X.Modules m).map ((derivedAdjunction g).counit.app L))
  naturality L L' f := by
    have h1 := (derivedAdjunction g).counit.naturality f
    have h2 := (cohomologyPullbackMap g m).naturality ((derivedPushforward g).map f)
    dsimp only [Functor.comp_map, Functor.id_map] at h1 h2 ⊢
    rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_right,
      Category.assoc, ← Functor.map_comp, ← h1, Functor.map_comp, ← reassoc_of% h2]

end DCAG.Duality
