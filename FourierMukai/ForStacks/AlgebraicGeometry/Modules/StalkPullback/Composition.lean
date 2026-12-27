/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Modules.StalkPullback.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Modules.StalkPullback.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackStalkGerm
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackStalkMateComp

/-!
# The stalks of a pullback along a composite

## Main results

* `AlgebraicGeometry.Scheme.Modules.stalkPullbackMap_comp`: the map $N_{g(f(x))} \to
  ((g \circ f)^*N)_x$ is the composite of the maps for `g` and for `f`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.10 (1).
-/

public section

open CategoryTheory TopologicalSpace Opposite
open Stacks.ModuleSkyscraper

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The map $a \mapsto 1 \otimes a$ from $N_{g(f(x))}$ to the stalk of $(g \circ f)^*N$ at `x` is
the composite of the one for `g` and the one for `f`. -/
theorem stalkPullbackMap_comp (N : Z.Modules) (x : X)
    (a : (modulesStalkFunctor Z (g (f x))).obj N) :
    (modulesStalkFunctor X x).map ((Scheme.Modules.pullbackComp f g).hom.app N)
        (stalkPullbackMap f ((Scheme.Modules.pullback g).obj N) x (stalkPullbackMap g N (f x) a)) =
      stalkPullbackMap (f ≫ g) N x a := by
  obtain ⟨V, hV, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq N.presheaf a
  have h := unit_conjugateEquiv (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
    ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
      (Scheme.Modules.pullbackPushforwardAdjunction f)) (Scheme.Modules.pullbackComp f g).hom N
  rw [conjugateEquiv_pullbackComp_hom] at h
  have ht := congrArg (fun φ : N ⟶ _ ↦ (φ.val.app (op V)).hom t) h
  have h1 := (congrArg (stalkPullbackMap f ((Scheme.Modules.pullback g).obj N) x)
    (stalkPullbackMap_germ g N (f x) hV t)).trans
      (stalkPullbackMap_germ f _ x (V := g ⁻¹ᵁ V) hV _)
  refine (congrArg _ h1).trans ?_
  refine (modulesStalkFunctor_map_germ _ _ _ _ _).trans ?_
  refine Eq.trans ?_ (stalkPullbackMap_germ (f ≫ g) N x hV t).symm
  exact congrArg _ ht.symm

end AlgebraicGeometry.Scheme.Modules
