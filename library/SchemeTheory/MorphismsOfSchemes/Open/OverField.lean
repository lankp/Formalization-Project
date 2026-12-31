/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Open/OverField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Preliminaries.Tags.StacksAttribute

/-!
# Schemes over a field are universally open

## Main results

* `AlgebraicGeometry.universallyOpen_of_field`: a morphism `X ⟶ Spec k` for a field `k` is
  universally open.
* `AlgebraicGeometry.isOpenMap_pullback_fst_specMap_algebraMap`: for a field extension `K/k` the
  projection `X_K ⟶ X` is open.

## References

* [Stacks Project, Tag 0383](https://stacks.math.columbia.edu/tag/0383)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- A morphism `X ⟶ Spec k` for a field `k` is universally open ([Stacks, Tag 0383]). -/
@[stacks 0383]
theorem universallyOpen_of_field (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) : UniversallyOpen f :=
  inferInstance

/-- For a field extension `K/k` and a scheme `X` over `k`, the projection `X_K ⟶ X` is open. -/
theorem isOpenMap_pullback_fst_specMap_algebraMap (k K : Type u) [Field k] [Field K]
    [Algebra k K] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    IsOpenMap (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :=
  (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).isOpenMap

end AlgebraicGeometry
