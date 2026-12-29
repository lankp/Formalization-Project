/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Curve/ModificationCurve.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Birational.Dominant
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
public import SchemeTheory.MorphismsOfSchemes.FiniteType.DimensionDominant
public import SchemeTheory.Varieties.Curve.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Preliminaries.Tags.EgaSgaAttribute

/-!
# A modification of a curve is a curve

Let `k` be a field and `X` a curve over `k`. If `g : X' ⟶ X` is a modification — proper,
birational, with `X'` integral ([Stacks, Tag 0AAZ]) — then `X'` is a curve over `k` as well.

The variety conditions are stable under composition with the proper morphism `g`. For the
dimension, a birational morphism of integral schemes is dominant
(`AlgebraicGeometry.IsBirational.isDominant`) and induces an isomorphism of
function fields, so the transcendence degree of `k(X')` over `k(X)` is zero, and a proper
morphism is closed; the dimension formula for a closed dominant morphism ([Stacks, Tag 02JX],
`AlgebraicGeometry.topologicalKrullDim_eq_add_trdeg_of_isClosedMap`) then gives
`dim X' = dim X = 1`.

## Main results

* `AlgebraicGeometry.IsBirational.surjective_functionFieldMap` — a birational morphism of
  integral schemes induces a surjection of function fields.
* `AlgebraicGeometry.IsBirational.topologicalKrullDim_eq_of_isClosedMap` — a closed birational
  morphism of integral schemes, locally of finite type over a locally Noetherian target,
  preserves dimension.

## References

* [Stacks Project, Tag 0AAZ](https://stacks.math.columbia.edu/tag/0AAZ)
* [Stacks Project, Tag 02JX](https://stacks.math.columbia.edu/tag/02JX)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- **A birational morphism of integral schemes induces a surjection of function fields**: the
stalk map at the generic point is an isomorphism. -/
theorem IsBirational.surjective_functionFieldMap {X Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] {f : X ⟶ Y} [IsDominant f] (hf : IsBirational f) :
    Function.Surjective (functionFieldMap f) := by
  have : IsIso (f.stalkMap (genericPoint X)) := hf.isIso_stalkMap _ (by
    rw [genericPoints_eq_singleton]
    rfl)
  exact (asIso ((Y.presheaf.stalkCongr
    (Inseparable.of_eq (map_genericPoint_of_isDominant f).symm)).hom ≫
      f.stalkMap (genericPoint X))).commRingCatIsoToRingEquiv.surjective

/-- **A closed birational morphism of integral schemes preserves dimension**, for a morphism
locally of finite type to a locally Noetherian scheme: the function field extension is trivial,
so the transcendence degree term of the dimension formula of [Stacks, Tag 02JX] vanishes. -/
@[ega "IV 5.6.6" "special case"]
theorem IsBirational.topologicalKrullDim_eq_of_isClosedMap {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian Y] {f : X ⟶ Y} [LocallyOfFiniteType f]
    (hf : IsBirational f) (hcl : IsClosedMap f) :
    topologicalKrullDim X = topologicalKrullDim Y := by
  have := hf.isDominant
  let := (functionFieldMap f).toAlgebra
  have : Algebra.IsAlgebraic Y.functionField X.functionField := ⟨fun x => by
    obtain ⟨a, rfl⟩ := hf.surjective_functionFieldMap x
    exact isAlgebraic_algebraMap a⟩
  rw [topologicalKrullDim_eq_add_trdeg_of_isClosedMap f hcl, trdeg_eq_zero]
  simp

end AlgebraicGeometry

end
