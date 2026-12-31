/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Curve/ModificationCurve.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Birational.Dominant
public import SchemeTheory.MorphismsOfSchemes.FiniteType.DimensionDominant

/-!
# Closed birational morphisms preserve dimension

A birational morphism of integral schemes induces an isomorphism of function fields. If the morphism
is moreover closed and locally of finite type, and its target is locally Noetherian, then its source
and its target have the same dimension. In particular a modification of a curve has dimension one.

## Main results

* `AlgebraicGeometry.IsBirational.surjective_functionFieldMap`: a birational morphism of
  integral schemes induces a surjection of function fields.
* `AlgebraicGeometry.IsBirational.topologicalKrullDim_eq_of_isClosedMap`: a closed birational
  morphism preserves dimension.

## References

* [Stacks Project, Tag 02JX](https://stacks.math.columbia.edu/tag/02JX)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A dominant birational morphism `X ⟶ Y` of integral schemes induces a surjection from the
function field of `Y` to that of `X`. -/
theorem IsBirational.surjective_functionFieldMap {X Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] {f : X ⟶ Y} [IsDominant f] (hf : IsBirational f) :
    Function.Surjective f.functionFieldMap.hom := by
  have : IsIso (f.stalkMap (genericPoint X)) := hf.isIso_stalkMap _ (by
    rw [genericPoints_eq_singleton]
    rfl)
  exact (asIso ((Y.presheaf.stalkCongr
    (Inseparable.of_eq (map_genericPoint_of_isDominant f).symm)).hom ≫
      f.stalkMap (genericPoint X))).commRingCatIsoToRingEquiv.surjective

/-- Let `f : X ⟶ Y` be a closed birational morphism of integral schemes, locally of finite type,
with `Y` locally Noetherian. Then `X` and `Y` have the same dimension. See also [EGA, IV 5.6.6]. -/
theorem IsBirational.topologicalKrullDim_eq_of_isClosedMap {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian Y] {f : X ⟶ Y} [LocallyOfFiniteType f]
    (hf : IsBirational f) (hcl : IsClosedMap f) :
    topologicalKrullDim X = topologicalKrullDim Y := by
  have := hf.isDominant
  let := f.functionFieldMap.hom.toAlgebra
  have : Algebra.IsAlgebraic Y.functionField X.functionField := ⟨fun x ↦ by
    obtain ⟨a, rfl⟩ := hf.surjective_functionFieldMap x
    exact isAlgebraic_algebraMap a⟩
  rw [topologicalKrullDim_eq_add_trdeg_of_isClosedMap f hcl, trdeg_eq_zero]
  simp

end AlgebraicGeometry
