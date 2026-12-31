/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/WeaklyAssociatedChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.LocallyNoetherianFiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Defs
public import Preliminaries.CommutativeAlgebra.Ideal.SymbolicPower
public import Preliminaries.ModulesOnSites.Sheaf.ModuleStalkFunctor

/-!
# Extension of scalars along a ring isomorphism

## Main definitions

* `ModuleCat.extendScalarsRingEquivAddEquiv`: a module is isomorphic, as an additive group, to its
  extension of scalars along a ring isomorphism. The isomorphism is semilinear.

## References

* [Stacks Project, Tag 0CTX](https://stacks.math.columbia.edu/tag/0CTX)
-/

@[expose] public section

open scoped ChangeOfRings

/-- The isomorphism `x ↦ 1 ⊗ x` of the additive group of a module with that of its extension of
scalars along a ring isomorphism. -/
noncomputable def ModuleCat.extendScalarsRingEquivAddEquiv {R T : Type*} [CommRing R]
    [CommRing T] (e : R ≃+* T) (M : ModuleCat R) :
    M ≃+ (ModuleCat.extendScalars e.toRingHom).obj M := by
  letI : Algebra R T := e.toRingHom.toAlgebra
  exact ((TensorProduct.congr (Module.compHom.toLinearEquiv e).symm
    (LinearEquiv.refl R M)).trans (TensorProduct.lid R M)).toAddEquiv.symm

/-- The map `extendScalarsRingEquivAddEquiv` takes `x` to `1 ⊗ x`. -/
theorem ModuleCat.extendScalarsRingEquivAddEquiv_apply {R T : Type*} [CommRing R] [CommRing T]
    (e : R ≃+* T) (M : ModuleCat R) (x : M) :
    ModuleCat.extendScalarsRingEquivAddEquiv e M x = (1 : T) ⊗ₜ[R, e.toRingHom] x := by
  let : Algebra R T := e.toRingHom.toAlgebra
  change (TensorProduct.congr (Module.compHom.toLinearEquiv e)
    (LinearEquiv.refl R M)) ((TensorProduct.lid R M).symm x) = _
  exact congrArg (· ⊗ₜ[R] x) (map_one e)

/-- The map `extendScalarsRingEquivAddEquiv` is semilinear along the ring isomorphism. -/
theorem ModuleCat.extendScalarsRingEquivAddEquiv_smul {R T : Type*} [CommRing R] [CommRing T]
    (e : R ≃+* T) (M : ModuleCat R) (r : R) (x : M) :
    ModuleCat.extendScalarsRingEquivAddEquiv e M (r • x) =
      e r • ModuleCat.extendScalarsRingEquivAddEquiv e M x := by
  let : Algebra R T := e.toRingHom.toAlgebra
  rw [ModuleCat.extendScalarsRingEquivAddEquiv_apply,
    ModuleCat.extendScalarsRingEquivAddEquiv_apply]
  change (1 : T) ⊗ₜ[R] (r • x) = e r • ((1 : T) ⊗ₜ[R] x)
  rw [TensorProduct.smul_tmul', TensorProduct.tmul_smul (R := R) r (1 : T) x]
  congr 1

end
