/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/WeaklyAssociatedChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.GeometricPoints
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs

/-!
# Weak association read on an étale chart

Let `X` be an algebraic space over `S`, let `F` be an `𝒪_X`-module and let `x̄` be a geometric
point of `X`. The geometric stalk `F_{x̄}` is formed as the stalk of `F` at the point of the
small étale site determined by `x̄`, with its scalars extended along the comparison of that
stalk's ring with the étale local ring `𝒪_{X, x̄}`. The comparison is a ring isomorphism, so
extension of scalars along it changes neither elements nor annihilators, and weak association of
the maximal ideal may therefore be read off the stalk indexed by the étale charts of `x̄`,
before the extension.

## References

* [Stacks Project, Tag 0CTX](https://stacks.math.columbia.edu/tag/0CTX)
* [Stacks Project, Tag 05VQ](https://stacks.math.columbia.edu/tag/05VQ)
-/

@[expose] public section

open CategoryTheory

open scoped ChangeOfRings

universe u m

/-! ### Scalar extension along a ring isomorphism -/

/-- Extension of scalars along a ring isomorphism, as an additive isomorphism of the underlying
groups: an element is sent to its tensor with `1`. -/
noncomputable def ModuleCat.extendScalarsRingEquivAddEquiv {R T : Type*} [CommRing R]
    [CommRing T] (e : R ≃+* T) (M : ModuleCat R) :
    M ≃+ (ModuleCat.extendScalars e.toRingHom).obj M := by
  letI : Algebra R T := e.toRingHom.toAlgebra
  exact ((TensorProduct.congr (Module.compHom.toLinearEquiv e).symm
    (LinearEquiv.refl R M)).trans (TensorProduct.lid R M)).toAddEquiv.symm

/-- The scalar extension isomorphism along a ring isomorphism sends `x` to `1 ⊗ x`. -/
theorem ModuleCat.extendScalarsRingEquivAddEquiv_apply {R T : Type*} [CommRing R] [CommRing T]
    (e : R ≃+* T) (M : ModuleCat R) (x : M) :
    ModuleCat.extendScalarsRingEquivAddEquiv e M x = (1 : T) ⊗ₜ[R, e.toRingHom] x := by
  let : Algebra R T := e.toRingHom.toAlgebra
  change (TensorProduct.congr (Module.compHom.toLinearEquiv e)
    (LinearEquiv.refl R M)) ((TensorProduct.lid R M).symm x) = _
  simp
  rfl

/-- The scalar extension isomorphism along a ring isomorphism is semilinear along it. -/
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
