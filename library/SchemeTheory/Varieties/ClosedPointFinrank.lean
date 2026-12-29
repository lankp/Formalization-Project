/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/ClosedPointFinrank.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.RingTheory.Ideal.Cotangent

/-!
# Degrees at a closed point over an algebraically closed field

Let `k` be an algebraically closed field and let `X` be a scheme locally of finite type over `k`.
At a closed point `x` the structure morphism identifies `k` with the residue field `κ(x)`, so
`κ(x)` has degree one over `k`, and the cotangent space `𝔪_x / 𝔪_x²` of the local ring at `x` has
the same dimension over `k` as it has over `κ(x)`.

## Main results

* `AlgebraicGeometry.Scheme.fromSpecResidueField_toSpecΓ`: the canonical morphism
  `Spec κ(x) ⟶ X` followed by `X ⟶ Spec Γ(X, ⊤)` is the spectrum of evaluation at `x`.

## Implementation notes

The `k`-algebra structure on `κ(x)` is not an instance: it is the one attached to the ring
homomorphism `k ⟶ Γ(X, ⊤) ⟶ κ(x)` obtained from the structure morphism and evaluation at `x`,
and each statement introduces it by a `let`. The `k`-module structure on the cotangent space is
restriction of scalars along that homomorphism.

## References

* [Stacks Project, Tag 00FV](https://stacks.math.columbia.edu/tag/00FV)
-/

@[expose] public noncomputable section

open CategoryTheory IsLocalRing

universe u

namespace AlgebraicGeometry

/-- The canonical morphism `Spec κ(x) ⟶ X`, followed by the unit `X ⟶ Spec Γ(X, ⊤)`, is the
spectrum of evaluation at `x`. -/
public theorem Scheme.fromSpecResidueField_toSpecΓ {X : Scheme.{u}} (x : X) :
    X.fromSpecResidueField x ≫ X.toSpecΓ = Spec.map (X.Γevaluation x) := by
  rw [Scheme.fromSpecResidueField, Category.assoc, Scheme.fromSpecStalk_toSpecΓ,
    ← Spec.map_comp]
  rfl

end AlgebraicGeometry

end
