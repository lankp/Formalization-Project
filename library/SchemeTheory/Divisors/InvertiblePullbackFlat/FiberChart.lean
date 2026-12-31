/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InvertiblePullbackFlat/FiberChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# The stalk maps of a morphism on affine charts

Let `f : X ⟶ Y` be a morphism of schemes, let `V` be an open of `Y`, let `U` be an open of `X` with
`U ≤ f⁻¹(V)`, and let `x` be a point of `U`. The map of local rings at `x` is compatible with the
map of sections `Γ(Y, V) ⟶ Γ(X, U)`.

## Main results

* `AlgebraicGeometry.germ_stalkMap_appLE`: for `U ≤ f ⁻¹ᵁ V` and `x ∈ U`, the composite `Γ(Y, V) →
  𝒪_{Y, f x} → 𝒪_{X, x}` is the composite `Γ(Y, V) → Γ(X, U) → 𝒪_{X, x}`
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite TopologicalSpace

namespace AlgebraicGeometry

/-- For `U ≤ f ⁻¹ᵁ V` and `x ∈ U`, the composite `Γ(Y, V) → 𝒪_{Y, f x} → 𝒪_{X, x}` is the composite
`Γ(Y, V) → Γ(X, U) → 𝒪_{X, x}`. -/
theorem germ_stalkMap_appLE {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens) (U : X.Opens)
    (e : U ≤ f ⁻¹ᵁ V) (x : X) (hx : x ∈ U) :
    Y.presheaf.germ V (f x) (e hx) ≫ f.stalkMap x =
      f.appLE V U e ≫ X.presheaf.germ U x hx := by
  rw [Scheme.Hom.appLE, Category.assoc, X.presheaf.germ_res]
  exact Scheme.Hom.germ_stalkMap f V x (e hx)

end AlgebraicGeometry

end
