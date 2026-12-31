/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormsTrace/Uniqueness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# The cartesian square of an affine open and its preimage

## Main results

* `AlgebraicGeometry.isPullback_fromSpec`: the cartesian square of an affine open and its preimage:
  for affine opens `U ⊆ X` and `f⁻¹U ⊆ Y`, the square `Spec Γ(Y, f⁻¹U) → Y` over `Spec Γ(X, U) → X`
  (the canonical open immersions) with vertical maps `f` and `Spec(f.app U)` is cartesian.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped nonZeroDivisors

universe u

namespace AlgebraicGeometry

/-- The cartesian square of an affine open and its preimage: for affine opens `U ⊆ X` and
`f⁻¹U ⊆ Y`, the square `Spec Γ(Y, f⁻¹U) → Y` over `Spec Γ(X, U) → X` (the canonical open immersions)
with vertical maps `f` and `Spec(f.app U)` is cartesian. -/
theorem isPullback_fromSpec {X Y : Scheme.{u}} (f : Y ⟶ X) {U : X.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen (f ⁻¹ᵁ U)) :
    IsPullback hV.fromSpec (Spec.map (f.app U)) f hU.fromSpec := by
  have hsq : Spec.map (f.app U) ≫ hU.isoSpec.inv = hV.isoSpec.inv ≫ f ∣_ U := by
    rw [← cancel_mono U.ι, Category.assoc, Category.assoc, morphismRestrict_ι]
    have h := IsAffineOpen.SpecMap_appLE_fromSpec f hU hV le_rfl
    rwa [← Scheme.Hom.app_eq_appLE] at h
  have s : IsPullback hV.isoSpec.inv (Spec.map (f.app U)) (f ∣_ U) hU.isoSpec.inv :=
    IsPullback.of_horiz_isIso ⟨hsq.symm⟩
  exact s.paste_horiz (isPullback_morphismRestrict f U).flip

end AlgebraicGeometry
