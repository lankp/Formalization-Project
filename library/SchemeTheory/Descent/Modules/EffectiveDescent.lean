/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Modules/EffectiveDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.Modules.TensorEqualizer.Equalizer
public import SchemeTheory.Descent.UniversallyInjective.Defs

/-!
# The base change of the invariants of a descent datum

## Main definitions

* `ModuleCat.descentCounitLinearEquiv`: for a universally injective ring map `R → A`, the base
  change to `A` of the invariants of a descent datum is its module.

## References

* [Stacks Project, Tag 023M](https://stacks.math.columbia.edu/tag/023M)
* [Stacks Project, Tag 08WZ](https://stacks.math.columbia.edu/tag/08WZ)
* [Stacks Project, Tag 08X7](https://stacks.math.columbia.edu/tag/08X7)
* [Stacks Project, Tag 08XA](https://stacks.math.columbia.edu/tag/08XA)
-/

@[expose] public section

universe u w v

namespace ModuleCat

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

open CategoryTheory TensorProduct
open scoped ChangeOfRings

/-- The isomorphism of the base change of the invariants of a descent datum with its module, lifted
to a higher universe. -/
noncomputable def descentComparisonLinearIso
    (h : Algebra.UniversallyInjective R A)
    (D : DescentData.{u, u, w} R A) :
    ModuleCat.of A (A ⊗[R] invariantSubmodule R A D) ≅
      ModuleCat.of A (ULift.{u} D.module) := by
  let hWZ := Classical.choice
    (DescentData.isSplitEqualizer_descentComparison R A D)
  let e₁ := hWZ.isEqualizer
  let e₂ := isLimitTensorPushforward R A h D
  exact e₂.conePointUniqueUpToIso e₁

/-- For a universally injective ring map `R → A`, the base change to `A` of the invariants of a
descent datum is its module. -/
noncomputable def descentCounitLinearEquiv
    (h : Algebra.UniversallyInjective R A)
    (D : DescentData.{u, u, max u w} R A) :
    (A ⊗[R] invariantSubmodule R A D) ≃ₗ[A] D.module := by
  let e := descentComparisonLinearIso R A h D
  have he : Function.Bijective e.hom.hom := by
    rw [← ConcreteCategory.isIso_iff_bijective]
    infer_instance
  let eLift : (A ⊗[R] invariantSubmodule R A D) ≃ₗ[A]
      ULift.{u} D.module := LinearEquiv.ofBijective e.hom.hom he
  exact eLift.trans (ULift.moduleEquiv.{u, max u w, u} (R := A) (M := D.module))

/-- The isomorphism `descentComparisonLinearIso` is compatible with the maps to `A ⊗[R] N`. -/
private theorem descentComparisonLinearIso_spec
    (h : Algebra.UniversallyInjective R A)
    (D : DescentData.{u, u, max u w} R A)
    (x : A ⊗[R] invariantSubmodule R A D) :
    DescentData.descentComparisonHom R A D
        ((descentComparisonLinearIso R A h D).hom.hom x) =
      tensorPushforwardComparison R A D x := by
  let hWZ := Classical.choice (DescentData.isSplitEqualizer_descentComparison R A D)
  let e₁ := hWZ.isEqualizer
  let e₂ := isLimitTensorPushforward R A h D
  have he : (descentComparisonLinearIso R A h D).hom ≫
      ModuleCat.ofHom (DescentData.descentComparisonHom R A D) =
      ModuleCat.ofHom (tensorPushforwardComparison R A D) :=
    CategoryTheory.Limits.IsLimit.conePointUniqueUpToIso_hom_comp e₂ e₁
      CategoryTheory.Limits.WalkingParallelPair.zero
  have hx := congrArg (fun f : ModuleCat.of A
      (A ⊗[R] invariantSubmodule R A D) ⟶
      ModuleCat.of A (A ⊗[R] restrictModule R A D.module) ↦ f.hom x) he
  simpa using hx

/-- The isomorphism `descentCounitLinearEquiv` sends `a ⊗ m` to `a • m`. -/
theorem descentCounitLinearEquiv_tmul
    (h : Algebra.UniversallyInjective R A)
    (D : DescentData.{u, u, max u w} R A)
    (a : A) (m : invariantSubmodule R A D) :
    descentCounitLinearEquiv R A h D (a ⊗ₜ[R] m) = a • (m.1 : D.module) := by
  have hs := descentComparisonLinearIso_spec R A h D (a ⊗ₜ[R] m)
  have hcmp₁ : DescentData.descentComparisonHom R A D
      (ULift.up (descentCounitLinearEquiv R A h D (a ⊗ₜ[R] m))) =
      a ⊗ₜ[R] (m.1 : restrictModule R A D.module) := by
    simpa [descentCounitLinearEquiv, tensorPushforwardComparison,
      LinearMap.lTensor_tmul] using hs
  have hmul : D.transitionRestrictScalars R A
      (((a • (m.1 : D.module) : D.module) : restrictModule R A D.module) ⊗ₜ[R]
        (1 : A)) = a ⊗ₜ[R] (m.1 : restrictModule R A D.module) := by
    have hcmp := (tensorPushforwardComparison_tmul R A D a m).symm
    change D.transitionRestrictScalars R A
      ((a • (m.1 : restrictModule R A D.module)) ⊗ₜ[R] (1 : A)) =
        a ⊗ₜ[R] (m.1 : restrictModule R A D.module) at hcmp
    convert hcmp using 1
  let n : D.module := a • (m.1 : D.module)
  have hcmp₂ : DescentData.descentComparisonHom R A D (ULift.up n) =
      a ⊗ₜ[R] (m.1 : restrictModule R A D.module) := by
    rw [DescentData.descentComparisonHom_apply R A D n]
    change D.transitionRestrictScalars R A
      (((a • (m.1 : D.module) : D.module) : restrictModule R A D.module)
        ⊗ₜ[R] (1 : A)) = _
    exact hmul
  exact congrArg ULift.down
    (DescentData.descentComparisonHom_injective R A D (hcmp₁.trans hcmp₂.symm))

end ModuleCat
