/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Differentials/BoxProductFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import SchemeTheory.MorphismsOfSchemes.ExternalTensorPullback.ComparisonSections
public import SchemeTheory.Schemes.QuasiCoherent.TildeTensorSections

/-!
# Additivity of the sections `x ⊠ y`

## Main results

* `DCAG.ExternalTensorPullback.externalTensorSection_add_left`,
  `DCAG.ExternalTensorPullback.externalTensorSection_add_right`: the section `x ⊠ y` is additive in
  `x` and in `y`.

## References

* [Stacks Project, Tag 0G45](https://stacks.math.columbia.edu/tag/0G45)
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

open DCAG.SheafOfModules.TensorStalkRingedSpace
open DCAG.ExternalTensorPullback

universe u

namespace DCAG.ExternalTensorPullback

/-- The section `x ⊠ y` is additive in `x`. -/
theorem externalTensorSection_add_left {S P Q : Scheme.{u}} (p : P ⟶ S) (q : Q ⟶ S)
    (F : P.Modules) (G : Q.Modules) {U : P.Opens} {V : Q.Opens} (x x' : Γ(F, U)) (y : Γ(G, V))
    (W : (pullback p q).Opens) (hW₁ : W ≤ pullback.fst p q ⁻¹ᵁ U)
    (hW₂ : W ≤ pullback.snd p q ⁻¹ᵁ V) :
    externalTensorSection p q F G (x + x') y W hW₁ hW₂ =
      externalTensorSection p q F G x y W hW₁ hW₂ +
        externalTensorSection p q F G x' y W hW₁ hW₂ := by
  unfold externalTensorSection
  exact (congrArg _ ((congrArg (· ⊗ₜ _) ((congrArg _ (map_add _ x x')).trans (map_add _ _ _))).trans
    (TensorProduct.add_tmul _ _ _))).trans (toTensorSheafSection_add _ _ _ _ _ _)

/-- The section `x ⊠ y` is additive in `y`. -/
theorem externalTensorSection_add_right {S P Q : Scheme.{u}} (p : P ⟶ S) (q : Q ⟶ S)
    (F : P.Modules) (G : Q.Modules) {U : P.Opens} {V : Q.Opens} (x : Γ(F, U)) (y y' : Γ(G, V))
    (W : (pullback p q).Opens) (hW₁ : W ≤ pullback.fst p q ⁻¹ᵁ U)
    (hW₂ : W ≤ pullback.snd p q ⁻¹ᵁ V) :
    externalTensorSection p q F G x (y + y') W hW₁ hW₂ =
      externalTensorSection p q F G x y W hW₁ hW₂ +
        externalTensorSection p q F G x y' W hW₁ hW₂ := by
  unfold externalTensorSection
  exact (congrArg _ ((congrArg (_ ⊗ₜ ·) ((congrArg _ (map_add _ y y')).trans (map_add _ _ _))).trans
    (TensorProduct.tmul_add _ _ _))).trans (toTensorSheafSection_add _ _ _ _ _ _)

end DCAG.ExternalTensorPullback
