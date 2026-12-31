/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Module/Localization/UniversalInjectivity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Localization of universally injective maps

Let `A → B` be a ring map, `S` a submonoid of `A` and `S'` a submonoid of `B`. Let `f` be a map of
`B`-modules and `Q` an `A`-module.

## Main results

* `IsLocalizedModule.rTensor_injective_of_rTensor_injective`: if `f ⊗ Q` is injective, so is
  `(S'⁻¹ f) ⊗ Q`.
* `LinearMap.rTensor_injective_iff_extendScalarsOfIsLocalization`: for a map `f` of `S⁻¹A`-modules,
  `f ⊗_A Q` is injective if and only if `f ⊗_{S⁻¹A} S⁻¹Q` is.
* `IsLocalizedModule.rTensor_injective_of_rTensor_injective_and_iff_extendScalars`: both statements.

## References

* [Stacks Project, Tag 05CM](https://stacks.math.columbia.edu/tag/05CM)
-/

@[expose] public section

namespace DCAG.Localization.UniversalInjectivity

open TensorProduct

/-- If `S` acts invertibly on `P`, then a localization map `P → S⁻¹P` is bijective. -/
@[ega "0 6.3.1" "more general"]
private lemma bijective_of_isLocalizedModule_id_left {R : Type*} [CommSemiring R] (S : Submonoid R)
    {P P' : Type*} [AddCommMonoid P] [Module R P] [AddCommMonoid P'] [Module R P']
    (l : P →ₗ[R] P') [IsLocalizedModule S l]
    [IsLocalizedModule S (LinearMap.id : P →ₗ[R] P)] : Function.Bijective l := by
  have h : ⇑(IsLocalizedModule.linearEquiv S (LinearMap.id : P →ₗ[R] P) l) = ⇑l :=
    funext (IsLocalizedModule.linearEquiv_apply S _ l)
  exact h ▸ (IsLocalizedModule.linearEquiv S (LinearMap.id : P →ₗ[R] P) l).bijective

/-- For an `S⁻¹A`-module `N` the map `N ⊗[A] Q → N ⊗[A] S⁻¹Q` is bijective. -/
private lemma bijective_lTensor_of_isLocalizedModule {A : Type*} [CommRing A] (S : Submonoid A)
    (Aₛ : Type*) [CommRing Aₛ] [Algebra A Aₛ] [IsLocalization S Aₛ] (N : Type*)
    [AddCommGroup N] [Module A N] [Module Aₛ N] [IsScalarTower A Aₛ N] {Q Qₛ : Type*}
    [AddCommGroup Q] [Module A Q] [AddCommGroup Qₛ] [Module A Qₛ]
    (q : Q →ₗ[A] Qₛ) [IsLocalizedModule S q] : Function.Bijective (q.lTensor N) :=
  have := isLocalizedModule_id S N Aₛ
  have := isLocalizedModule_id S (N ⊗[A] Q) Aₛ
  bijective_of_isLocalizedModule_id_left S (TensorProduct.map .id q)

/-- Let `r ∘ u = v ∘ l` with `l` bijective and `r` injective. Then `u` is injective if and only if
`v` is. -/
private lemma injective_iff_injective_of_comm {α β γ δ : Type*} {u : α → γ} {v : β → δ}
    {l : α → β} {r : γ → δ} (hl : Function.Bijective l) (hr : Function.Injective r)
    (hcomm : ∀ a, r (u a) = v (l a)) : Function.Injective u ↔ Function.Injective v := by
  have h : r ∘ u = v ∘ l := funext hcomm
  rw [← hr.of_comp_iff u, h]
  exact ⟨fun hv ↦ hv.of_comp_right hl.surjective, (·.comp hl.injective)⟩

/-- If `fₛ` is the localization of `f` at `S'`, then `fₛ ⊗ Q` is the localization of `f ⊗ Q` at
`S'`. -/
private lemma map_rTensor {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (S' : Submonoid B) {M M' N N' Q : Type*}
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    [AddCommGroup M'] [Module A M'] [Module B M'] [IsScalarTower A B M']
    [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
    [AddCommGroup N'] [Module A N'] [Module B N'] [IsScalarTower A B N']
    [AddCommGroup Q] [Module A Q]
    (g : M →ₗ[B] N) (g' : M' →ₗ[B] N') [IsLocalizedModule S' g] [IsLocalizedModule S' g']
    (f : M →ₗ[B] M') (fₛ : N →ₗ[B] N') (hf : fₛ ∘ₗ g = g' ∘ₗ f) :
    IsLocalizedModule.map S' (AlgebraTensorModule.rTensor A Q g)
        (AlgebraTensorModule.rTensor A Q g') (AlgebraTensorModule.rTensor A Q f) =
      AlgebraTensorModule.rTensor A Q fₛ := by
  refine IsLocalizedModule.linearMap_ext S' (AlgebraTensorModule.rTensor A Q g)
    (AlgebraTensorModule.rTensor A Q g') ?_
  rw [IsLocalizedModule.map_comp, ← AlgebraTensorModule.rTensor_comp,
    ← AlgebraTensorModule.rTensor_comp, hf]

/-- **Stacks 05CM (1).** Let `fₛ` be the localization at a submonoid `S'` of `B` of a map `f` of
`B`-modules. If `f ⊗ Q` is injective for an `A`-module `Q`, then so is `fₛ ⊗ Q`. -/
@[stacks 05CM "(1)"]
theorem _root_.IsLocalizedModule.rTensor_injective_of_rTensor_injective
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (S' : Submonoid B)
    {M M' N N' : Type*}
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    [AddCommGroup M'] [Module A M'] [Module B M'] [IsScalarTower A B M']
    [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
    [AddCommGroup N'] [Module A N'] [Module B N'] [IsScalarTower A B N']
    (g : M →ₗ[B] N) (g' : M' →ₗ[B] N') [IsLocalizedModule S' g] [IsLocalizedModule S' g']
    (f : M →ₗ[B] M') (fₛ : N →ₗ[B] N') (hf : fₛ ∘ₗ g = g' ∘ₗ f) (Q : Type*) [AddCommGroup Q]
    [Module A Q] (h : Function.Injective ((f.restrictScalars A).rTensor Q)) :
    Function.Injective ((fₛ.restrictScalars A).rTensor Q) := by
  have := IsLocalizedModule.map_injective S' (AlgebraTensorModule.rTensor A Q g)
    (AlgebraTensorModule.rTensor A Q g') (AlgebraTensorModule.rTensor A Q f) h
  rwa [map_rTensor S' g g' f fₛ hf] at this

/-- **Stacks 05CM (2).** Let `fₛ : N → N'` be a map of `A`-modules between `S⁻¹A`-modules. For an
`A`-module `Q` the map `fₛ ⊗_A Q` is injective if and only if `fₛ ⊗_{S⁻¹A} S⁻¹Q` is. -/
@[stacks 05CM "(2)"]
theorem _root_.LinearMap.rTensor_injective_iff_extendScalarsOfIsLocalization
    {A : Type*} [CommRing A] (S : Submonoid A) (Aₛ : Type*) [CommRing Aₛ] [Algebra A Aₛ]
    [IsLocalization S Aₛ] {N N' Q Qₛ : Type*}
    [AddCommGroup N] [Module A N] [Module Aₛ N] [IsScalarTower A Aₛ N]
    [AddCommGroup N'] [Module A N'] [Module Aₛ N'] [IsScalarTower A Aₛ N']
    [AddCommGroup Q] [Module A Q] [AddCommGroup Qₛ] [Module A Qₛ] [Module Aₛ Qₛ]
    [IsScalarTower A Aₛ Qₛ] (q : Q →ₗ[A] Qₛ) [IsLocalizedModule S q] (fₛ : N →ₗ[A] N') :
    Function.Injective (fₛ.rTensor Q) ↔
      Function.Injective ((LinearMap.extendScalarsOfIsLocalization S Aₛ fₛ).rTensor Qₛ) := by
  have sq₁ : q.lTensor N' ∘ₗ fₛ.rTensor Q = fₛ.rTensor Qₛ ∘ₗ q.lTensor N :=
    (LinearMap.lTensor_comp_rTensor _ _ _).trans (LinearMap.rTensor_comp_lTensor _ _ _).symm
  have sq₂ : (IsLocalization.moduleTensorEquiv S Aₛ N' Qₛ).toLinearMap ∘ₗ
      (LinearMap.extendScalarsOfIsLocalization S Aₛ fₛ).rTensor Qₛ =
      LinearMap.extendScalarsOfIsLocalization S Aₛ (fₛ.rTensor Qₛ) ∘ₗ
        (IsLocalization.moduleTensorEquiv S Aₛ N Qₛ).toLinearMap :=
    TensorProduct.ext' fun _ _ ↦ rfl
  exact (injective_iff_injective_of_comm (bijective_lTensor_of_isLocalizedModule S Aₛ N q)
      (bijective_lTensor_of_isLocalizedModule S Aₛ N' q).injective (LinearMap.congr_fun sq₁)).trans
    (injective_iff_injective_of_comm (IsLocalization.moduleTensorEquiv S Aₛ N Qₛ).bijective
      (IsLocalization.moduleTensorEquiv S Aₛ N' Qₛ).injective (LinearMap.congr_fun sq₂)).symm

/-- **Stacks 05CM.** Let `fₛ` be the localization at a submonoid `S'` of `B` of a map `f` of
`B`-modules, let `S` be a submonoid of `A` that acts invertibly on the source and the target of
`fₛ`, and let `Q` be an `A`-module.

1. If `f ⊗_A Q` is injective, so is `fₛ ⊗_A Q`.
2. The map `fₛ ⊗_A Q` is injective if and only if `fₛ ⊗_{S⁻¹A} S⁻¹Q` is. -/
@[stacks 05CM]
theorem _root_.IsLocalizedModule.rTensor_injective_of_rTensor_injective_and_iff_extendScalars
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (S : Submonoid A) (S' : Submonoid B)
    (Aₛ : Type*) [CommRing Aₛ] [Algebra A Aₛ] [IsLocalization S Aₛ] {M M' N N' Q Qₛ : Type*}
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    [AddCommGroup M'] [Module A M'] [Module B M'] [IsScalarTower A B M']
    [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
    [Module Aₛ N] [IsScalarTower A Aₛ N]
    [AddCommGroup N'] [Module A N'] [Module B N'] [IsScalarTower A B N']
    [Module Aₛ N'] [IsScalarTower A Aₛ N']
    [AddCommGroup Q] [Module A Q] [AddCommGroup Qₛ] [Module A Qₛ] [Module Aₛ Qₛ]
    [IsScalarTower A Aₛ Qₛ] (g : M →ₗ[B] N) (g' : M' →ₗ[B] N') [IsLocalizedModule S' g]
    [IsLocalizedModule S' g'] (q : Q →ₗ[A] Qₛ) [IsLocalizedModule S q] (f : M →ₗ[B] M')
    (fₛ : N →ₗ[B] N') (hf : fₛ ∘ₗ g = g' ∘ₗ f) :
    (Function.Injective ((f.restrictScalars A).rTensor Q) →
        Function.Injective ((fₛ.restrictScalars A).rTensor Q)) ∧
      (Function.Injective ((fₛ.restrictScalars A).rTensor Q) ↔
        Function.Injective ((LinearMap.extendScalarsOfIsLocalization S Aₛ
          (fₛ.restrictScalars A)).rTensor Qₛ)) :=
  ⟨IsLocalizedModule.rTensor_injective_of_rTensor_injective S' g g' f fₛ hf Q,
    LinearMap.rTensor_injective_iff_extendScalarsOfIsLocalization S Aₛ q (fₛ.restrictScalars A)⟩

end DCAG.Localization.UniversalInjectivity
