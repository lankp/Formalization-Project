/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Module/Localization/UniversalInjectivity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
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

Let `A → B` be a ring map that sends the submonoid `S` of `A` into the submonoid `S'` of `B`, let
`f` be a map of `B`-modules and `Q` an `A`-module.

## Main results

* `IsLocalizedModule.rTensor_injective_of_rTensor_injective`: if `f ⊗ Q` is injective, so is its
  localization.
* `LinearMap.rTensor_injective_iff_extendScalarsOfIsLocalization`: for a localized map, injectivity
  after tensoring with `Q` over `A` and with `S⁻¹Q` over `S⁻¹A` agree.
* `IsLocalizedModule.rTensor_injective_of_rTensor_injective_and_iff_extendScalars`: both statements
  together.

## References

* [Stacks Project, Tag 05CM](https://stacks.math.columbia.edu/tag/05CM)
-/

@[expose] public section

@[expose] public section

namespace DCAG.Localization.UniversalInjectivity

open TensorProduct

/-- A localization map at `S` whose source is already `S`-local is bijective: if
`l : P →ₗ[R] P'` exhibits `P'` as the localization of `P` at `S`, and the identity of `P` does the
same, then `l` is bijective.

This is the source's "if `N` is an `S⁻¹A`-module then `S⁻¹N = N`". -/
@[ega "0 6.3.1" "more general"]
private lemma bijective_of_isLocalizedModule_id_left {R : Type*} [CommSemiring R] (S : Submonoid R)
    {P P' : Type*} [AddCommMonoid P] [Module R P] [AddCommMonoid P'] [Module R P']
    (l : P →ₗ[R] P') [IsLocalizedModule S l]
    [IsLocalizedModule S (LinearMap.id : P →ₗ[R] P)] : Function.Bijective l := by
  have h : ⇑(IsLocalizedModule.linearEquiv S (LinearMap.id : P →ₗ[R] P) l) = ⇑l :=
    funext (IsLocalizedModule.linearEquiv_apply S _ l)
  exact h ▸ (IsLocalizedModule.linearEquiv S (LinearMap.id : P →ₗ[R] P) l).bijective

/-- Tensoring an `S⁻¹A`-module with a localization map at `S` gives a bijection: if `N` is an
`S⁻¹A`-module and `q : Q →ₗ[A] Qₛ` exhibits `Qₛ` as the localization of `Q` at `S`, then
`id_N ⊗ q : N ⊗[A] Q → N ⊗[A] Qₛ` is bijective.

Indeed `id_N ⊗ q` is again a localization map at `S`, and its source `N ⊗[A] Q` is already
`S`-local because `N` is. This is the source's `N ⊗_A Q = N ⊗_A S⁻¹Q`. -/
private lemma bijective_lTensor_of_isLocalizedModule {A : Type*} [CommRing A] (S : Submonoid A)
    (Aₛ : Type*) [CommRing Aₛ] [Algebra A Aₛ] [IsLocalization S Aₛ] (N : Type*)
    [AddCommGroup N] [Module A N] [Module Aₛ N] [IsScalarTower A Aₛ N] {Q Qₛ : Type*}
    [AddCommGroup Q] [Module A Q] [AddCommGroup Qₛ] [Module A Qₛ]
    (q : Q →ₗ[A] Qₛ) [IsLocalizedModule S q] : Function.Bijective (q.lTensor N) :=
  have := isLocalizedModule_id S N Aₛ
  have := isLocalizedModule_id S (N ⊗[A] Q) Aₛ
  bijective_of_isLocalizedModule_id_left S (TensorProduct.map .id q)

/-- Injectivity transfers across a commuting square `r ∘ u = v ∘ l` whose left edge `l` is
bijective and whose right edge `r` is injective: `u` is injective if and only if `v` is. -/
private lemma injective_iff_injective_of_comm {α β γ δ : Type*} {u : α → γ} {v : β → δ}
    {l : α → β} {r : γ → δ} (hl : Function.Bijective l) (hr : Function.Injective r)
    (hcomm : ∀ a, r (u a) = v (l a)) : Function.Injective u ↔ Function.Injective v := by
  have h : r ∘ u = v ∘ l := funext hcomm
  rw [← hr.of_comp_iff u, h]
  exact ⟨fun hv => hv.of_comp_right hl.surjective, (·.comp hl.injective)⟩

/-- Tensoring by an `A`-module commutes with localization at `S'`: if `fₛ` is the localization of
`f` at `S'`, pinned by the square `fₛ ∘ₗ g = g' ∘ₗ f`, then `fₛ ⊗ id_Q` is the localization of
`f ⊗ id_Q` at `S'`.

This is the `f ⊗ id_Q` case of `IsLocalizedModule.map_lTensor`, which covers `id_M ⊗ f`. -/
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

/-- **Stacks 05CM, item (1).** If `f ⊗_A id_Q` is injective, then so is its localization
`fₛ ⊗_A id_Q` at a multiplicative subset `S' ⊆ B`.

Localization at `S'` is exact and `fₛ ⊗_A id_Q` is the localization of `f ⊗_A id_Q`. -/
private lemma rTensor_injective_of_rTensor_injective {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (S' : Submonoid B) {M M' N N' Q : Type*}
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    [AddCommGroup M'] [Module A M'] [Module B M'] [IsScalarTower A B M']
    [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
    [AddCommGroup N'] [Module A N'] [Module B N'] [IsScalarTower A B N']
    [AddCommGroup Q] [Module A Q]
    (g : M →ₗ[B] N) (g' : M' →ₗ[B] N') [IsLocalizedModule S' g] [IsLocalizedModule S' g']
    (f : M →ₗ[B] M') (fₛ : N →ₗ[B] N') (hf : fₛ ∘ₗ g = g' ∘ₗ f)
    (h : Function.Injective ((f.restrictScalars A).rTensor Q)) :
    Function.Injective ((fₛ.restrictScalars A).rTensor Q) := by
  have := IsLocalizedModule.map_injective S' (AlgebraTensorModule.rTensor A Q g)
    (AlgebraTensorModule.rTensor A Q g') (AlgebraTensorModule.rTensor A Q f) h
  rwa [map_rTensor S' g g' f fₛ hf] at this

/-- **Stacks 05CM, item (2).** For an `A`-linear map `fₛ` between two `S⁻¹A`-modules and an
`A`-module `Q` with localization `q : Q → Qₛ` at `S`, the map `fₛ ⊗_A id_Q` is injective if and
only if the `S⁻¹A`-linear avatar of `fₛ` is injective after `- ⊗_{S⁻¹A} Qₛ`. -/
private lemma rTensor_injective_iff_extendScalarsOfIsLocalization {A : Type*} [CommRing A]
    (S : Submonoid A) (Aₛ : Type*) [CommRing Aₛ] [Algebra A Aₛ] [IsLocalization S Aₛ]
    {N N' Q Qₛ : Type*}
    [AddCommGroup N] [Module A N] [Module Aₛ N] [IsScalarTower A Aₛ N]
    [AddCommGroup N'] [Module A N'] [Module Aₛ N'] [IsScalarTower A Aₛ N']
    [AddCommGroup Q] [Module A Q] [AddCommGroup Qₛ] [Module A Qₛ] [Module Aₛ Qₛ]
    [IsScalarTower A Aₛ Qₛ] (q : Q →ₗ[A] Qₛ) [IsLocalizedModule S q] (fₛ : N →ₗ[A] N') :
    Function.Injective (fₛ.rTensor Q) ↔
      Function.Injective ((LinearMap.extendScalarsOfIsLocalization S Aₛ fₛ).rTensor Qₛ) := by
  -- Localizing the test module: `id_N ⊗ q` is bijective and natural in `N`, both composites
  -- around its square being `fₛ ⊗ q`.
  have sq₁ : q.lTensor N' ∘ₗ fₛ.rTensor Q = fₛ.rTensor Qₛ ∘ₗ q.lTensor N :=
    (LinearMap.lTensor_comp_rTensor _ _ _).trans (LinearMap.rTensor_comp_lTensor _ _ _).symm
  have step₁ : Function.Injective (fₛ.rTensor Q) ↔ Function.Injective (fₛ.rTensor Qₛ) :=
    injective_iff_injective_of_comm (bijective_lTensor_of_isLocalizedModule S Aₛ N q)
      (bijective_lTensor_of_isLocalizedModule S Aₛ N' q).injective (LinearMap.congr_fun sq₁)
  -- Changing the base ring: `N ⊗[Aₛ] Qₛ = N ⊗[A] Qₛ`, naturally in `N`.
  have sq₂ : (IsLocalization.moduleTensorEquiv S Aₛ N' Qₛ).toLinearMap ∘ₗ
      (LinearMap.extendScalarsOfIsLocalization S Aₛ fₛ).rTensor Qₛ =
      LinearMap.extendScalarsOfIsLocalization S Aₛ (fₛ.rTensor Qₛ) ∘ₗ
        (IsLocalization.moduleTensorEquiv S Aₛ N Qₛ).toLinearMap :=
    TensorProduct.ext' fun _ _ => rfl
  have step₂ : Function.Injective ((LinearMap.extendScalarsOfIsLocalization S Aₛ fₛ).rTensor Qₛ) ↔
      Function.Injective (fₛ.rTensor Qₛ) :=
    injective_iff_injective_of_comm (IsLocalization.moduleTensorEquiv S Aₛ N Qₛ).bijective
      (IsLocalization.moduleTensorEquiv S Aₛ N' Qₛ).injective (LinearMap.congr_fun sq₂)
  exact step₁.trans step₂.symm

/-- **Stacks 05CM.** Let `A → B` be a ring map, let `S ⊆ A` and `S' ⊆ B` be multiplicative
subsets, let `f : M → M'` be a map of `B`-modules and let `fₛ : N → N'` be its localization at
`S'`, pinned by the square `fₛ ∘ₗ g = g' ∘ₗ f`. Let `Q` be an `A`-module with localization
`S⁻¹Q` at `S`. Then:

1. if `f ⊗ id_Q` is injective, so is `fₛ ⊗ id_Q`, both tensor products taken over `A`;
2. `fₛ ⊗_A id_Q` is injective if and only if `fₛ ⊗_{S⁻¹A} id_{S⁻¹Q}` is injective.

This is the source's own sentence, about one localized map. The two items are independent of each
other and each is stated separately, over its own data alone, as
`IsLocalizedModule.rTensor_injective_of_rTensor_injective` and
`LinearMap.rTensor_injective_iff_extendScalarsOfIsLocalization`; those are the forms to cite. -/
@[stacks 05CM "Items (1) and (2) together, for one test module `Q`; the source's form is the
closure over `Q`."]
public theorem _root_.IsLocalizedModule.rTensor_injective_of_rTensor_injective_and_iff_extendScalars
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
  ⟨rTensor_injective_of_rTensor_injective S' g g' f fₛ hf,
    rTensor_injective_iff_extendScalarsOfIsLocalization S Aₛ q (fₛ.restrictScalars A)⟩

end DCAG.Localization.UniversalInjectivity

end

@[expose] public section

/-- A ring is its own localization at the trivial submonoid. -/
private instance isLocalization_bot (A : Type*) [CommRing A] : IsLocalization (⊥ : Submonoid A) A :=
  IsLocalization.self bot_le

/-- Localizing at the trivial submonoid is the identity. -/
private instance isLocalizedModule_bot_id (A : Type*) [CommRing A] (P : Type*) [AddCommGroup P]
    [Module A P] : IsLocalizedModule (⊥ : Submonoid A) (LinearMap.id : P →ₗ[A] P) :=
  isLocalizedModule_id _ _ A

/-- **Stacks 05CM, item (1).** Let `A → B` be a ring map, let `S' ⊆ B` be a multiplicative subset,
let `f : M → M'` be a map of `B`-modules and let `fₛ : N → N'` be its localization at `S'`, pinned
by the square `fₛ ∘ₗ g = g' ∘ₗ f`. Let `Q` be an `A`-module. If `f ⊗ id_Q` is injective, so is
`fₛ ⊗ id_Q`, both tensor products taken over `A`.

Quantifying over `Q`: if `f` is universally injective as a map of `A`-modules, then so is its
localization at `S'`. Composed with
`LinearMap.rTensor_injective_iff_extendScalarsOfIsLocalization` this gives the universal
injectivity of the localization as a map of `S⁻¹A`-modules as well, for any `S ⊆ A` with
`φ(S) ⊆ S'`. -/
@[stacks 05CM "Item (1), for one test module `Q`; the source's form is the closure over `Q`."]
public theorem IsLocalizedModule.rTensor_injective_of_rTensor_injective
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (S' : Submonoid B)
    {M M' N N' : Type*}
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    [AddCommGroup M'] [Module A M'] [Module B M'] [IsScalarTower A B M']
    [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
    [AddCommGroup N'] [Module A N'] [Module B N'] [IsScalarTower A B N']
    (g : M →ₗ[B] N) (g' : M' →ₗ[B] N') [IsLocalizedModule S' g] [IsLocalizedModule S' g']
    (f : M →ₗ[B] M') (fₛ : N →ₗ[B] N') (hf : fₛ ∘ₗ g = g' ∘ₗ f) (Q : Type*) [AddCommGroup Q]
    [Module A Q] (h : Function.Injective ((f.restrictScalars A).rTensor Q)) :
    Function.Injective ((fₛ.restrictScalars A).rTensor Q) :=
  (IsLocalizedModule.rTensor_injective_of_rTensor_injective_and_iff_extendScalars
    ⊥ S' A g g' .id f fₛ hf).1 h

/-- **Stacks 05CM, item (2).** Let `S ⊆ A` be a multiplicative subset, let `fₛ : N → N'` be a map
of `A`-modules between two `S⁻¹A`-modules and let `Q` be an `A`-module with localization `S⁻¹Q` at
`S`. Then `fₛ ⊗_A id_Q` is injective if and only if `fₛ ⊗_{S⁻¹A} id_{S⁻¹Q}` is injective.

Quantifying over `Q`: for a map between `S⁻¹A`-modules — in particular between `(S')⁻¹B`-modules,
for a multiplicative `S' ⊆ B` with `φ(S) ⊆ S'`, which is the case the source states — universal
injectivity as a map of `A`-modules and universal injectivity as a map of `S⁻¹A`-modules are the
same condition. -/
@[stacks 05CM "Item (2), for one test module `Q` and one localization `S⁻¹Q` of it; stated for an
`A`-linear map between `S⁻¹A`-modules, of which the source's `B`-linear map between
`(S')⁻¹B`-modules is a case."]
public theorem LinearMap.rTensor_injective_iff_extendScalarsOfIsLocalization
    {A : Type*} [CommRing A] (S : Submonoid A) (Aₛ : Type*) [CommRing Aₛ] [Algebra A Aₛ]
    [IsLocalization S Aₛ] {N N' Q Qₛ : Type*}
    [AddCommGroup N] [Module A N] [Module Aₛ N] [IsScalarTower A Aₛ N]
    [AddCommGroup N'] [Module A N'] [Module Aₛ N'] [IsScalarTower A Aₛ N']
    [AddCommGroup Q] [Module A Q] [AddCommGroup Qₛ] [Module A Qₛ] [Module Aₛ Qₛ]
    [IsScalarTower A Aₛ Qₛ] (q : Q →ₗ[A] Qₛ) [IsLocalizedModule S q] (fₛ : N →ₗ[A] N') :
    Function.Injective (fₛ.rTensor Q) ↔
      Function.Injective ((LinearMap.extendScalarsOfIsLocalization S Aₛ fₛ).rTensor Qₛ) :=
  (IsLocalizedModule.rTensor_injective_of_rTensor_injective_and_iff_extendScalars
    S ⊥ Aₛ .id .id q fₛ fₛ rfl).2

end
