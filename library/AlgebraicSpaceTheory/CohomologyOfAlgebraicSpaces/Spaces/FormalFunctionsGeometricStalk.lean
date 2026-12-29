/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FormalFunctionsGeometricStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentModules
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosed
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleHigherPushforwardEtaleBaseChange
public import Preliminaries.CommutativeAlgebra.AdicCompletion.IntertwinedFiltrationEventualRange
public import Preliminaries.Tags.StacksAttribute

/-!
# Towers of quotients, and the stalk of a higher direct image at a geometric point

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S`, let `ℱ` be an
`𝒪_X`-module and let `ȳ` be a geometric point of `Y`.  Write `A = 𝒪_{Y, ȳ}` for the étale
local ring at `ȳ` and `𝔪 = 𝔪_ȳ` for its maximal ideal.  This file sets up the vocabulary in which
the theorem on formal functions at a geometric point, [Stacks, Tag 08B1], is stated: the stalk
`M = (R ᵖ f_* ℱ)_ȳ` of a higher direct image, and the property
`DCAG.AdicTowerComparison.CompletionIsoLimitOfQuotients` of a tower `P` of `A`-modules with
maps `π n : M ⟶ P n`, that the `π n` assemble into an isomorphism `M ^∧_𝔪 ≅ lim_n P n` — the
shape of the conclusion of [Stacks, Tag 08AZ].

[Stacks, Tag 08B1] itself is
`AlgebraicGeometry.Space.completionIsoLimitOfQuotientsOverCompletion_geometricStalk`, in
`CohomologyOfAlgebraicSpaces/Spaces/FormalFunctionsGeometricStalkLimit.lean`, where the
infinitesimal neighbourhoods `X_n = Spec (A/𝔪 ⁿ) ×_Y X` are constructed and the isomorphism is
proved, linear over `A ^∧`, from [Stacks, Tag 08AZ]
(`AlgebraicGeometry.Space.C1573.formalFunctionsEquivOfIsAffine`).

## Main definitions

* `DCAG.AdicTowerComparison.CompletionIsoLimitOfQuotients` — the shape of the conclusion of
  [Stacks, Tag 08AZ]: the maps `ρ n : M ⟶ Q n` assemble into an isomorphism `M ^∧_I ≅ lim_n Q n`.
* `AlgebraicGeometry.Space.moduleHigherPushforward` — `R ᵖ f_* ℱ`, the `p`-th higher direct
  image of an `𝒪_X`-module along a morphism of algebraic spaces.
* `AlgebraicGeometry.Space.moduleHigherPushforwardGeometricStalk` — its stalk `(R ᵖ f_* ℱ)_ȳ`
  at a geometric point, as a module over the étale local ring there.

## Main results

* `DCAG.AdicTowerComparison.towerLimitCongr` — an isomorphism of towers induces an
  isomorphism of their limits.
* `DCAG.AdicTowerComparison.CompletionIsoLimitOfQuotients.of_towerIso` — the property
  transports along an isomorphism of towers compatible with the projections.

## References

* [Stacks Project, Tag 08B1](https://stacks.math.columbia.edu/tag/08B1)
* [Stacks Project, Tag 08AY](https://stacks.math.columbia.edu/tag/08AY)
* [Stacks Project, Tag 08AZ](https://stacks.math.columbia.edu/tag/08AZ)
* [Stacks Project, Tag 08AH](https://stacks.math.columbia.edu/tag/08AH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 5000] CategoryTheory.IsGrothendieckAbelian.enoughInjectives

universe u

/-! ### Towers of quotients and adic completions -/

namespace DCAG.AdicTowerComparison

open DCAG.IntertwinedFiltration

variable {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M] [Module A M]

/-- **The shape of the conclusion of [Stacks, Tag 08AZ], and of [Stacks, Tag 08B1].**

For an `A`-module `M`, an ideal `I ⊆ A`, a tower `Q` of `A`-modules with transition maps `U` and
compatible maps `ρ n : M ⟶ Q n`, this says that the `ρ n` assemble into an isomorphism
`M ^∧_I ≅ lim_n Q n`: there is an isomorphism of `A`-modules whose `n`-th component carries the
image of `x ∈ M` in the completion to `ρ n x`.

The source phrases this as "the system of maps `M/I ⁿ M ⟶ Q n` define an isomorphism of
limits"; since each `M/I ⁿ M ⟶ Q n` is induced by `ρ n`, that is the condition stated here.
Neither the homeomorphism for the limit topologies nor `A ^∧`-linearity is part of this
property. -/
def CompletionIsoLimitOfQuotients (I : Ideal A) (M : Type*) [AddCommGroup M] [Module A M]
    (Q : ℕ → Type*) [∀ n, AddCommGroup (Q n)] [∀ n, Module A (Q n)]
    (U : ∀ m n : ℕ, m ≤ n → Q n →ₗ[A] Q m) (ρ : ∀ n, M →ₗ[A] Q n) : Prop :=
  ∃ e : AdicCompletion I M ≃ₗ[A] towerLimit Q U,
    ∀ (n : ℕ) (x : M), towerLimit.proj n (e (AdicCompletion.of I M x)) = ρ n x

/-- **An isomorphism of towers induces an isomorphism of their limits.**

If `e n : Q n ≅ P n` are isomorphisms of `A`-modules commuting with the transition maps of the
two towers, then the limits of the towers are isomorphic, by applying `e` componentwise. -/
def towerLimitCongr (Q : ℕ → Type*) [∀ n, AddCommGroup (Q n)] [∀ n, Module A (Q n)]
    (P : ℕ → Type*) [∀ n, AddCommGroup (P n)] [∀ n, Module A (P n)]
    (U : ∀ m n : ℕ, m ≤ n → Q n →ₗ[A] Q m) (T : ∀ m n : ℕ, m ≤ n → P n →ₗ[A] P m)
    (e : ∀ n, Q n ≃ₗ[A] P n)
    (he : ∀ (m n : ℕ) (h : m ≤ n) (x : Q n), T m n h (e n x) = e m (U m n h x)) :
    towerLimit Q U ≃ₗ[A] towerLimit P T where
  toFun x := ⟨fun n => e n ((x : ∀ k, Q k) n), by
    intro m n h
    rw [he m n h, towerLimit_compat x m n h]⟩
  map_add' _ _ := Subtype.ext (funext fun n => map_add (e n) _ _)
  map_smul' _ _ := Subtype.ext (funext fun n => map_smul (e n) _ _)
  invFun x := ⟨fun n => (e n).symm ((x : ∀ k, P k) n), by
    intro m n h
    refine (e m).injective ?_
    rw [← he m n h, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      towerLimit_compat x m n h]⟩
  left_inv x := Subtype.ext (funext fun n => (e n).symm_apply_apply _)
  right_inv x := Subtype.ext (funext fun n => (e n).apply_symm_apply _)

@[simp]
theorem towerLimitCongr_proj (Q : ℕ → Type*) [∀ n, AddCommGroup (Q n)] [∀ n, Module A (Q n)]
    (P : ℕ → Type*) [∀ n, AddCommGroup (P n)] [∀ n, Module A (P n)]
    (U : ∀ m n : ℕ, m ≤ n → Q n →ₗ[A] Q m) (T : ∀ m n : ℕ, m ≤ n → P n →ₗ[A] P m)
    (e : ∀ n, Q n ≃ₗ[A] P n)
    (he : ∀ (m n : ℕ) (h : m ≤ n) (x : Q n), T m n h (e n x) = e m (U m n h x))
    (n : ℕ) (x : towerLimit Q U) :
    towerLimit.proj n (towerLimitCongr Q P U T e he x) = e n (towerLimit.proj n x) :=
  rfl

/-- **The conclusion of [Stacks, Tag 08AZ] transports along an isomorphism of towers.**

If the maps `ρ n : M ⟶ Q n` assemble into an isomorphism `M ^∧_I ≅ lim_n Q n`, and `e n` is an
isomorphism of towers `Q ≅ P` carrying `ρ n` to `π n`, then the `π n` assemble into an
isomorphism `M ^∧_I ≅ lim_n P n`.

This is the step by which [Stacks, Tag 08B1] is deduced from [Stacks, Tag 08AZ]: there `Q n` is
the cohomology of the adic quotient on the base change over the local ring and `P n` is the
cohomology on the infinitesimal neighbourhood, and `e` is the identification of the two. -/
theorem CompletionIsoLimitOfQuotients.of_towerIso {I : Ideal A}
    {Q : ℕ → Type*} [∀ n, AddCommGroup (Q n)] [∀ n, Module A (Q n)]
    {P : ℕ → Type*} [∀ n, AddCommGroup (P n)] [∀ n, Module A (P n)]
    {U : ∀ m n : ℕ, m ≤ n → Q n →ₗ[A] Q m} {T : ∀ m n : ℕ, m ≤ n → P n →ₗ[A] P m}
    {ρ : ∀ n, M →ₗ[A] Q n} {π : ∀ n, M →ₗ[A] P n}
    (h : CompletionIsoLimitOfQuotients I M Q U ρ) (e : ∀ n, Q n ≃ₗ[A] P n)
    (he : ∀ (m n : ℕ) (h : m ≤ n) (x : Q n), T m n h (e n x) = e m (U m n h x))
    (hπ : ∀ (n : ℕ) (x : M), π n x = e n (ρ n x)) :
    CompletionIsoLimitOfQuotients I M P T π := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g.trans (towerLimitCongr Q P U T e he), fun n x => ?_⟩
  rw [LinearEquiv.trans_apply, towerLimitCongr_proj, hg n x, hπ n x]

end DCAG.AdicTowerComparison

namespace AlgebraicGeometry.Space

open DCAG.AdicTowerComparison DCAG.IntertwinedFiltration

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The stalk of a higher direct image at a geometric point -/

/-- The `p`-th higher direct image `R ᵖ f_* ℱ` of an `𝒪_X`-module along a morphism of algebraic
spaces, the `p`-th right derived functor of the direct image `f_*` of [Stacks, Tag 03LU].

The injective resolutions used to form it are those of
`AlgebraicGeometry.Space.hasInjectiveResolutions_modules`; the object produced does not depend
on them, so the instance is introduced by `have`. -/
noncomputable def moduleHigherPushforward {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (F : Modules.{u, u} B S hS X.obj X.property) (p : ℕ) :
    Modules.{u, u} B S hS Y.obj Y.property :=
  have := hasInjectiveResolutions_modules B S hS X.obj X.property
  ((modulePushforward B S hS f).rightDerived p).obj F

/-- The stalk `(R ᵖ f_* ℱ)_ȳ` of a higher direct image at a geometric point of the target, as a
module over the étale local ring `𝒪_{Y, ȳ}` of [Stacks, Tag 04KG]. -/
noncomputable def moduleHigherPushforwardGeometricStalk {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (F : Modules.{u, u} B S hS X.obj X.property) (p : ℕ)
    (y : GeometricPoint B S hS Y.obj) :
    ModuleCat (etaleLocalRing B S hS Y.obj y) :=
  geometricModuleStalk B S hS Y y (moduleHigherPushforward B S hS f F p)

end AlgebraicGeometry.Space

end
