/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FormalFunctionsGeometricStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentModules
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.LocallyNoetherianFiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosed
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSectionsKernel
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleHigherPushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.CommutativeAlgebra.AdicCompletion.IntertwinedFiltration
public import Preliminaries.ModulesOnSites.Sheaf.ModuleStalkFunctor
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeBridge
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend

/-!
# Limits of towers, and stalks of higher direct images

## References

* [Stacks Project, Tag 08AZ](https://stacks.math.columbia.edu/tag/08AZ)
* [Stacks Project, Tag 08B1](https://stacks.math.columbia.edu/tag/08B1)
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

/-- The maps `ρ n : M ⟶ Q n` to a tower of modules induce an isomorphism of the `I`-adic completion
of `M` with the limit of the tower. -/
def CompletionIsoLimitOfQuotients (I : Ideal A) (M : Type*) [AddCommGroup M] [Module A M]
    (Q : ℕ → Type*) [∀ n, AddCommGroup (Q n)] [∀ n, Module A (Q n)]
    (U : ∀ m n : ℕ, m ≤ n → Q n →ₗ[A] Q m) (ρ : ∀ n, M →ₗ[A] Q n) : Prop :=
  ∃ e : AdicCompletion I M ≃ₗ[A] towerLimit Q U,
    ∀ (n : ℕ) (x : M), towerLimit.proj n (e (AdicCompletion.of I M x)) = ρ n x

/-- An isomorphism of towers induces an isomorphism of their limits. -/
def towerLimitCongr (Q : ℕ → Type*) [∀ n, AddCommGroup (Q n)] [∀ n, Module A (Q n)]
    (P : ℕ → Type*) [∀ n, AddCommGroup (P n)] [∀ n, Module A (P n)]
    (U : ∀ m n : ℕ, m ≤ n → Q n →ₗ[A] Q m) (T : ∀ m n : ℕ, m ≤ n → P n →ₗ[A] P m)
    (e : ∀ n, Q n ≃ₗ[A] P n)
    (he : ∀ (m n : ℕ) (h : m ≤ n) (x : Q n), T m n h (e n x) = e m (U m n h x)) :
    towerLimit Q U ≃ₗ[A] towerLimit P T where
  toFun x := ⟨fun n ↦ e n ((x : ∀ k, Q k) n), by
    intro m n h
    rw [he m n h, towerLimit_compat x m n h]⟩
  map_add' _ _ := Subtype.ext (funext fun n ↦ map_add (e n) _ _)
  map_smul' _ _ := Subtype.ext (funext fun n ↦ map_smul (e n) _ _)
  invFun x := ⟨fun n ↦ (e n).symm ((x : ∀ k, P k) n), by
    intro m n h
    refine (e m).injective ?_
    rw [← he m n h, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      towerLimit_compat x m n h]⟩
  left_inv x := Subtype.ext (funext fun n ↦ (e n).symm_apply_apply _)
  right_inv x := Subtype.ext (funext fun n ↦ (e n).apply_symm_apply _)

/-- The isomorphism `towerLimitCongr` is `e n` on the `n`-th component. -/
@[simp]
theorem towerLimitCongr_proj (Q : ℕ → Type*) [∀ n, AddCommGroup (Q n)] [∀ n, Module A (Q n)]
    (P : ℕ → Type*) [∀ n, AddCommGroup (P n)] [∀ n, Module A (P n)]
    (U : ∀ m n : ℕ, m ≤ n → Q n →ₗ[A] Q m) (T : ∀ m n : ℕ, m ≤ n → P n →ₗ[A] P m)
    (e : ∀ n, Q n ≃ₗ[A] P n)
    (he : ∀ (m n : ℕ) (h : m ≤ n) (x : Q n), T m n h (e n x) = e m (U m n h x))
    (n : ℕ) (x : towerLimit Q U) :
    towerLimit.proj n (towerLimitCongr Q P U T e he x) = e n (towerLimit.proj n x) :=
  rfl

/-- The property `CompletionIsoLimitOfQuotients` passes along an isomorphism of towers. -/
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
  refine ⟨g.trans (towerLimitCongr Q P U T e he), fun n x ↦ ?_⟩
  rw [LinearEquiv.trans_apply, towerLimitCongr_proj, hg n x, hπ n x]

end DCAG.AdicTowerComparison

namespace AlgebraicGeometry.Space

open DCAG.AdicTowerComparison DCAG.IntertwinedFiltration

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The stalk of a higher direct image at a geometric point -/

/-- The higher direct image `R ᵖ f_* ℱ`. -/
noncomputable def moduleHigherPushforward {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (F : Modules.{u, u} B S hS X.obj X.property) (p : ℕ) :
    Modules.{u, u} B S hS Y.obj Y.property :=
  have := hasInjectiveResolutions_modules B S hS X.obj X.property
  ((modulePushforward B S hS f).rightDerived p).obj F

/-- The stalk of `R ᵖ f_* ℱ` at a geometric point `ȳ`, as a module over `𝒪_{Y, ȳ}`. -/
noncomputable def moduleHigherPushforwardGeometricStalk {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (F : Modules.{u, u} B S hS X.obj X.property) (p : ℕ)
    (y : GeometricPoint B S hS Y.obj) :
    ModuleCat (etaleLocalRing B S hS Y.obj y) :=
  geometricModuleStalk B S hS Y y (moduleHigherPushforward B S hS f F p)

end AlgebraicGeometry.Space
