/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GrothendieckExistence/HomBijection/FormalFunctionsAdicLimitUnconditional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.GrothendieckExistence.HomBijection.CohomologyAdicUniformBoundsSpace
public import Preliminaries.CommutativeAlgebra.AdicCompletion.IntertwinedFiltration

/-!
# The theorem on formal functions over an affine base

Let `X` be proper over an affine scheme with Noetherian ring `A`, `I ⊆ A` an ideal and `F` a
coherent module. The `I`-adic completion of `Hᵖ(X, F)` is `lim_n Hᵖ(X, F / Iⁿ F)`.

## References

* [Stacks Project, Tag 08AZ](https://stacks.math.columbia.edu/tag/08AZ)
* [Stacks Project, Tag 08B0](https://stacks.math.columbia.edu/tag/08B0)
-/

@[expose] public noncomputable section

open CategoryTheory DCAG.IntertwinedFiltration
open DCAG.Cohomology.SiteModules
open scoped IsMulCommutative

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] hasInjectiveResolutions_modules

section Tower

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : AlgebraicSpaces B S hS} {A : Type u} [CommRing A]
  (φ : A →+* ↥(GlobalSectionRing
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))))
  (F : Modules.{u, u} B S hS X.1 X.2) (I : Ideal A) (p : ℕ)

/-- The limit `lim_n Hᵖ(X, F / Iⁿ F)`. -/
abbrev cohomologyIdealQuotientLimit :=
  towerLimit (fun n ↦ cohomologyIdealQuotient φ F I p n)
    (fun _ _ h ↦ cohomologyIdealQuotientTr φ F I p h)

/-- The submodule `Iⁿ Hᵖ(X, F)` lies in the kernel of `Hᵖ(X, F) ⟶ Hᵖ(X, F / Iⁿ F)`. -/
theorem pow_smul_top_le_ker_cohomologyIdealQuotientProj (n : ℕ) :
    I ^ n • (⊤ : Submodule A (cohomologyRes φ p F)) ≤
      LinearMap.ker (cohomologyIdealQuotientProj φ F I p n) := by
  refine Submodule.smul_le.2 fun a ha x _ ↦ ?_
  rw [LinearMap.mem_ker, map_smul]
  exact (Submodule.eq_bot_iff _).1 (pow_smul_top_cohomologyIdealQuotient φ F I p n) _
    (Submodule.smul_mem_smul ha Submodule.mem_top)

end Tower

section OverAffine

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {V : BigFppfOver B S hS}
  [IsAffine ((BigFppfOver.toScheme B S hS).obj V)] {A : Type u} [CommRing A] [IsNoetherianRing A]
  (α : A ≃+* Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)) {X : AlgebraicSpaces B S hS}
  (f : X ⟶ schemeSpace V) (hf : IsProper B S hS f.hom)
  (φ : A →+* ↥(GlobalSectionRing
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))))
  (hφ : ∀ a, φ a = pullbackToGlobalFunctions B S hS X V f (α a))
  (F : Modules.{u, u} B S hS X.1 X.2) [IsCoherent B S hS X.1 X.2 F] (I : Ideal A) (p : ℕ)

/-- A constant `c₁` with `ker (Hᵖ(X, F) ⟶ Hᵖ(X, F / Iⁿ F)) ⊆ Iⁿ⁻ᶜ¹ Hᵖ(X, F)` for all `n ≥ c₁`. -/
def formalFunctionsShiftOfIsAffine : ℕ :=
  (exists_ker_cohomologyIdealQuotientProj_le_of_isAffine α f hf φ hφ F I p).choose

/-- Let `X` be proper over an affine scheme with Noetherian ring `A` and `F` coherent. The
completion of `Hᵖ(X, F)` is isomorphic to `lim_n Hᵖ(X, F / Iⁿ F)`. -/
def formalFunctionsEquivOfIsAffine :
    AdicCompletion I (cohomologyRes φ p F) ≃ₗ[A] cohomologyIdealQuotientLimit φ F I p :=
  adicCompletionEquivTowerLimitOfEventualRange _ _ (cohomologyIdealQuotientProj φ F I p) I
    (formalFunctionsShiftOfIsAffine α f hf φ hφ F I p)
    (fun _ _ h ↦ cohomologyIdealQuotientTr_comp_proj _ F I p h)
    (pow_smul_top_le_ker_cohomologyIdealQuotientProj _ F I p)
    (exists_ker_cohomologyIdealQuotientProj_le_of_isAffine α f hf φ hφ F I p).choose_spec
    (fun n ↦ exists_range_cohomologyIdealQuotientTr_eq_of_isAffine α f hf φ hφ F I p n)

end OverAffine

end AlgebraicGeometry.Space
