/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GrothendieckExistence/HomBijection/FormalFunctionsAdicLimitUnconditional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.GrothendieckExistence.HomBijection.CohomologyAdicUniformBoundsSpace
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentModules
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.FormalAlgebraization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosed
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Basic
public import Preliminaries.CommutativeAlgebra.AdicCompletion.IntertwinedFiltrationEventualRange
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The theorem on formal functions for algebraic spaces

In Situation 08AV — a Noetherian ring `A` with an ideal `I`, a proper morphism
`f : X ⟶ Spec A` of algebraic spaces and a coherent `𝒪_X`-module `F` — fix `p ≥ 0` and write
`M = Hᵖ(X, F)` and `Mₙ = Hᵖ(X, F / Iⁿ F)`.  [Stacks, Tag 08AZ] says that the maps
`M / Iⁿ M ⟶ Mₙ` define an isomorphism `M^∧ ⟶ lim Mₙ` from the `I`-adic completion of `M`, and
that it is a homeomorphism for the limit topologies.  [Stacks, Tag 08B0] says that when `A` is
moreover `I`-adically complete, `M` itself is `lim Mₙ`.

## Main definitions

* `AlgebraicGeometry.Space.C1573.cohomologyIdealQuotientLimit`: the limit `lim_n Hᵖ(X, F / Iⁿ F)`.

## Main results

* `AlgebraicGeometry.Space.C1573.formalFunctionsEquivOfIsAffine` and
  `AlgebraicGeometry.Space.C1573.formalFunctionsEquivOfIsAffine_apply`: the isomorphism of
  [Stacks, Tag 08AZ] for a proper morphism to an affine object of the site over an arbitrary
  base scheme, whose functions are identified with the Noetherian ring `A`.

## Implementation notes

The limit topologies are the topologies induced from the products of the discrete topologies
of the terms of the two towers
(`DCAG.IntertwinedFiltration.C1573.adicCompletionLimitTopology` and
`DCAG.IntertwinedFiltration.C1573.towerLimitTopology`).

## References

* [Stacks Project, Tag 08AZ](https://stacks.math.columbia.edu/tag/08AZ)
* [Stacks Project, Tag 08B0](https://stacks.math.columbia.edu/tag/08B0)
* [Stacks Project, Tag 08AY](https://stacks.math.columbia.edu/tag/08AY)
* [Stacks Project, Tag 08AV](https://stacks.math.columbia.edu/tag/08AV)
* [Stacks Project, Tag 02OC](https://stacks.math.columbia.edu/tag/02OC)
-/

@[expose] public noncomputable section

open CategoryTheory DCAG.IntertwinedFiltration
open DCAG.Cohomology.SiteModules
open scoped IsMulCommutative

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

universe u

namespace AlgebraicGeometry.Space.C1573

attribute [local instance] hasInjectiveResolutions_modules

section Tower

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : AlgebraicSpaces B S hS} {A : Type u} [CommRing A]
  (φ : A →+* ↥(GlobalSectionRing
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))))
  (F : Modules.{u, u} B S hS X.1 X.2) (I : Ideal A) (p : ℕ)

/-- The limit `lim_n Hᵖ(X, F / Iⁿ F)`. -/
abbrev cohomologyIdealQuotientLimit :=
  towerLimit (fun n => cohomologyIdealQuotient φ F I p n)
    (fun _ _ h => cohomologyIdealQuotientTr φ F I p h)

/-- `Iⁿ Hᵖ(X, F)` lies in the kernel of `Hᵖ(X, F) ⟶ Hᵖ(X, F / Iⁿ F)`, which is killed by `Iⁿ`. -/
theorem pow_smul_top_le_ker_cohomologyIdealQuotientProj (n : ℕ) :
    I ^ n • (⊤ : Submodule A (cohomologyRes φ p F)) ≤
      LinearMap.ker (cohomologyIdealQuotientProj φ F I p n) := by
  refine Submodule.smul_le.2 fun a ha x _ => ?_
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

/-- The shift `c₁` of clause (1) of Stacks 08AY, over an affine object of the site. -/
def formalFunctionsShiftOfIsAffine : ℕ :=
  (exists_ker_cohomologyIdealQuotientProj_le_of_isAffine α f hf φ hφ F I p).choose

/-- **Stacks 08AZ over an affine object of the site.**  Let `p : X ⟶ V` be a proper morphism of
algebraic spaces over `S` to an affine object `V` of the site whose functions are identified with
the Noetherian ring `A` by `α`, let `φ` be the resulting map from `A` to the functions on `X`,
`I ⊆ A` an ideal and `F` a coherent `𝒪_X`-module.  Then the maps
`Hᵖ(X, F) / Iⁿ Hᵖ(X, F) ⟶ Hᵖ(X, F / Iⁿ F)` define an isomorphism
`Hᵖ(X, F)^∧ ⟶ lim_n Hᵖ(X, F / Iⁿ F)`. -/
def formalFunctionsEquivOfIsAffine :
    AdicCompletion I (cohomologyRes φ p F) ≃ₗ[A] cohomologyIdealQuotientLimit φ F I p :=
  adicCompletionEquivTowerLimitOfEventualRange _ _ (cohomologyIdealQuotientProj φ F I p) I
    (formalFunctionsShiftOfIsAffine α f hf φ hφ F I p)
    (fun _ _ h => cohomologyIdealQuotientTr_comp_proj _ F I p h)
    (pow_smul_top_le_ker_cohomologyIdealQuotientProj _ F I p)
    (exists_ker_cohomologyIdealQuotientProj_le_of_isAffine α f hf φ hφ F I p).choose_spec
    (fun n => exists_range_cohomologyIdealQuotientTr_eq_of_isAffine α f hf φ hφ F I p n)

end OverAffine

end AlgebraicGeometry.Space.C1573

end
