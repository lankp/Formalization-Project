/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/EffectiveCartierAdjunctionModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.EffectiveCartierDerivedSheafHomTensor
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportDerived
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingProjectionFormulaStalks
public import Preliminaries.CohomologyOnSites.DerivedTensor.DegreeZeroTensorProduct
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.SheavesOfModules.Bridge.SchemeBridge

/-!
# The adjunction formula for a module on an effective Cartier divisor

Let `i : D ⟶ X` be the closed immersion of an effective Cartier divisor with normal sheaf `𝒩 = i^*
𝒪_X(D)`.  For every `𝒪_X`-module `M`, `H¹(R𝓗om(𝒪_D, M)) ≅ 𝒩 ⊗ i^* M`.  This is the first cohomology
of the isomorphism of [Stacks, Tag 0AA4].

## Main results

* `DCAG.Divisors.nonempty_homologyOne_pushforward_iso`: `H¹(Ri_* R𝓗om(𝒪_D, M)) ≅ M ⊗ i_* 𝒩`.
* `DCAG.Divisors.nonempty_tensor_pushforward_iso`: `M ⊗ i_* 𝒩 ≅ i_*(𝒩 ⊗ i^* M)`.
* `DCAG.Divisors.nonempty_homologyOne_derivedSheafHomExactSupport_iso`: `H¹(R𝓗om(𝒪_D, M)) ≅ 𝒩 ⊗ i^*
  M`.

## References

* [Stacks Project, Tag 0AA4](https://stacks.math.columbia.edu/tag/0AA4)
* [Stacks Project, Tag 0B55](https://stacks.math.columbia.edu/tag/0B55)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory RingedSpaceModuleAdjunction
open DCAG.ProjectionFormula

attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace DCAG.Divisors

variable {X : Scheme.{u}} (D : X.IdealSheafData) [IsEffectiveCartierDivisor D]

/-- `H¹(Ri_* R𝓗om(𝒪_D, M)) ≅ M ⊗ i_* 𝒩` ([Stacks, Tag 0AA4]). -/
theorem nonempty_homologyOne_pushforward_iso (M : X.Modules) :
    Nonempty ((DerivedCategory.homologyFunctor X.Modules 1).obj
        ((modulePushforward (closedQuotient D).i).mapDerivedCategory.obj
          ((closedQuotient D).derivedSheafHomExactSupport.obj
            ((DerivedCategory.singleFunctor X.Modules 0).obj M))) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor
          (DCAG.SheafOfModules.ringedSite X.sheaf).O).obj M).obj
        (normalShortComplex D).X₃) := by
  obtain ⟨e⟩ := DCAG.SheafOfModules.DerivedTensorProduct.nonempty_homologyOneTensorSingleOneIso
    (DCAG.SheafOfModules.canonicalDerivedTensorProduct
      (DCAG.SheafOfModules.ringedSite X.sheaf)) M (normalShortComplex D).X₃
  exact ⟨(DerivedCategory.homologyFunctor X.Modules 1).mapIso
    (pushforwardDerivedSheafHomExactSupportTensorIso D
      ((DerivedCategory.singleFunctor X.Modules 0).obj M)) ≪≫ e⟩

/-- `M ⊗ i_* 𝒩 ≅ i_*(𝒩 ⊗ i^* M)`, the projection formula for the closed immersion `i` ([Stacks, Tag
0B55]). -/
theorem nonempty_tensor_pushforward_iso (M : X.Modules) :
    Nonempty (((DCAG.SheafOfModules.Tensor.sheafTensor
          (DCAG.SheafOfModules.ringedSite X.sheaf).O).obj M).obj
        (normalShortComplex D).X₃ ≅
      (modulePushforward (closedQuotient D).i).obj
        (((DCAG.SheafOfModules.Tensor.sheafTensor
            (DCAG.SheafOfModules.ringedSite D.subscheme.sheaf).O).obj
          ((Scheme.Modules.pullback D.subschemeι).obj (divisorSheaf D))).obj
          ((Scheme.Modules.pullback D.subschemeι).obj M))) := by
  refine ⟨((DCAG.SheafOfModules.Tensor.sheafTensorBraiding
      (DCAG.SheafOfModules.ringedSite X.sheaf).O).app M).app
        (normalShortComplex D).X₃ ≪≫ ?_⟩
  exact DCAG.ClosedEmbeddingProjectionFormula.projectionFormulaIso
    D.subschemeι.toLRSHom.toShHom
    ((Scheme.Modules.pullback D.subschemeι).obj (divisorSheaf D)) M
    D.subschemeι.isClosedEmbedding

/-- **The adjunction formula for modules.** `H¹(R𝓗om(𝒪_D, M)) ≅ 𝒩 ⊗ i^* M` for every `𝒪_X`-module
`M`, where `𝒩 = i^* 𝒪_X(D)` is the normal sheaf of the effective Cartier divisor `D`. -/
theorem nonempty_homologyOne_derivedSheafHomExactSupport_iso (M : X.Modules) :
    Nonempty ((DerivedCategory.homologyFunctor D.subscheme.Modules 1).obj
        ((closedQuotient D).derivedSheafHomExactSupport.obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj M)) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor
            (DCAG.SheafOfModules.ringedSite D.subscheme.sheaf).O).obj
          ((Scheme.Modules.pullback D.subschemeι).obj (divisorSheaf D))).obj
        ((Scheme.Modules.pullback D.subschemeι).obj M)) := by
  obtain ⟨e₁⟩ := nonempty_homologyOne_pushforward_iso D M
  obtain ⟨e₂⟩ := nonempty_tensor_pushforward_iso D M
  exact ⟨(modulePushforward (closedQuotient D).i).preimageIso
    ((((modulePushforward (closedQuotient D).i).mapDerivedCategoryHomologyFunctorIso
      1).app _).symm ≪≫ e₁ ≪≫ e₂)⟩

end DCAG.Divisors
