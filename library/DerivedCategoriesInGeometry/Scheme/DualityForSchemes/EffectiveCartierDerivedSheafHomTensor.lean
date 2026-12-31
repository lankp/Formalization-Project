/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/EffectiveCartierDerivedSheafHomTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.EffectiveCartierIdealDualTensor
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportDerivedInternalHomBifunctor
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules

/-!
# Derived sheaf Hom from an effective Cartier divisor, after pushforward

Let `i : D ⟶ X` be the closed immersion of an effective Cartier divisor with normal sheaf `𝒩 = i^*
𝒪_X(D)`.  For all `K` in `D(𝒪_X)`, `Ri_* R𝓗om(𝒪_D, K) ≅ K ⊗^L (i_* 𝒩)[-1]`.  This is a step of the
proof of [Stacks, Tag 0AA4].

## Main definitions

* `DCAG.Divisors.pushforwardDerivedSheafHomExactSupportTensorIso`: the isomorphism.

## References

* [Stacks Project, Tag 0AA4](https://stacks.math.columbia.edu/tag/0AA4)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite RingedSpaceModuleAdjunction

attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace DCAG.Divisors

variable {X : Scheme.{u}} (D : X.IdealSheafData) [IsEffectiveCartierDivisor D]

/-- `Ri_* R𝓗om(𝒪_D, K) ≅ K ⊗^L (i_* 𝒩)[-1]` for all `K` in `D(𝒪_X)`, where `𝒩` is the normal sheaf
of the effective Cartier divisor `D`.  See [Stacks, Tag 0AA4]. -/
def pushforwardDerivedSheafHomExactSupportTensorIso (K : DerivedCategory X.Modules) :
    (modulePushforward (closedQuotient D).i).mapDerivedCategory.obj
        ((closedQuotient D).derivedSheafHomExactSupport.obj K) ≅
      ((DCAG.SheafOfModules.derivedTensorProductFunctor
          (DCAG.SheafOfModules.ringedSite X.sheaf)).obj K).obj
        ((DerivedCategory.singleFunctor X.Modules 1).obj (normalShortComplex D).X₃) :=
  (closedQuotient D).derivedSheafHomExactSupportPushforwardNatIso.app K ≪≫
    (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).mapIso
      (pushforwardStructureSheafIso D).op).app K).symm ≪≫
    divisorQuotientDualTensorIso D K

end DCAG.Divisors
