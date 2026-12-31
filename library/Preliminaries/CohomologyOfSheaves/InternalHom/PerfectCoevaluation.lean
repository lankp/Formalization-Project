/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/PerfectCoevaluation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Monoidal.InvertibleObjectDual
public import Preliminaries.Categories.Monoidal.Rigid
public import Preliminaries.Categories.Monoidal.RigidJointlyFaithful
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedApplicationUnitLaw
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedDualPairing
public import Preliminaries.CohomologyOfSheaves.InternalHom.PerfectDualTensorHom
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingHomEquivNaturality
public import Preliminaries.CohomologyOnSites.Monoidal.CanonicalDerivedTensorComparison

/-!
# The coevaluation of a perfect object of `D(O_X)`

Let `K` be a perfect object of the derived category of a ringed space `(X, O_X)` with dual
`K^∨ = RSheafHom(K, O_X)`. The canonical morphism `K ⊗^L K^∨ ⟶ RSheafHom(K, K)` is an isomorphism.
The coevaluation `η : O_X ⟶ K ⊗^L K^∨` corresponds to the identity of `K` under it.

## Main definitions

* `DCAG.SheafOfModules.derivedDualCoevaluation`: the coevaluation.

## Main results

* `DCAG.SheafOfModules.isIso_derivedTensorDualToSheafHom_self`: the canonical morphism is an
  isomorphism.
* `DCAG.SheafOfModules.derivedDualCoevaluation_comp`: the coevaluation corresponds to the identity.
* `DCAG.SheafOfModules.eq_id_of_whiskerRight_comp_derivedDualEvaluation`: the evaluation detects the
  identity of `K^∨`.

## References

* [Stacks Project, Tag 0FPC](https://stacks.math.columbia.edu/tag/0FPC)
* [Stacks Project, Tag 0FPU](https://stacks.math.columbia.edu/tag/0FPU)
* [Stacks Project, Tag 08DQ](https://stacks.math.columbia.edu/tag/08DQ)
* [Stacks Project, Tag 08JJ](https://stacks.math.columbia.edu/tag/08JJ)
* [Stacks Project, Tag 08I1](https://stacks.math.columbia.edu/tag/08I1)
* [Stacks Project, Tag 08JA](https://stacks.math.columbia.edu/tag/08JA)
* [Stacks Project, Tag 08G5](https://stacks.math.columbia.edu/tag/08G5)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
* [Stacks Project, Tag 0FFP](https://stacks.math.columbia.edu/tag/0FFP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

attribute [local instance] HasDerivedCategory.standard

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)

attribute [local instance] DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.hasMapBifunctorSheafTensor

variable (K : DerivedCategory (StructureSheafModules Rc))

/-- For a perfect object `K` of `D(O_X)`, the canonical morphism `K ⊗^L K^∨ ⟶ RSheafHom(K, K)` is an
isomorphism. -/
theorem isIso_derivedTensorDualToSheafHom_self (hK : (ringedSite Rc).IsPerfect K) :
    IsIso (derivedTensorDualToSheafHom Rc K K) :=
  isIso_derivedTensorDualToSheafHom_of_isPerfect Rc K K hK

/-- The coevaluation `O_X ⟶ K ⊗^L K^∨` of a perfect object `K` of `D(O_X)`. It corresponds to the
identity of `K` under the isomorphism `K ⊗^L K^∨ ≅ RSheafHom(K, K)`. -/
def derivedDualCoevaluation (hK : (ringedSite Rc).IsPerfect K) :
    (letI := derivedMonoidalStructure Rc
    𝟙_ (DerivedCategory (StructureSheafModules Rc)) ⟶ K ⊗ derivedDual Rc K) :=
  RingedSite.derivedDualCoevaluation (ringedSite Rc) K
    (RingedSite.isIso_derivedTensorDualToSheafHom_of_isPerfect (ringedSite Rc)
      (canonicalDerivedTensorProduct (ringedSite Rc)) K K hK)

/-- The coevaluation followed by `K ⊗^L K^∨ ≅ RSheafHom(K, K)` is the morphism
`O_X ⟶ RSheafHom(K, K)` that corresponds to the identity of `K`. -/
theorem derivedDualCoevaluation_comp (hK : (ringedSite Rc).IsPerfect K) :
    derivedDualCoevaluation Rc K hK ≫ derivedTensorDualToSheafHom Rc K K =
      RingedSite.derivedIdentitySection (ringedSite Rc) K :=
  RingedSite.derivedDualCoevaluation_comp (ringedSite Rc) K
    (isIso_derivedTensorDualToSheafHom_self Rc K hK)

/-- Let `ε` be the evaluation of `K^∨`. An endomorphism `c` of `K^∨` with `c ▷ K ≫ ε = ε` is the
identity. -/
theorem eq_id_of_whiskerRight_comp_derivedDualEvaluation
    (c : derivedDual Rc K ⟶ derivedDual Rc K)
    (hc : letI : MonoidalCategory (DerivedCategory (SheafOfModules.{u}
        (Tensor.ringSheaf.{u, u, u} Rc))) := derivedMonoidalStructure Rc
      c ▷ K ≫ derivedDualEvaluation Rc K = derivedDualEvaluation Rc K) :
    c = 𝟙 (derivedDual Rc K) := by
  have hc' : ((derivedTensorProductFunctor (ringedSite Rc)).map c).app K ≫
      RingedSite.derivedDualEvaluation (ringedSite Rc) K =
        RingedSite.derivedDualEvaluation (ringedSite Rc) K := hc
  change c = 𝟙 (RingedSite.derivedDual (ringedSite Rc) K)
  refine (RingedSite.derivedCurryHomEquiv (ringedSite Rc)
      (RingedSite.derivedDual (ringedSite Rc) K) K
      (RingedSite.derivedStructureSheaf (ringedSite Rc))).injective ?_
  rw [RingedSite.derivedCurryHomEquiv_derivedDual_apply (ringedSite Rc) K c,
    ← RingedSite.derivedDualEvaluation_eq (ringedSite Rc) K]
  exact hc'

end DCAG.SheafOfModules

end
