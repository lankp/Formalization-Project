/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedBidual.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.CanonicalBifunctorComparison
public import Preliminaries.CohomologyOnSites.DerivedTensor.DerivedSymmetryAndUnit
public import Preliminaries.CohomologyOnSites.DerivedTensor.RightTExactness
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedEvaluation
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorDual
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The map to the double derived dual

Let `(C, O)` be a ringed site and `K ∈ D(O)`, with derived dual `K^∨ = RSheafHom(K, O)`.

## Main definitions

* `AlgebraicGeometry.RingedSite.derivedBidual`: the canonical map `K ⟶ (K^∨)^∨`.

## References

* [Stacks Project, Tag 0A97](https://stacks.math.columbia.edu/tag/0A97)
* [SGA 6, Exposé I, 7.2]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u

namespace AlgebraicGeometry.RingedSite

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

variable (T : DCAG.SheafOfModules.DerivedTensorProduct X)

/-- The canonical map `K ⟶ (K^∨)^∨`: the composition of `K ≅ O ⊗ᴸ K ≅ RSheafHom(O, O) ⊗ᴸ K` and the
evaluation `RSheafHom(O, O) ⊗ᴸ K ⟶ RSheafHom(RSheafHom(K, O), O)`. -/
@[sga "6 I 7.2" "partial"]
def derivedBidual
    (K : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    K ⟶ derivedDual X (derivedDual X K) :=
  (DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.leftUnitIso X
      T.toRingedSiteDerivedTensorProduct K).inv ≫
    (T.tensor.map (derivedStructureSheafHomIso X (derivedStructureSheaf X)).inv).app K ≫
    derivedSheafHomEvaluation X T (derivedInternalHomOfBifunctor X) K
      (derivedStructureSheaf X) (derivedStructureSheaf X)

end AlgebraicGeometry.RingedSite

end
