/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedCategory/CohomologyPresheafSheafification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedSections.SheafificationOfTheCohomologyPresheaf
public import Preliminaries.CohomologyOfSheaves.DerivedCategory.CohomologyOnAnOpenSubspace
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphism
import Preliminaries.Tags.StacksAttribute

/-!
# The values of the cohomology presheaf

Let `(X, O)` be a ringed space and `K` in `D(O)`. The presheaf `U ↦ H^q(U, K)` and the isomorphism
of its sheafification with the cohomology sheaf `H^q(K)` are
`DCAG.Cohomology.HypercohomologyEdge.derivedSectionsPresheaf` and
`DCAG.Cohomology.HypercohomologyEdge.sheafificationCohomologyPresheafIso`, for every ringed site.

## Main definitions

* `DCAG.Cohomology.OpenSubspace.cohomologyPresheafEvaluationIso`: the value of the presheaf on `U`,
  as an abelian group, is the cohomology of the derived sections over `U`.

## References

* [Stacks Project, Tag 0BKJ](https://stacks.math.columbia.edu/tag/0BKJ)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace
open DCAG.Cohomology.HypercohomologyEdge (homotopySectionsPresheaf derivedSectionsPresheaf)

universe u

namespace DCAG.Cohomology.OpenSubspace

attribute [local instance] HasDerivedCategory.standard

/-- The value on `U` of the cohomology presheaf of `K` is `H^q(U, K)`, naturally in `K`. -/
@[stacks 0BKJ "values on opens"]
def cohomologyPresheafEvaluationIso {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U : Opens X) (q : ℤ) :
    derivedSectionsPresheaf O ⋙
        DerivedCategory.homologyFunctor (PresheafOfModules.{u} O.obj) q ⋙
        PresheafOfModules.evaluation O.obj (Opposite.op U) ⋙
        forget₂ (ModuleCat.{u} (O.obj.obj (Opposite.op U))) AddCommGrpCat.{u} ≅
      derivedSectionsOnOpen O U ⋙ DerivedCategory.homologyFunctor AddCommGrpCat.{u} q :=
  let W := HomotopyCategory.quasiIso (SheafOfModules.{u} O) (ComplexShape.up ℤ)
  let E := PresheafOfModules.evaluation O.obj (Opposite.op U) ⋙
    forget₂ (ModuleCat.{u} (O.obj.obj (Opposite.op U))) AddCommGrpCat.{u}
  Functor.rightDerivedNatIso _ _
    (Functor.whiskerRight ((homotopySectionsPresheaf O).totalRightDerivedUnit DerivedCategory.Qh W)
      (DerivedCategory.homologyFunctor (PresheafOfModules.{u} O.obj) q ⋙ E))
    (Functor.whiskerRight ((homotopySectionsOnOpen O U).totalRightDerivedUnit DerivedCategory.Qh W)
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q))
    W (DCAG.Homology.derivedSourceIso (SheafOfModules.forget O) E q)

end DCAG.Cohomology.OpenSubspace

end
