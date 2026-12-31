/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/DerivedPullbackExistence.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/AcyclicityOfDegreewisePullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; two files in one; docstrings.
-/
module

public import Mathlib.CategoryTheory.Abelian.Pseudoelements
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Preliminaries.CohomologyOnSites.DerivedPushforward.QuasiIsoOfAcyclicCone
public import Preliminaries.CohomologyOnSites.KFlat.FlatCycles
public import Preliminaries.ModulesOnSites.FlatMorphisms.PullbackExactness
public import Preliminaries.ModulesOnSites.FlatMorphisms.PullbackPreservesFlatness
public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
public import Preliminaries.MoreOnAlgebra.CyclesShortComplex
public import SchemeTheory.ConstructionsOfSchemes.QcohOverAlgebra.RestrictScalars
import Preliminaries.Tags.StacksAttribute

/-!
# The derived pull-back is computed by K-flat complexes

Let `f : X ⟶ Y` be a morphism of ringed sites. The functor `f^*` sends quasi-isomorphisms between
K-flat complexes of flat modules to quasi-isomorphisms. For let `K` be an acyclic K-flat complex of
flat modules. Then its cycles are flat, so `f^* K` is acyclic.

## Main results

* `DCAG.Cohomology.DerivedPullbackOnRingedTopoi.pullbackInvertsQuasiIso_isKFlat`
* `DCAG.Cohomology.DerivedPullbackOnRingedTopoi.isIso_derivedPullbackComparison_app_boundedAbove`

## References

* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPullbackPushforwardAdjunction DCAG.Sheaves.RingedToposDerivedPullback
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe w

namespace DCAG.Cohomology.DerivedPullbackOnRingedTopoi

attribute [local instance] HasDerivedCategory.standard

variable {X Y : RingedTopos.{w, w, w}} [HasSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasSheafify Y.J AddCommGrpCat.{w}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}] (f : RingedToposSiteHom X Y)
    (hmos : f.u.IsMorphismOfSites Y.J X.J)
include hmos

/-- The functor `f^*` sends quasi-isomorphisms between K-flat complexes of flat modules to
isomorphisms in `D(O_X)`. -/
theorem pullbackInvertsQuasiIso_isKFlat : PullbackInvertsQuasiIso f (IsKFlat (Y := Y)) :=
  pullbackInvertsQuasiIso_isKFlat_of_acyclic_pullbackComplex f fun K hK hflat hKac ↦
    CochainComplex.acyclic_mapHomologicalComplex_of_cyclesShortExact f.pullbackTopos K fun _ j hij ↦
      f.shortExact_map_pullbackTopos hmos _
        (HomologicalComplex.cyclesShortComplex_shortExact K hij (hKac j))
        (DCAG.SheafOfModules.KFlatCycles.isFlat_cycles_of_kFlat_of_acyclic
          ((DCAG.SheafOfModules.KFlat.kFlat_iff_kFlatBifunctor Y.O K).2 hK) hKac hflat j)

/-- Let `K` be a bounded above complex of flat modules. Then `Lf^* K ⟶ f^* K` is an isomorphism. -/
@[stacks 06YY "computation on bounded above flat complexes"]
theorem isIso_derivedPullbackComparison_app_boundedAbove
    [(pullbackOnHomotopy f).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringSheaf Y.O)) (ComplexShape.up ℤ))]
    (K : CochainComplex (SheafOfModules.{w} (ringSheaf Y.O)) ℤ) (hbound : ∃ n : ℤ, K.IsStrictlyLE n)
    (hflat : ∀ i : ℤ, SheafOfModules.IsFlat.{w, w, w, w} (O := Y.O) (K.X i)) :
    IsIso ((derivedPullbackComparison f).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K)) :=
  isIso_derivedPullbackComparison_app_of_boundedAbove_of_flat f
    (pullbackInvertsQuasiIso_isKFlat f hmos) K hbound hflat

end DCAG.Cohomology.DerivedPullbackOnRingedTopoi

end
