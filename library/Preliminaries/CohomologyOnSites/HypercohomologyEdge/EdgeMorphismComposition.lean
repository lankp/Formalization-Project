/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/HypercohomologyEdge/EdgeMorphismComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite

/-!
# The comparison of cohomology for a composite of two left exact functors

Let `F : A ⥤ B` and `G : B ⥤ C` be left exact additive functors of abelian categories and `K` a
complex over `A`. The comparison `H^q(G F K) ⟶ G F (H^q K)` is the composite of the comparison for
`G` at `F K` with the image under `G` of the one for `F` at `K`, and likewise for cycles.

## Main results

* `DCAG.Cohomology.HypercohomologyEdge.HomologyComparison.cyclesComparison_comp`: the statement for
  cycles.
* `DCAG.Cohomology.HypercohomologyEdge.HomologyComparison.homologyComparison_comp`: the statement
  for cohomology.

## References

* [Stacks Project, Tag 015M](https://stacks.math.columbia.edu/tag/015M)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe vA uA vB uB vC uC

namespace DCAG.Cohomology.HypercohomologyEdge.HomologyComparison

variable {A : Type uA} [Category.{vA} A] [Abelian A]
  {B : Type uB} [Category.{vB} B] [Abelian B]
  {C : Type uC} [Category.{vC} C] [Abelian C]
  (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteLimits G]

/-- The comparison `Z^q(G F K) ⟶ G F (Z^q K)` is the composite
`Z^q(G F K) ⟶ G(Z^q(F K)) ⟶ G F (Z^q K)`. -/
theorem cyclesComparison_comp (K : CochainComplex A ℤ) (q : ℤ) :
    cyclesComparison (F ⋙ G) K q =
      cyclesComparison G ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) q ≫
        G.map (cyclesComparison F K q) := by
  have := mono_map_iCycles (F ⋙ G) K q
  refine (cancel_mono ((F ⋙ G).map (K.iCycles q))).1
    ((cyclesComparison_comp_map_iCycles (F ⋙ G) K q).trans
      ((cyclesComparison_comp_map_iCycles G
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) q).symm.trans ?_))
  rw [Category.assoc, Functor.comp_map, ← G.map_comp,
    cyclesComparison_comp_map_iCycles F K q]

/-- The comparison `H^q(G F K) ⟶ G F (H^q K)` is the composite
`H^q(G F K) ⟶ G(H^q(F K)) ⟶ G F (H^q K)`. -/
theorem homologyComparison_comp (K : CochainComplex A ℤ) (q : ℤ) :
    homologyComparison (F ⋙ G) K q =
      homologyComparison G ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) q ≫
        G.map (homologyComparison F K q) := by
  refine (cancel_epi
    ((((F ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homologyπ q)).1
      ((homologyπ_comp_homologyComparison (F ⋙ G) K q).trans
        (Eq.trans ?_ (homologyπ_comp_homologyComparison_assoc G
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) q _).symm))
  rw [← G.map_comp, homologyπ_comp_homologyComparison, G.map_comp, cyclesComparison_comp,
    Category.assoc, Functor.comp_map]

end DCAG.Cohomology.HypercohomologyEdge.HomologyComparison

end
