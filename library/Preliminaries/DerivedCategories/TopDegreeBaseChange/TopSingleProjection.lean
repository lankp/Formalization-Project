/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/TopSingleProjection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# The cohomology of a single complex in the derived category

## Main results

* `DCAG.TopSingleProjection.singleFunctorCompHomologyFunctorIso_hom_app`: the isomorphism
  `H^d(M[-d]) ≅ M` in the derived category is the one of complexes.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Category HomologicalComplex DerivedCategory

namespace DCAG.TopSingleProjection

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]

/-- The isomorphism `H^d(M[-d]) ≅ M` in the derived category is the composition of the comparison
with the cohomology of complexes and `HomologicalComplex.singleObjHomologySelfIso`. -/
theorem singleFunctorCompHomologyFunctorIso_hom_app (M : C) (d : ℤ) :
    (singleFunctorCompHomologyFunctorIso C d).hom.app M =
      (homologyFunctorFactors C d).hom.app ((CochainComplex.singleFunctor C d).obj M) ≫
        (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) d M).hom := by
  have hα : ((SingleFunctors.evaluation C (DerivedCategory C) d).mapIso
      (singleFunctorsPostcompQIso C)).hom.app M = 𝟙 ((singleFunctor C d).obj M) := rfl
  have hA : (homologyFunctor C d).map
        (((SingleFunctors.evaluation C (DerivedCategory C) d).mapIso
          (singleFunctorsPostcompQIso C)).hom.app M) =
      𝟙 ((singleFunctor C d ⋙ homologyFunctor C d).obj M) := by
    rw [hα]; exact (homologyFunctor C d).map_id _
  have h1 : (singleFunctorCompHomologyFunctorIso C d).hom.app M =
      (homologyFunctor C d).map
          (((SingleFunctors.evaluation C (DerivedCategory C) d).mapIso
            (singleFunctorsPostcompQIso C)).hom.app M) ≫
        𝟙 ((((CochainComplex.singleFunctors C).functor d ⋙ Q) ⋙ homologyFunctor C d).obj M) ≫
          ((homologyFunctorFactors C d).hom.app ((CochainComplex.singleFunctor C d).obj M) ≫
            (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) d M).hom) := rfl
  rw [h1, hA]
  exact (id_comp _).trans (id_comp _)

end DCAG.TopSingleProjection

end
