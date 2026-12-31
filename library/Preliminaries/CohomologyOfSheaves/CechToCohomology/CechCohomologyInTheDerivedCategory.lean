/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveCohomology/CechVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.CechToCohomology.ComparisonToDerivedSections

/-!
# Čech cohomology in the derived category

The comparison of Čech cohomology with cohomology takes the Čech complex to the bounded below
derived category.  Its cohomology there is Čech cohomology.

## Main definitions

* `DCAG.Cohomology.CechSheaf.cechPlusHomologyIso`: the cohomology of the Čech complex in the derived
  category is the cohomology of the Čech complex.

## References

* [Stacks Project, Tag 01EP](https://stacks.math.columbia.edu/tag/01EP)
* [Stacks Project, Tag 01EQ](https://stacks.math.columbia.edu/tag/01EQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.Cohomology.CechDerived

universe u

namespace DCAG.Cohomology.CechSheaf

attribute [local instance] HasDerivedCategory.standard

variable {X : Type u} [TopologicalSpace X]
  (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [EnoughInjectives (SheafOfModules.{u} R)]

/-- The cohomology in degree $p$ of the Čech complex, as an object of the bounded below derived
category, is the cohomology in degree $p$ of the Čech complex. -/
noncomputable def cechPlusHomologyIso (U : Opens X) {I : Type u} (Ui : I → Opens X)
    (hU : U = ⨆ i, Ui i) (F : SheafOfModules.{u} R) (p : ℕ) :
    (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} (SectionRing R U)) (p : ℤ)).obj
        (DerivedCategory.Plus.Q.obj ((cechComplexPlusFunctor R U Ui hU).obj F)) ≅
      (cechComplex.{u, u, u, u} U Ui hU F).homology p :=
  (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} (SectionRing R U)) (p : ℤ)).app
      ((cechComplexIntFunctor R U Ui hU).obj F) ≪≫
    HomologicalComplex.extendHomologyIso (cechComplex.{u, u, u, u} U Ui hU F)
      ComplexShape.embeddingUpNat (j := p) (j' := (p : ℤ)) (by simp)

end DCAG.Cohomology.CechSheaf

end
