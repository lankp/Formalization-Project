/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/HomComplexSingleSource.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexFromSingle
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexCompositionComparison
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.LocallyFiniteFreeSummands

/-!
# The derived internal Hom out of an invertible module

Let `(C, O)` be a ringed site, `A` an invertible `O`-module and `B` an `O`-module. Then
`RSheafHom(A[0], B[0]) ≅ SheafHom(A, B)[0]`, naturally in `A`. In particular, the derived dual of
`A` is its dual.

## Main definitions

* `AlgebraicGeometry.RingedSite.derivedSheafHomSingleIsoOfIsInvertible`: the isomorphism.

## References

* [Stacks Project, Tag 08JH](https://stacks.math.columbia.edu/tag/08JH)
* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u d

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u})
  [HasWeakSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : X.C, HasWeakSheafify (X.J.over V) AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasDerivedCategory.{d} (SheafOfModules.{u} (ringSheaf X.O))]
  (A B : SheafOfModules.{u} (ringSheaf X.O)) (D : DerivedInternalHom.{u, d} X)

/-- If `A` is invertible, then `SheafHom(A[0], B[0])` computes `RSheafHom(A[0], B[0])`. -/
instance isIso_strictlyPerfectHomComparison_single
    [DCAG.SheafOfModules.IsInvertible X.O.obj (ringSheaf X.O).property A] :
    IsIso (strictlyPerfectHomComparison X D ((single _ (ComplexShape.up ℤ) 0).obj A)
      ((single _ (ComplexShape.up ℤ) 0).obj B)) :=
  strictlyPerfectHomComparison_isIso_of_isInvertible X D 0 A _

/-- If `A` is invertible, then `RSheafHom(A[0], B[0]) ≅ SheafHom(A, B)[0]`. -/
def derivedSheafHomSingleIsoOfIsInvertible
    [DCAG.SheafOfModules.IsInvertible X.O.obj (ringSheaf X.O).property A] :
    (D.hom.obj (op (DerivedCategory.Q.obj ((single _ (ComplexShape.up ℤ) 0).obj A)))).obj
        (DerivedCategory.Q.obj ((single _ (ComplexShape.up ℤ) 0).obj B)) ≅
      DerivedCategory.Q.obj ((single _ (ComplexShape.up ℤ) 0).obj (internalHomSheaf X A B)) :=
  (asIso (strictlyPerfectHomComparison X D _ _)).symm ≪≫
    DerivedCategory.Q.mapIso (sheafHomComplexSingleIso X A B)

variable {A} {A' : SheafOfModules.{u} (ringSheaf X.O)}

/-- `derivedSheafHomSingleIsoOfIsInvertible` is natural in the source. -/
theorem derivedSheafHomSingleIsoOfIsInvertible_naturality_source
    [DCAG.SheafOfModules.IsInvertible X.O.obj (ringSheaf X.O).property A]
    [DCAG.SheafOfModules.IsInvertible X.O.obj (ringSheaf X.O).property A'] (ι : A' ⟶ A) :
    (D.hom.map (DerivedCategory.Q.map ((single _ (ComplexShape.up ℤ) 0).map ι)).op).app
          (DerivedCategory.Q.obj ((single _ (ComplexShape.up ℤ) 0).obj B)) ≫
        (derivedSheafHomSingleIsoOfIsInvertible X A' B D).hom =
      (derivedSheafHomSingleIsoOfIsInvertible X A B D).hom ≫
        DerivedCategory.Q.map ((single _ (ComplexShape.up ℤ) 0).map (internalHomPre X ι)) := by
  dsimp only [derivedSheafHomSingleIsoOfIsInvertible, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, asIso_inv]
  rw [Category.assoc, IsIso.eq_inv_comp, ← Functor.map_comp,
    ← sheafHomComplexSingleIso_naturality_source, Functor.map_comp, ← Category.assoc,
    ← strictlyPerfectHomComparison_naturality_source, Category.assoc, IsIso.hom_inv_id_assoc]

end AlgebraicGeometry.RingedSite

end
