/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/
IntoAKInjectiveComplexGlobalNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.GlobalHomNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.IntoAKInjectiveComplex

/-!
# Cohomology of the global sections of the internal Hom complex

Let `(C, O)` be a ringed site and `L`, `M` complexes of `O`-modules. Then
`H^n(Γ(C, SheafHom(L, M))) ≅ H^n(Hom(L, M))`.

## Main definitions

* `AlgebraicGeometry.RingedSite.globalHomologyClassEquiv`: this isomorphism.

## Main results

* `AlgebraicGeometry.RingedSite.sheafHomGlobalHomotopyCategoryHom_eq_globalHomologyClassEquiv`: the
  morphism of the homotopy category given by a class of degree `0`.

## References

* [Stacks Project, Tag 0A8Z](https://stacks.math.columbia.edu/tag/0A8Z)
* [Stacks Project, Tag 0A94](https://stacks.math.columbia.edu/tag/0A94)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite CochainComplex.HomComplex
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u

namespace AlgebraicGeometry.RingedSite

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The isomorphism `H^n(Γ(C, SheafHom(L, M))) ≅ H^n(Hom(L, M))`. -/
def globalHomologyClassEquiv
    (L M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (n : ℤ) :
    (globalSectionsComplex X (sheafHomComplex X L M).obj).homology n ≃+
      (L.HomComplex M).homology n :=
  (((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) n).mapIso
        (sheafHomComplex X L M).globalSectionsIso).addCommGroupIsoToAddEquiv).trans
    ((((L.HomComplex M).sc n).mapHomologyIso
        AddCommGrpCat.uliftFunctor.{u}).addCommGroupIsoToAddEquiv.trans AddEquiv.ulift)

omit [HasSheafify X.J AddCommGrpCat] [X.J.WEqualsLocallyBijective AddCommGrpCat] in
/-- The isomorphism `H^n(Γ(C, SheafHom(L, M))) ≅ H^n(Hom(L, M))` is induced by
`Γ(C, SheafHom(L, M)) ≅ Hom(L, M)`. -/
theorem globalHomologyClassEquiv_apply
    (L M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (n : ℤ)
    (η : (globalSectionsComplex X (sheafHomComplex X L M).obj).homology n) :
    globalHomologyClassEquiv X L M n η =
      AddEquiv.ulift ((((L.HomComplex M).sc n).mapHomologyIso AddCommGrpCat.uliftFunctor.{u}).hom
        (HomologicalComplex.homologyMap (sheafHomComplex X L M).globalSectionsIso.hom n η)) :=
  rfl

omit [HasSheafify X.J AddCommGrpCat] [X.J.WEqualsLocallyBijective AddCommGrpCat] in
/-- The morphism `L ⟶ I` of the homotopy category given by a class `η` of degree `0` is the one of
the image of `η` in `H⁰(Hom(L, I))`. -/
theorem sheafHomGlobalHomotopyCategoryHom_eq_globalHomologyClassEquiv
    (L I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (η : (globalSectionsComplex X (sheafHomComplex X L I).obj).homology 0) :
    sheafHomGlobalHomotopyCategoryHom X L I η =
      (𝟙 _ ≫ CohomologyClass.homAddEquiv
          (homologyAddEquiv L I 0 (globalHomologyClassEquiv X L I 0 η))) ≫
        (HomotopyCategory.quotient
            (SheafOfModules.{u} (ringSheaf X.O))
            (ComplexShape.up ℤ)).map
          ((shiftFunctorZero
            (CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
            ℤ).app I).hom :=
  rfl

end AlgebraicGeometry.RingedSite

end
