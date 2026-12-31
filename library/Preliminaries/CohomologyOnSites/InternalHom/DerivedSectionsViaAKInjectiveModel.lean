/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedSectionsViaAKInjectiveModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedSections.DerivedGlobalSectionsOfModules
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedInternalHom
public import Preliminaries.CohomologyOnSites.InternalHom.IntoAKInjectiveComplex
import Preliminaries.Tags.StacksAttribute

/-!
# Derived sections of the derived internal Hom on models

Let `(C, O)` be a ringed site, `A` a complex of `O`-modules and `I` a K-injective one such that
`SheafHom(A, I)` is K-injective. Then `H⁰(U, RSheafHom(A, I)) ≅ Hom_{D(O_U)}(A|_U, I|_U)` for
`U ∈ C`, and `H⁰(C, RSheafHom(A, I)) ≅ Hom_{D(O)}(A, I)`.

## Main definitions

* `AlgebraicGeometry.RingedSite.derivedSheafHomSectionsHomologyIso`,
  `AlgebraicGeometry.RingedSite.derivedHomGlobalSectionsComparison`: the isomorphisms
  `H⁰(U, RSheafHom(A, I)) ≅ H⁰(Γ(U, SheafHom(A, I)))` and
  `H⁰(C, RSheafHom(A, I)) ≅ H⁰(Γ(C, SheafHom(A, I)))`.
* `AlgebraicGeometry.RingedSite.derivedSheafHomSectionsEquivOfKInjectiveHom`,
  `AlgebraicGeometry.RingedSite.derivedSheafHomGlobalSectionsEquivOfKInjectiveHom`: the two
  isomorphisms.

## References

* [Stacks Project, Tag 08JA](https://stacks.math.columbia.edu/tag/08JA)
* [Stacks Project, Tag 0A94](https://stacks.math.columbia.edu/tag/0A94)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.Cohomology.ModuleSections
open DCAG.SheafOfModules.Tensor (ringSheaf)

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u})

/-- The isomorphism `H⁰(U, RSheafHom(A, I)) ≅ H⁰(Γ(U, SheafHom(A, I)))` for `I` and
`SheafHom(A, I)` K-injective. -/
def derivedSheafHomSectionsHomologyIso (U : X.C)
    (A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    [I.IsKInjective] [((sheafHomComplex X A I).obj).IsKInjective] :
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
        ((DCAG.Cohomology.Localization.derivedSectionsOverObject X U).obj
          (((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A))).obj
            (DerivedCategory.Q.obj I))) ≅
      (sectionComplex X (sheafHomComplex X A I).obj U).homology 0 :=
  (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).mapIso
      ((DCAG.Cohomology.Localization.derivedSectionsOverObject X U).mapIso
          (derivedSheafHomComparison X A I) ≪≫
        (sectionsKInjectiveIso X U ((sheafHomComplex X A I).obj)).symm) ≪≫
    (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} 0).app
      (sectionComplex X (sheafHomComplex X A I).obj U)

/-- `derivedSheafHomSectionsHomologyIso` is the composite of the maps induced by
`RSheafHom(A, I) ≅ SheafHom(A, I)` and `Γ(U, SheafHom(A, I)) ≅ RΓ(U, SheafHom(A, I))`. -/
theorem derivedSheafHomSectionsHomologyIso_hom (U : X.C)
    (A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    [I.IsKInjective] [((sheafHomComplex X A I).obj).IsKInjective] :
    (derivedSheafHomSectionsHomologyIso X U A I).hom =
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
          ((DCAG.Cohomology.Localization.derivedSectionsOverObject X U).map
              (derivedSheafHomComparison X A I).hom ≫
            (sectionsKInjectiveIso X U ((sheafHomComplex X A I).obj)).inv) ≫
        (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} 0).hom.app
          (sectionComplex X (sheafHomComplex X A I).obj U) := rfl

/-- The isomorphism `H⁰(C, RSheafHom(A, I)) ≅ H⁰(Γ(C, SheafHom(A, I)))` for `I` and
`SheafHom(A, I)` K-injective. -/
def derivedHomGlobalSectionsComparison
    (A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    [I.IsKInjective] [((sheafHomComplex X A I).obj).IsKInjective] :
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
        ((derivedModuleGlobalSections X).obj
          (((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A))).obj
            (DerivedCategory.Q.obj I))) ≅
      (globalSectionsComplex X (sheafHomComplex X A I).obj).homology 0 :=
  (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).mapIso
      ((derivedModuleGlobalSections X).mapIso (derivedSheafHomComparison X A I) ≪≫
        (globalSectionsKInjectiveIso X ((sheafHomComplex X A I).obj)).symm) ≪≫
    (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} 0).app
      (globalSectionsComplex X (sheafHomComplex X A I).obj)

/-- `derivedHomGlobalSectionsComparison` is the composite of the maps induced by
`RSheafHom(A, I) ≅ SheafHom(A, I)` and `Γ(C, SheafHom(A, I)) ≅ RΓ(C, SheafHom(A, I))`. -/
theorem derivedHomGlobalSectionsComparison_hom
    (A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    [I.IsKInjective] [((sheafHomComplex X A I).obj).IsKInjective] :
    (derivedHomGlobalSectionsComparison X A I).hom =
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
          ((derivedModuleGlobalSections X).map (derivedSheafHomComparison X A I).hom ≫
            (globalSectionsKInjectiveIso X ((sheafHomComplex X A I).obj)).inv) ≫
        (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} 0).hom.app
          (globalSectionsComplex X (sheafHomComplex X A I).obj) := rfl

/-- The isomorphism `H⁰(U, RSheafHom(A, I)) ≅ Hom(A|_U, I|_U)` for `I` and `SheafHom(A, I)`
K-injective. -/
def derivedSheafHomSectionsEquivOfKInjectiveHom (U : X.C)
    (A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    [I.IsKInjective] [((sheafHomComplex X A I).obj).IsKInjective] :
    ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
        ((DCAG.Cohomology.Localization.derivedSectionsOverObject X U).obj
          (((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A))).obj
            (DerivedCategory.Q.obj I))) : Type u) ≃+
      (DerivedCategory.Q.obj (restrictComplex X A U) ⟶
        DerivedCategory.Q.obj (restrictComplex X I U)) :=
  (derivedSheafHomSectionsHomologyIso X U A I).addCommGroupIsoToAddEquiv.trans
    (sheafHomSectionHomologyEquivDerivedCategoryHom X A I U)

/-- The isomorphism `H⁰(U, RSheafHom(A, I)) ≅ Hom(A|_U, I|_U)` is the composite of
`H⁰(U, RSheafHom(A, I)) ≅ H⁰(Γ(U, SheafHom(A, I)))` with
`H⁰(Γ(U, SheafHom(A, I))) ≅ Hom(A|_U, I|_U)`. -/
theorem derivedSheafHomSectionsEquivOfKInjectiveHom_apply (U : X.C)
    (A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    [I.IsKInjective] [((sheafHomComplex X A I).obj).IsKInjective]
    (x : ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
      ((DCAG.Cohomology.Localization.derivedSectionsOverObject X U).obj
        (((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A))).obj
          (DerivedCategory.Q.obj I))) : Type u)) :
    derivedSheafHomSectionsEquivOfKInjectiveHom X U A I x =
      sheafHomSectionHomologyEquivDerivedCategoryHom X A I U
        ((derivedSheafHomSectionsHomologyIso X U A I).hom x) := rfl

variable [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The isomorphism `H⁰(C, RSheafHom(A, I)) ≅ Hom(A, I)` for `I` and `SheafHom(A, I)` K-injective.
-/
def derivedSheafHomGlobalSectionsEquivOfKInjectiveHom
    (A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    [I.IsKInjective] [((sheafHomComplex X A I).obj).IsKInjective] :
    ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
        ((derivedModuleGlobalSections X).obj
          (((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A))).obj
            (DerivedCategory.Q.obj I))) : Type u) ≃+
      (DerivedCategory.Q.obj A ⟶ DerivedCategory.Q.obj I) :=
  (derivedHomGlobalSectionsComparison X A I).addCommGroupIsoToAddEquiv.trans
    (sheafHomGlobalHomologyEquivDerivedCategoryHom X A I)

/-- The isomorphism `H⁰(C, RSheafHom(A, I)) ≅ Hom(A, I)` is the composite of
`H⁰(C, RSheafHom(A, I)) ≅ H⁰(Γ(C, SheafHom(A, I)))` with `H⁰(Γ(C, SheafHom(A, I))) ≅ Hom(A, I)`. -/
theorem derivedSheafHomGlobalSectionsEquivOfKInjectiveHom_eq_comparison
    (A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    [I.IsKInjective] [((sheafHomComplex X A I).obj).IsKInjective]
    (x : ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
      ((derivedModuleGlobalSections X).obj
        (((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A))).obj
          (DerivedCategory.Q.obj I))) : Type u)) :
    derivedSheafHomGlobalSectionsEquivOfKInjectiveHom X A I x =
      sheafHomGlobalHomologyEquivDerivedCategoryHom X A I
        ((derivedHomGlobalSectionsComparison X A I).hom x) := rfl

end AlgebraicGeometry.RingedSite

end
