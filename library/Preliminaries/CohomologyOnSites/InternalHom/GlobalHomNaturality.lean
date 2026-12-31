/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/GlobalHomNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.IntoAKInjectiveComplex
import Preliminaries.Tags.StacksAttribute

/-!
# The naturality of `H⁰(Γ(C, SheafHom(L, I))) ≅ Hom_{D(O)}(L, I)`

Let `L` be a complex of modules on a ringed site `(C, O)` and `I` a K-injective one. The isomorphism
of the cohomology of degree `0` of the global sections of `SheafHom(L, I)` with `Hom_{D(O)}(L, I)`
is natural in `L` and `I`.

## Main results

* `AlgebraicGeometry.RingedSite.globalSectionsIso_homMap`: on global sections the morphism
  `homMap k m` is `z ↦ k ≫ z ≫ m`.
* `AlgebraicGeometry.RingedSite.sheafHomGlobalHomologyEquivDerivedCategoryHom_naturality`: the
  naturality.

## Implementation notes

The global sections of `SheafHom(L, M)` are the lift of `Hom(L, M)` to a larger universe;
`uliftHomologyIso` is the cohomology of such a lift.

## References

* [Stacks Project, Tag 0A94](https://stacks.math.columbia.edu/tag/0A94)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite CochainComplex.HomComplex
open DCAG.SheafOfModules.Tensor (ringSheaf)

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u})

/-- The cohomology of the lift of a complex to a larger universe is the lift of the cohomology. -/
def uliftHomologyIso (A : CochainComplex AddCommGrpCat.{u} ℤ) (n : ℤ) :
    ((AddCommGrpCat.uliftFunctor.{u, u}.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        A).homology n ≅
      AddCommGrpCat.uliftFunctor.{u, u}.obj (A.homology n) :=
  (A.sc n).mapHomologyIso AddCommGrpCat.uliftFunctor.{u, u}

/-- The isomorphism `uliftHomologyIso` is natural in the complex. -/
theorem ulift_mapHomologyIso_naturality {A B : CochainComplex AddCommGrpCat.{u} ℤ} (φ : A ⟶ B)
    (n : ℤ)
    (η : ((AddCommGrpCat.uliftFunctor.{u, u}.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      A).homology n) :
    AddEquiv.ulift ((uliftHomologyIso B n).hom
        (HomologicalComplex.homologyMap
          ((AddCommGrpCat.uliftFunctor.{u, u}.mapHomologicalComplex
            (ComplexShape.up ℤ)).map φ) n η)) =
      HomologicalComplex.homologyMap φ n
        (AddEquiv.ulift ((uliftHomologyIso A n).hom η)) :=
  congrArg AddEquiv.ulift (ConcreteCategory.congr_hom
    (ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor AddCommGrpCat.{u} (ComplexShape.up ℤ) n).map φ)
      AddCommGrpCat.uliftFunctor.{u, u}) η)

/-- On global sections the morphism `homMap k m` is `z ↦ k ≫ z ≫ m`. -/
theorem globalSectionsIso_homMap
    {K K' M M' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (k : K' ⟶ K) (m : M ⟶ M') :
    globalSectionsComplexMap X (homMap X k m) ≫
        (sheafHomComplex X K' M').globalSectionsIso.hom =
      (sheafHomComplex X K M).globalSectionsIso.hom ≫
        (AddCommGrpCat.uliftFunctor.{u, u}.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (homComplexMap k m) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ConcreteCategory.hom_ext _ _ fun s ↦
    ULift.ext (Cochain.ext _ _ fun p q hpq ↦ ?_)
  exact (globalSectionsIso_homMap_v X k m n p q hpq s).trans (cochainMap_v k m n p q hpq _).symm

/-- The cohomology class of the image under `homMap k m` of a class of degree `0` of global sections
is the original one composed with `k` and `m`. -/
private lemma homologyAddEquiv_globalSectionsIso_homMap
    {L L' I I' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (k : L' ⟶ L) (m : I ⟶ I')
    (η : (globalSectionsComplex X (sheafHomComplex X L I).obj).homology 0) :
    homologyAddEquiv L' I' 0
        (AddEquiv.ulift ((uliftHomologyIso (L'.HomComplex I') 0).hom
          (HomologicalComplex.homologyMap (sheafHomComplex X L' I').globalSectionsIso.hom 0
            (HomologicalComplex.homologyMap
              (globalSectionsComplexMap X (homMap X k m)) 0 η)))) =
      cohomologyClassPrecomp k I' 0
        (cohomologyClassPostcomp L m 0
          (homologyAddEquiv L I 0
            (AddEquiv.ulift ((uliftHomologyIso (L.HomComplex I) 0).hom
              (HomologicalComplex.homologyMap
                (sheafHomComplex X L I).globalSectionsIso.hom 0 η))))) := by
  have hsq : HomologicalComplex.homologyMap (globalSectionsComplexMap X (homMap X k m)) 0 ≫
        HomologicalComplex.homologyMap (sheafHomComplex X L' I').globalSectionsIso.hom 0 =
      HomologicalComplex.homologyMap (sheafHomComplex X L I).globalSectionsIso.hom 0 ≫
        HomologicalComplex.homologyMap
          ((AddCommGrpCat.uliftFunctor.{u, u}.mapHomologicalComplex (ComplexShape.up ℤ)).map
            (homComplexMap k m)) 0 := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      globalSectionsIso_homMap]
  have hel : HomologicalComplex.homologyMap (sheafHomComplex X L' I').globalSectionsIso.hom 0
        (HomologicalComplex.homologyMap (globalSectionsComplexMap X (homMap X k m)) 0 η) =
      HomologicalComplex.homologyMap
        ((AddCommGrpCat.uliftFunctor.{u, u}.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (homComplexMap k m)) 0
        (HomologicalComplex.homologyMap (sheafHomComplex X L I).globalSectionsIso.hom 0 η) := by
    simpa only [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom hsq η
  rw [hel, ulift_mapHomologyIso_naturality, homologyAddEquiv_homComplexMap]

/-- The morphism `L ⟶ I` in the homotopy category that a class of degree `0` of the global sections
of `SheafHom(L, I)` gives. -/
def sheafHomGlobalHomotopyCategoryHom
    (L I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (η : (globalSectionsComplex X (sheafHomComplex X L I).obj).homology 0) :
    (HomotopyCategory.quotient (SheafOfModules.{u} (ringSheaf X.O))
      (ComplexShape.up ℤ)).obj L ⟶
      (HomotopyCategory.quotient (SheafOfModules.{u} (ringSheaf X.O))
        (ComplexShape.up ℤ)).obj I :=
  (𝟙 _ ≫ sheafHomComplexHomologyEquivHomotopyCategory X L I 0 η) ≫
    (HomotopyCategory.quotient (SheafOfModules.{u} (ringSheaf X.O))
        (ComplexShape.up ℤ)).map
      ((shiftFunctorZero
        (CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
          ℤ).app I).hom

/-- `sheafHomGlobalHomotopyCategoryHom` in terms of cohomology classes of cochains. -/
theorem sheafHomGlobalHomotopyCategoryHom_eq
    (L I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (η : (globalSectionsComplex X (sheafHomComplex X L I).obj).homology 0) :
    sheafHomGlobalHomotopyCategoryHom X L I η =
      (𝟙 _ ≫ CohomologyClass.homAddEquiv (homologyAddEquiv L I 0
          (AddEquiv.ulift ((uliftHomologyIso (L.HomComplex I) 0).hom
            (HomologicalComplex.homologyMap
              (sheafHomComplex X L I).globalSectionsIso.hom 0 η))))) ≫
        (HomotopyCategory.quotient (SheafOfModules.{u} (ringSheaf X.O))
            (ComplexShape.up ℤ)).map
          ((shiftFunctorZero
            (CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
              ℤ).app I).hom :=
  rfl

/-- `sheafHomGlobalHomotopyCategoryHom` is natural in both complexes. -/
theorem sheafHomGlobalHomotopyCategoryHom_naturality
    {L L' I I' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (k : L' ⟶ L) (m : I ⟶ I')
    (η : (globalSectionsComplex X (sheafHomComplex X L I).obj).homology 0) :
    sheafHomGlobalHomotopyCategoryHom X L' I'
        (HomologicalComplex.homologyMap (globalSectionsComplexMap X (homMap X k m)) 0 η) =
      (HomotopyCategory.quotient (SheafOfModules.{u} (ringSheaf X.O))
          (ComplexShape.up ℤ)).map k ≫
        sheafHomGlobalHomotopyCategoryHom X L I η ≫
          (HomotopyCategory.quotient
            (SheafOfModules.{u} (ringSheaf X.O))
            (ComplexShape.up ℤ)).map m := by
  rw [sheafHomGlobalHomotopyCategoryHom_eq X L' I' _,
    sheafHomGlobalHomotopyCategoryHom_eq X L I η, homologyAddEquiv_globalSectionsIso_homMap]
  simp only [CohomologyClass.homAddEquiv_apply, toHom_cohomologyClassPrecomp,
    toHom_cohomologyClassPostcomp, Category.id_comp, Category.assoc]
  have hz := (shiftFunctorZero
    (CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
      ℤ).hom.naturality m
  simp only [Iso.app_hom, Functor.id_map] at hz ⊢
  rw [← Functor.map_comp, ← Functor.map_comp, hz]

/-- The isomorphism `sheafHomGlobalHomologyEquivDerivedCategoryHom` is
`sheafHomGlobalHomotopyCategoryHom` followed by the localization functor. -/
theorem sheafHomGlobalHomologyEquivDerivedCategoryHom_apply
    (L I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    [I.IsKInjective]
    (η : (globalSectionsComplex X (sheafHomComplex X L I).obj).homology 0) :
    sheafHomGlobalHomologyEquivDerivedCategoryHom X L I η =
      homotopyHomDerivedCategoryEquiv L I (sheafHomGlobalHomotopyCategoryHom X L I η) := rfl

/-- The isomorphism of `H⁰(Γ(C, SheafHom(L, I)))` with `Hom_{D(O)}(L, I)` is natural in `L` and `I`.
-/
@[stacks 0A94 "global sections, naturality"]
theorem sheafHomGlobalHomologyEquivDerivedCategoryHom_naturality
    {L L' I I' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    [I.IsKInjective] [I'.IsKInjective] (k : L' ⟶ L) (m : I ⟶ I')
    (η : (globalSectionsComplex X (sheafHomComplex X L I).obj).homology 0) :
    sheafHomGlobalHomologyEquivDerivedCategoryHom X L' I'
        (HomologicalComplex.homologyMap (globalSectionsComplexMap X (homMap X k m)) 0 η) =
      DerivedCategory.Q.map k ≫ sheafHomGlobalHomologyEquivDerivedCategoryHom X L I η ≫
        DerivedCategory.Q.map m := by
  rw [sheafHomGlobalHomologyEquivDerivedCategoryHom_apply X L' I' _,
    sheafHomGlobalHomotopyCategoryHom_naturality, homotopyHomDerivedCategoryEquiv_naturality,
    sheafHomGlobalHomologyEquivDerivedCategoryHom_apply X L I η]

end AlgebraicGeometry.RingedSite

end
