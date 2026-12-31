/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/
DerivedSectionsOverAnObjectNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsNaturality
import Preliminaries.Tags.StacksAttribute

/-!
# The cohomology of `RSheafHom` over an object in degree `0` is natural

Let `(C, O)` be a ringed site, `U ∈ C` and `L`, `M ∈ D(O)`. The isomorphism
`H⁰(U, RSheafHom(L, M)) ≅ Hom(L|_U, M|_U)` is natural in `L` and `M`.

## Main results

* `AlgebraicGeometry.RingedSite.derivedSheafHomSectionsEquiv_naturality`: this statement.

## References

* [Stacks Project, Tag 08JA](https://stacks.math.columbia.edu/tag/08JA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.Cohomology.ModuleSections
open DCAG.SheafOfModules.Tensor (ringSheaf)
open DCAG.Cohomology.Localization (derivedSectionsOverObject)

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u}) (U : X.C)

/-- The isomorphism `H⁰(U, RSheafHom(A, I)) ≅ H⁰(Γ(U, SheafHom(A, I)))` is natural for morphisms of
complexes. -/
theorem derivedSheafHomSectionsHomologyIso_naturality
    {A A' I I' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    [I.IsKInjective] [I'.IsKInjective]
    [((sheafHomComplex X A I).obj).IsKInjective]
    [((sheafHomComplex X A' I').obj).IsKInjective] (k : A' ⟶ A) (m : I ⟶ I') :
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
          ((derivedSectionsOverObject X U).map
            (((derivedSheafHomBifunctor X).map (DerivedCategory.Q.map k).op).app
                (DerivedCategory.Q.obj I) ≫
              ((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A'))).map
                (DerivedCategory.Q.map m))) ≫
        (derivedSheafHomSectionsHomologyIso X U A' I').hom =
      (derivedSheafHomSectionsHomologyIso X U A I).hom ≫
        HomologicalComplex.homologyMap (sectionComplexMap X U (homMap X k m)) 0 := by
  have h₁ := (derivedSectionsOverObject X U).map_commSq
    ⟨(Category.assoc _ _ _).trans (derivedSheafHomComparison_naturality X k m)⟩
  have h₂ : (derivedSectionsOverObject X U).map (DerivedCategory.Q.map (homMap X k m)) ≫
        (sectionsKInjectiveIso X U ((sheafHomComplex X A' I').obj)).inv =
      (sectionsKInjectiveIso X U ((sheafHomComplex X A I).obj)).inv ≫
        DerivedCategory.Q.map (sectionComplexMap X U (homMap X k m)) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (sectionsKInjectiveIso_naturality X U _ _ (homMap X k m)).symm
  exact (((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map_commSq
    (h₁.vert_comp ⟨h₂⟩)).vert_comp
      ⟨(DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} 0).hom.naturality
        (sectionComplexMap X U (homMap X k m))⟩).w

/-- The isomorphism `H⁰(U, RSheafHom(A, I)) ≅ Hom(A|_U, I|_U)`, for `I` and `SheafHom(A, I)`
K-injective, is natural for morphisms of complexes. -/
theorem derivedSheafHomSectionsEquivOfKInjectiveHom_naturality
    {A A' I I' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    [I.IsKInjective] [I'.IsKInjective]
    [((sheafHomComplex X A I).obj).IsKInjective]
    [((sheafHomComplex X A' I').obj).IsKInjective] (k : A' ⟶ A) (m : I ⟶ I')
    (x : ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
      ((derivedSectionsOverObject X U).obj
        (((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A))).obj
          (DerivedCategory.Q.obj I))) : Type u)) :
    derivedSheafHomSectionsEquivOfKInjectiveHom X U A' I'
        ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
          ((derivedSectionsOverObject X U).map
            (((derivedSheafHomBifunctor X).map (DerivedCategory.Q.map k).op).app
                (DerivedCategory.Q.obj I) ≫
              ((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A'))).map
                (DerivedCategory.Q.map m))) x) =
      DerivedCategory.Q.map (restrictComplexMap X U k) ≫
        derivedSheafHomSectionsEquivOfKInjectiveHom X U A I x ≫
          DerivedCategory.Q.map (restrictComplexMap X U m) := by
  rw [derivedSheafHomSectionsEquivOfKInjectiveHom_apply,
    derivedSheafHomSectionsEquivOfKInjectiveHom_apply,
    ← sheafHomSectionHomologyEquivDerivedCategoryHom_naturality]
  exact congrArg _ (ConcreteCategory.congr_hom
    (derivedSheafHomSectionsHomologyIso_naturality X U k m) x)

variable [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [PreservesFiniteLimits (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U)]
  [PreservesFiniteColimits (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U)]

/-- The isomorphism `H⁰(U, RSheafHom(A, I)) ≅ Hom(A|_U, I|_U)` for `A` K-flat and `I` K-injective,
where `A|_U` and `I|_U` are the values of the functor `D(O) ⥤ D(O_U)`. -/
private def modelEquiv (A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (hA : DCAG.SheafOfModules.IsKFlat X.O A) (hI : I.IsKInjective)
    (x : (derivedSectionsOverObject X U ⋙ DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
      (((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A))).obj
        (DerivedCategory.Q.obj I))) :
    (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapDerivedCategory.obj
        (DerivedCategory.Q.obj A) ⟶
      (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapDerivedCategory.obj
        (DerivedCategory.Q.obj I) :=
  (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapDerivedCategoryFactors.hom.app A ≫
    derivedSheafHomSectionsEquivOfKFlat X U A I hA x ≫
      (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapDerivedCategoryFactors.inv.app I

/-- `modelEquiv` is natural for morphisms of complexes. -/
private theorem modelEquiv_naturality
    {A A' I I' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (hA : DCAG.SheafOfModules.IsKFlat X.O A) (hA' : DCAG.SheafOfModules.IsKFlat X.O A')
    (hI : I.IsKInjective) (hI' : I'.IsKInjective) (k : A' ⟶ A) (m : I ⟶ I')
    (x : (derivedSectionsOverObject X U ⋙ DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
      (((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A))).obj
        (DerivedCategory.Q.obj I))) :
    modelEquiv X U A' I' hA' hI'
        ((derivedSectionsOverObject X U ⋙ DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
          (((derivedSheafHomBifunctor X).map (DerivedCategory.Q.map k).op).app
              (DerivedCategory.Q.obj I) ≫
            ((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A'))).map
              (DerivedCategory.Q.map m)) x) =
      (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapDerivedCategory.map
          (DerivedCategory.Q.map k) ≫ modelEquiv X U A I hA hI x ≫
        (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapDerivedCategory.map
          (DerivedCategory.Q.map m) := by
  have := isKInjective_sheafHomComplex_of_isKFlat X A I hA
  have := isKInjective_sheafHomComplex_of_isKFlat X A' I' hA'
  have hk := (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapDerivedCategoryFactors.hom
    |>.naturality k
  have hm := (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapDerivedCategoryFactors.inv
    |>.naturality m
  have h := derivedSheafHomSectionsEquivOfKInjectiveHom_naturality X U k m x
  dsimp only [Functor.comp_map] at hk hm
  dsimp only [modelEquiv]
  refine (congrArg (fun t ↦ _ ≫ t ≫ _) h).trans ?_
  simp only [Category.assoc]
  rw [← hm]
  exact ((reassoc_of% hk) _).symm

private lemma comp_comp_comp_comp_assoc {C : Type*} [Category* C] {Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ : C}
    (a : Y₀ ⟶ Y₁) (b : Y₁ ⟶ Y₂) (h : Y₂ ⟶ Y₃) (c : Y₃ ⟶ Y₄) (d : Y₄ ⟶ Y₅) :
    ((a ≫ b) ≫ h) ≫ c ≫ d = a ≫ (b ≫ h ≫ c) ≫ d := by
  simp only [Category.assoc]

/-- `derivedSheafHomSectionsEquiv` in terms of the chosen representatives. -/
private theorem derivedSheafHomSectionsEquiv_apply
    (L M : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)))
    (x : ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
      ((derivedSectionsOverObject X U).obj
        (((derivedSheafHomBifunctor X).obj (op L)).obj M)) : Type u)) :
    derivedSheafHomSectionsEquiv X U L M x =
      (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapDerivedCategory.map
          (kFlatModelIso X L).inv ≫
        modelEquiv X U (kFlatModel X L) (kInjectiveModel X M) (isKFlat_kFlatModel X L) inferInstance
          ((derivedSectionsOverObject X U ⋙
            DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
              (derivedSheafHomObjectsModelIso X (kFlatModelIso X L) (kInjectiveModelIso X M)).hom
                x) ≫
          (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapDerivedCategory.map
            (kInjectiveModelIso X M).hom :=
  comp_comp_comp_comp_assoc
    ((SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapDerivedCategory.map
      (kFlatModelIso X L).inv)
    ((SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapDerivedCategoryFactors.hom.app _) _
    ((SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapDerivedCategoryFactors.inv.app _)
    ((SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapDerivedCategory.map
      (kInjectiveModelIso X M).hom)

/-- The isomorphism `H⁰(U, RSheafHom(L, M)) ≅ Hom(L|_U, M|_U)` is natural in `L` and `M`. -/
@[stacks 08JA "sections over an object, naturality in both variables"]
theorem derivedSheafHomSectionsEquiv_naturality
    {L L' M M' : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    (φ : L' ⟶ L) (ψ : M ⟶ M')
    (x : ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
      ((derivedSectionsOverObject X U).obj
        (((derivedSheafHomBifunctor X).obj (op L)).obj M)) : Type u)) :
    derivedSheafHomSectionsEquiv X U L' M'
        ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
          ((derivedSectionsOverObject X U).map
            (((derivedSheafHomBifunctor X).map φ.op).app M ≫
              ((derivedSheafHomBifunctor X).obj (op L')).map ψ)) x) =
      (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapDerivedCategory.map φ ≫
        derivedSheafHomSectionsEquiv X U L M x ≫
          (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapDerivedCategory.map ψ := by
  rw [derivedSheafHomSectionsEquiv_apply, derivedSheafHomSectionsEquiv_apply]
  exact naturality_of_representatives X
    (derivedSectionsOverObject X U ⋙ DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0)
    (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapDerivedCategory (modelEquiv X U)
    (modelEquiv_naturality X U) (isKFlat_kFlatModel X L) (isKFlat_kFlatModel X L')
    inferInstance inferInstance _ _ _ _ φ ψ x

end AlgebraicGeometry.RingedSite

end
