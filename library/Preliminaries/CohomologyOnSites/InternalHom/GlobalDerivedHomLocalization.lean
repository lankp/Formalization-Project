/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/GlobalDerivedHomLocalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHom
public import Preliminaries.CohomologyOnSites.InternalHom.IntoAKInjectiveComplexGlobalNaturality

/-!
# The morphism `Hom(F, G) ⟶ RHom(F, G)` in degree `0`

Let `(C, O)` be a ringed site, `F` and `G` complexes of `O`-modules, with `G` and `SheafHom(F, G)`
K-injective. On `H⁰` the morphism `Hom(F, G) ⟶ RHom(F, G)` is the map from `Hom(F, G)` in `K(O)` to
`Hom(F, G)` in `D(O)`. The assumption on `SheafHom(F, G)` holds if `F` is K-flat.

## Main results

* `AlgebraicGeometry.RingedSite.homComplexToGlobalDerivedHom_homology_zero`: this statement.
* `AlgebraicGeometry.RingedSite.homComplexToGlobalDerivedHom_homology_zero_of_isKFlat`: the case of
  a K-flat complex `F`.

## References

* [Stacks Project, Tag 0B6E](https://stacks.math.columbia.edu/tag/0B6E)
* [Stacks Project, Tag 08JA](https://stacks.math.columbia.edu/tag/08JA)
* [Stacks Project, Tag 0A96](https://stacks.math.columbia.edu/tag/0A96)
* [Stacks Project, Tag 0A8Z](https://stacks.math.columbia.edu/tag/0A8Z)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.ShortComplex CategoryTheory.Limits AlgebraicGeometry Opposite
open CochainComplex.HomComplex
open DCAG.Cohomology.ModuleSections
open DCAG.SheafOfModules.Tensor (ringSheaf)

namespace AlgebraicGeometry.RingedSite

universe v u

/-! ### Universe lifts -/

/-- The isomorphism from the homology of a short complex to the homology of its chosen left homology
data is the identity. -/
theorem homologyData_left_homologyIso {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    (S : ShortComplex C) [S.HasHomology] :
    S.homologyData.left.homologyIso = Iso.refl _ := by
  ext
  dsimp only [LeftHomologyData.homologyIso, ShortComplex.leftHomologyIso, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom]
  exact Iso.inv_hom_id _

/-- The morphism from the universe lift of the short complex `Dⁿ⁻¹ ⟶ Dⁿ ⟶ Dⁿ⁺¹` to this short
complex. -/
def uliftScHom (D : CochainComplex AddCommGrpCat.{u} ℤ) (n : ℤ) :
    (D.sc n).map AddCommGrpCat.uliftFunctor.{u, u} ⟶ D.sc n :=
  (HomologicalComplex.shortComplexFunctor AddCommGrpCat.{u} (ComplexShape.up ℤ) n).map
    (uliftComplexSelfIso D).hom

/-- The map on cycles and homology induced by `uliftScHom`. -/
def uliftLeftHomologyMapData (D : CochainComplex AddCommGrpCat.{u} ℤ) (n : ℤ) :
    LeftHomologyMapData (uliftScHom D n)
      ((D.sc n).homologyData.left.map AddCommGrpCat.uliftFunctor.{u, u})
      ((D.sc n).homologyData.left) where
  φK := AddCommGrpCat.ofHom (AddEquiv.ulift (α := (D.sc n).homologyData.left.K)).toAddMonoidHom
  φH := AddCommGrpCat.ofHom (AddEquiv.ulift (α := (D.sc n).homologyData.left.H)).toAddMonoidHom
  commi := by
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x; rfl
  commf' := by
    rw [LeftHomologyData.map_f']
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x; rfl
  commπ := by
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x; rfl

/-- On `Hⁿ` the isomorphism `uliftComplexSelfIso` is `uliftHomologyIso` followed by `ULift.down`. -/
theorem homologyMap_uliftComplexSelfIso_hom (D : CochainComplex AddCommGrpCat.{u} ℤ) (n : ℤ) :
    HomologicalComplex.homologyMap (uliftComplexSelfIso D).hom n =
      (uliftHomologyIso D n).hom ≫
        AddCommGrpCat.ofHom (AddEquiv.ulift (α := D.homology n)).toAddMonoidHom := by
  have h := (uliftLeftHomologyMapData D n).homologyMap_eq
  rwa [homologyData_left_homologyIso, Iso.refl_inv] at h

/-- On `Hⁿ` the inverse of `uliftComplexSelfIso`, followed by `uliftHomologyIso` and `ULift.down`,
is the identity. -/
theorem uliftHomologyIso_homologyMap_uliftComplexSelfIso_inv
    (D : CochainComplex AddCommGrpCat.{u} ℤ) (n : ℤ) (ζ : D.homology n) :
    AddEquiv.ulift ((uliftHomologyIso D n).hom
      (HomologicalComplex.homologyMap (uliftComplexSelfIso D).inv n ζ)) = ζ := by
  have key : HomologicalComplex.homologyMap (uliftComplexSelfIso D).inv n ≫
      HomologicalComplex.homologyMap (uliftComplexSelfIso D).hom n = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, Iso.inv_hom_id, HomologicalComplex.homologyMap_id]
  rw [homologyMap_uliftComplexSelfIso_hom] at key
  exact ConcreteCategory.congr_hom key ζ

variable (X : RingedSite.{u, u, u})

attribute [local instance] HasDerivedCategory.standard

/-- On `Hⁿ` the morphism `Hom(F, G) ⟶ Γ(C, SheafHom(F, G))`, followed by the identification of the
target with `Hom(F, G)`, is the identity. -/
theorem globalSectionsIso_homologyMap_cancel
    (F G : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (n : ℤ)
    (ζ : (F.HomComplex G).homology n) :
    AddEquiv.ulift ((uliftHomologyIso (F.HomComplex G) n).hom
      (HomologicalComplex.homologyMap (sheafHomComplex X F G).globalSectionsIso.hom n
        (HomologicalComplex.homologyMap ((uliftComplexSelfIso (F.HomComplex G)).inv ≫
          (sheafHomComplex X F G).globalSectionsIso.inv) n ζ))) = ζ := by
  simp only [← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyMap_comp,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [ConcreteCategory.comp_apply]
  exact uliftHomologyIso_homologyMap_uliftComplexSelfIso_inv _ _ _

/-! ### K-injective complexes -/

/-- For `G` and `SheafHom(F, G)` K-injective, `Hom(F, G) ⟶ RHom(F, G)` is the composite of
`Hom(F, G) ≅ Γ(C, SheafHom(F, G)) ≅ RΓ(C, SheafHom(F, G)) ≅ RHom(F, G)`. -/
theorem homComplexToGlobalDerivedHom_eq
    (F G : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    [G.IsKInjective]
    [((sheafHomComplex X F G).obj).IsKInjective] :
    homComplexToGlobalDerivedHom X F G =
      DerivedCategory.Q.map ((uliftComplexSelfIso (F.HomComplex G)).inv ≫
          (sheafHomComplex X F G).globalSectionsIso.inv) ≫
        (globalSectionsKInjectiveIso X ((sheafHomComplex X F G).obj)).hom ≫
          (derivedModuleGlobalSections X).map (derivedSheafHomComparison X F G).inv := rfl

/-- For `G` and `SheafHom(F, G)` K-injective, `Hom(F, G) ⟶ RHom(F, G) ≅ Γ(C, SheafHom(F, G))` is the
class of the isomorphism of complexes `Hom(F, G) ≅ Γ(C, SheafHom(F, G))`. -/
theorem homComplexToGlobalDerivedHom_comp
    (F G : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    [G.IsKInjective]
    [((sheafHomComplex X F G).obj).IsKInjective] :
    homComplexToGlobalDerivedHom X F G ≫
        ((derivedModuleGlobalSections X).map (derivedSheafHomComparison X F G).hom ≫
          (globalSectionsKInjectiveIso X ((sheafHomComplex X F G).obj)).inv) =
      DerivedCategory.Q.map ((uliftComplexSelfIso (F.HomComplex G)).inv ≫
        (sheafHomComplex X F G).globalSectionsIso.inv) := by
  refine (congrArg (fun f ↦ f ≫
      ((derivedModuleGlobalSections X).map (derivedSheafHomComparison X F G).hom ≫
        (globalSectionsKInjectiveIso X ((sheafHomComplex X F G).obj)).inv))
    (homComplexToGlobalDerivedHom_eq X F G)).trans ?_
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Iso.hom_inv_id, Category.comp_id]

/-- For `G` and `SheafHom(F, G)` K-injective, `Hom(F, G) ⟶ RHom(F, G)` is on `H⁰` given by the
isomorphism of complexes `Hom(F, G) ≅ Γ(C, SheafHom(F, G))`. -/
private theorem derivedHomGlobalSectionsComparison_homComplexToGlobalDerivedHom
    (F G : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    [G.IsKInjective] [((sheafHomComplex X F G).obj).IsKInjective]
    (η : ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
      (DerivedCategory.Q.obj (F.HomComplex G)) : Type u)) :
    (derivedHomGlobalSectionsComparison X F G).hom
        ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
          (homComplexToGlobalDerivedHom X F G) η) =
      HomologicalComplex.homologyMap ((uliftComplexSelfIso (F.HomComplex G)).inv ≫
          (sheafHomComplex X F G).globalSectionsIso.inv) 0
        (((DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} 0).app
          (F.HomComplex G)).hom η) :=
  (congrArg _ (ConcreteCategory.congr_hom
    (((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map_comp _ _).symm.trans
      (congrArg (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
        (homComplexToGlobalDerivedHom_comp X F G))) η)).trans
    (ConcreteCategory.congr_hom
      ((DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} 0).hom.naturality
        ((uliftComplexSelfIso (F.HomComplex G)).inv ≫
          (sheafHomComplex X F G).globalSectionsIso.inv)) η)

/-! ### The morphism in degree `0` -/

variable [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- For `G` and `SheafHom(F, G)` K-injective, the morphism `Hom(F, G) ⟶ RHom(F, G)` is on `H⁰` the
map from `Hom(F, G)` in `K(O)` to `Hom(F, G)` in `D(O)`. -/
theorem homComplexToGlobalDerivedHom_homology_zero
    (F G : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    [G.IsKInjective]
    [((sheafHomComplex X F G).obj).IsKInjective]
    (η : ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
      (DerivedCategory.Q.obj (F.HomComplex G)) : Type u)) :
    derivedSheafHomGlobalSectionsEquivOfKInjectiveHom X F G
        ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
          (homComplexToGlobalDerivedHom X F G) η) =
      homotopyHomDerivedCategoryEquiv F G
        ((𝟙 _ ≫ CohomologyClass.homAddEquiv (homologyAddEquiv F G 0
              (((DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} 0).app
                (F.HomComplex G)).hom η))) ≫
          (HomotopyCategory.quotient
              (SheafOfModules.{u} (ringSheaf X.O))
              (ComplexShape.up ℤ)).map
            ((shiftFunctorZero
              (CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
              ℤ).app
              G).hom) := by
  refine ((derivedSheafHomGlobalSectionsEquivOfKInjectiveHom_eq_comparison X F G _).trans
    (congrArg _ (derivedHomGlobalSectionsComparison_homComplexToGlobalDerivedHom X F G η))).trans ?_
  rw [sheafHomGlobalHomologyEquivDerivedCategoryHom_apply,
    sheafHomGlobalHomotopyCategoryHom_eq]
  congr 3
  exact congrArg (fun z ↦ CohomologyClass.homAddEquiv (homologyAddEquiv F G 0 z))
    (globalSectionsIso_homologyMap_cancel X F G 0 _)

/-- For `F` K-flat and `G` K-injective, the morphism `Hom(F, G) ⟶ RHom(F, G)` is on `H⁰` the map
from `Hom(F, G)` in `K(O)` to `Hom(F, G)` in `D(O)`. -/
theorem homComplexToGlobalDerivedHom_homology_zero_of_isKFlat
    (F G : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (hF : DCAG.SheafOfModules.IsKFlat X.O F) [G.IsKInjective]
    (η : ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
      (DerivedCategory.Q.obj (F.HomComplex G)) : Type u)) :
    derivedSheafHomGlobalSectionsEquivOfKFlat X F G hF
        ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
          (homComplexToGlobalDerivedHom X F G) η) =
      homotopyHomDerivedCategoryEquiv F G
        ((𝟙 _ ≫ CohomologyClass.homAddEquiv (homologyAddEquiv F G 0
              (((DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} 0).app
                (F.HomComplex G)).hom η))) ≫
          (HomotopyCategory.quotient
              (SheafOfModules.{u} (ringSheaf X.O))
              (ComplexShape.up ℤ)).map
            ((shiftFunctorZero
              (CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
              ℤ).app
              G).hom) :=
  have := isKInjective_sheafHomComplex_of_isKFlat X F G hF
  homComplexToGlobalDerivedHom_homology_zero X F G η

end AlgebraicGeometry.RingedSite

end
