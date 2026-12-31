/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/GlobalDerivedHomCanonicalNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomShiftSquare

/-!
# Naturality of `Hom(F, G) ⟶ RHom(F, G)`

Let `(C, O)` be a ringed site. The canonical morphisms from the complexes `SheafHom(F, G)` and
`Hom(F, G)` to `RSheafHom(F, G)` and `RHom(F, G)` are natural in the complexes `F` and `G`.

## Main results

* `AlgebraicGeometry.RingedSite.sheafHomComplexUnit_naturality`: the statement for `SheafHom`.
* `AlgebraicGeometry.RingedSite.homComplexToGlobalDerivedHom_naturality`: the statement for `Hom`.

## References

* [Stacks Project, Tag 0A8Z](https://stacks.math.columbia.edu/tag/0A8Z)
* [Stacks Project, Tag 0B6E](https://stacks.math.columbia.edu/tag/0B6E)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.Cohomology.ModuleSections CochainComplex.HomComplex
open DCAG.SheafOfModules.Tensor (ringSheaf)

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u})

/-- The morphism `SheafHom(F, G) ⟶ RSheafHom(F, G)` in `D(O)` is natural in the complexes `F` and
`G`. -/
theorem sheafHomComplexUnit_naturality
    {F F' G G' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (k : F' ⟶ F) (m : G ⟶ G') :
    DerivedCategory.Q.map (homMap X k m) ≫ sheafHomComplexUnit X F' G' =
      sheafHomComplexUnit X F G ≫
        (((derivedSheafHomBifunctor X).map (DerivedCategory.Q.map k).op).app
            (DerivedCategory.Q.obj G) ≫
          ((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj F'))).map
            (DerivedCategory.Q.map m)) := by
  have hres : (derivedSheafHomResolutionComparison X F G).inv ≫
      (((derivedSheafHomBifunctor X).map (DerivedCategory.Q.map k).op).app
          (DerivedCategory.Q.obj G) ≫
        ((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj F'))).map
          (DerivedCategory.Q.map m)) =
      DerivedCategory.Q.map (homMap X k ((kInjectiveResolution X).map m)) ≫
        (derivedSheafHomResolutionComparison X F' G').inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, Category.assoc,
      derivedSheafHomResolutionComparison_naturality X k m]
  rw [sheafHomComplexUnit, sheafHomComplexUnit, Category.assoc, hres,
    ← CategoryTheory.Functor.map_comp_assoc, ← CategoryTheory.Functor.map_comp_assoc,
    homMap_comp, homMap_comp, Category.id_comp, Category.comp_id]
  have hnat : (kInjectiveAugmentation X).app G ≫ (kInjectiveResolution X).map m =
      m ≫ (kInjectiveAugmentation X).app G' :=
    ((kInjectiveAugmentation X).naturality m).symm
  rw [hnat]

/-- The isomorphism of `Hom(F, G)` with the global sections of `SheafHom(F, G)` is natural in the
complexes `F` and `G`. -/
private theorem homComplexMap_comp_globalSectionsIso_inv
    {F F' G G' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (k : F' ⟶ F) (m : G ⟶ G') :
    homComplexMap k m ≫ ((uliftComplexSelfIso (F'.HomComplex G')).inv ≫
        (sheafHomComplex X F' G').globalSectionsIso.inv) =
      ((uliftComplexSelfIso (F.HomComplex G)).inv ≫
          (sheafHomComplex X F G).globalSectionsIso.inv) ≫
        globalSectionsComplexMap X (homMap X k m) := by
  rw [← Category.assoc, uliftComplexSelfIso_inv_naturality, Category.assoc, Category.assoc]
  congr 1
  rw [Iso.comp_inv_eq, Category.assoc, globalSectionsIso_homMap X k m,
    Iso.inv_hom_id_assoc]

/-- The morphism `Hom(A, B) ⟶ RHom(A, B)` as a composite of three. -/
private theorem homComplexToGlobalDerivedHom_eq_comp
    (A B : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) :
    homComplexToGlobalDerivedHom X A B =
      DerivedCategory.Q.map ((uliftComplexSelfIso (A.HomComplex B)).inv ≫
          (sheafHomComplex X A B).globalSectionsIso.inv) ≫
        globalSectionsDerivedUnit X (sheafHomComplex X A B).obj ≫
          (derivedModuleGlobalSections X).map (sheafHomComplexUnit X A B) :=
  rfl

/-- The morphism `Hom(F, G) ⟶ RHom(F, G)` is natural in the complexes `F` and `G`. -/
theorem homComplexToGlobalDerivedHom_naturality
    {F F' G G' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (k : F' ⟶ F) (m : G ⟶ G') :
    DerivedCategory.Q.map (homComplexMap k m) ≫ homComplexToGlobalDerivedHom X F' G' =
      homComplexToGlobalDerivedHom X F G ≫
        (derivedModuleGlobalSections X).map
          (((derivedSheafHomBifunctor X).map (DerivedCategory.Q.map k).op).app
              (DerivedCategory.Q.obj G) ≫
            ((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj F'))).map
              (DerivedCategory.Q.map m)) := by
  have h1 : DerivedCategory.Q.map (homComplexMap k m) ≫
        DerivedCategory.Q.map ((uliftComplexSelfIso (F'.HomComplex G')).inv ≫
          (sheafHomComplex X F' G').globalSectionsIso.inv) =
      DerivedCategory.Q.map ((uliftComplexSelfIso (F.HomComplex G)).inv ≫
          (sheafHomComplex X F G).globalSectionsIso.inv) ≫
        DerivedCategory.Q.map (globalSectionsComplexMap X (homMap X k m)) := by
    rw [← CategoryTheory.Functor.map_comp, homComplexMap_comp_globalSectionsIso_inv X k m,
      CategoryTheory.Functor.map_comp]
  have h3 : (derivedModuleGlobalSections X).map
        (DerivedCategory.Q.map (homMap X k m)) ≫
      (derivedModuleGlobalSections X).map (sheafHomComplexUnit X F' G') =
      (derivedModuleGlobalSections X).map (sheafHomComplexUnit X F G) ≫
        (derivedModuleGlobalSections X).map
          (((derivedSheafHomBifunctor X).map (DerivedCategory.Q.map k).op).app
              (DerivedCategory.Q.obj G) ≫
            ((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj F'))).map
              (DerivedCategory.Q.map m)) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      sheafHomComplexUnit_naturality X k m]
  dsimp only [globalDerivedHom, Functor.comp_obj, Functor.whiskeringRight_obj_obj]
  simp only [homComplexToGlobalDerivedHom_eq_comp, Category.assoc]
  rw [reassoc_of% h1,
    reassoc_of% (globalSectionsDerivedUnit_naturality X (homMap X k m)),
    h3]

end AlgebraicGeometry.RingedSite

end
