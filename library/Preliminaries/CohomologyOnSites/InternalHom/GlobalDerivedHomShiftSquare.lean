/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/GlobalDerivedHomShiftSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomShiftCompatibility

/-!
# The map `Hom^•(F, G) ⟶ RHom_O(F, G)` and shifts

Let `(C, O)` be a ringed site, `F` a complex of `O`-modules and `G` a K-injective one. The map
`Hom^•(F, G) ⟶ RHom_O(F, G)` commutes with the shifts of `G`.

## Main results

* `AlgebraicGeometry.RingedSite.globalSectionsIso_inv_shift`: the isomorphism
  `Hom^•(F, G) ≅ Γ(C, SheafHom(F, G))` commutes with the shifts of `G`.
* `AlgebraicGeometry.RingedSite.homComplexToGlobalDerivedHom_shift`: so does the map
  `Hom^•(F, G) ⟶ RHom_O(F, G)`.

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

/-- The isomorphism from a complex of abelian groups to its lift to the same universe is natural. -/
theorem uliftComplexSelfIso_inv_naturality {D D' : CochainComplex AddCommGrpCat.{u} ℤ}
    (ψ : D ⟶ D') :
    ψ ≫ (uliftComplexSelfIso D').inv =
      (uliftComplexSelfIso D).inv ≫
        (AddCommGrpCat.uliftFunctor.{u, u}.mapHomologicalComplex (ComplexShape.up ℤ)).map ψ := by
  refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
  rfl

/-- The isomorphism from a complex of abelian groups to its lift to the same universe commutes with
shifts. -/
theorem uliftComplexSelfIso_shift_inv (D : CochainComplex AddCommGrpCat.{u} ℤ) (n : ℤ) :
    (uliftComplexSelfIso (D⟦n⟧)).inv =
      (CategoryTheory.shiftFunctor (CochainComplex AddCommGrpCat.{u} ℤ) n).map
          (uliftComplexSelfIso D).inv ≫
        ((AddCommGrpCat.uliftFunctor.{u, u}.mapHomologicalComplex
            (ComplexShape.up ℤ)).commShiftIso n).inv.app D := by
  refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
  rfl

/-- The isomorphism `Hom^•(F, G) ≅ Γ(C, SheafHom(F, G))` commutes with the shifts of `G`. -/
theorem globalSectionsIso_inv_shift
    (F G : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (n : ℤ) :
    (homComplexTargetShiftIso F G n).hom ≫
        ((uliftComplexSelfIso (F.HomComplex (G⟦n⟧))).inv ≫
          (sheafHomComplex X F (G⟦n⟧)).globalSectionsIso.inv) =
      (CategoryTheory.shiftFunctor (CochainComplex AddCommGrpCat.{u} ℤ) n).map
          ((uliftComplexSelfIso (F.HomComplex G)).inv ≫
            (sheafHomComplex X F G).globalSectionsIso.inv) ≫
        (globalSectionsComplexShiftIso X (sheafHomComplex X F G).obj n).inv ≫
          globalSectionsComplexMap X (sheafHomTargetShiftIso X (K := F) (M := G) n).hom := by
  rw [← Category.assoc, uliftComplexSelfIso_inv_naturality,
    uliftComplexSelfIso_shift_inv (F.HomComplex G) n, CategoryTheory.Functor.map_comp]
  simp only [Category.assoc]
  congr 1
  rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc, Category.assoc,
    globalSectionsIso_sheafHomTargetShiftIso X F G n, ← Category.assoc,
    ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp]

/-- The map `Γ(C, SheafHom(F, G)) ⟶ RΓ(C, SheafHom(F, G))` commutes with the shifts of `G`. -/
private lemma globalSectionsDerivedUnit_sheafHomTargetShiftIso
    (F G : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) (n : ℤ) :
    DerivedCategory.Q.map ((globalSectionsComplexShiftIso X (sheafHomComplex X F G).obj n).inv ≫
          globalSectionsComplexMap X (sheafHomTargetShiftIso X (K := F) (M := G) n).hom) ≫
        globalSectionsDerivedUnit X (sheafHomComplex X F (G⟦n⟧)).obj ≫
          (derivedModuleGlobalSections X).map
              (DerivedCategory.Q.map (sheafHomTargetShiftIso X (K := F) (M := G) n).inv) ≫
            (derivedModuleGlobalSections X).map
                ((DerivedCategory.Q.commShiftIso n).hom.app (sheafHomComplex X F G).obj) ≫
              ((derivedModuleGlobalSections X).commShiftIso n).hom.app _ =
      (DerivedCategory.Q.commShiftIso n).hom.app
          (globalSectionsComplex X (sheafHomComplex X F G).obj) ≫
        (globalSectionsDerivedUnit X (sheafHomComplex X F G).obj)⟦n⟧' := by
  have h := globalSectionsDerivedUnit_naturality X
    (sheafHomTargetShiftIso X (K := F) (M := G) n).hom
  rw [CategoryTheory.Functor.map_comp, Category.assoc, reassoc_of% h, ← Functor.map_comp_assoc,
    ← DerivedCategory.Q.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, Category.id_comp, ← globalSectionsDerivedUnit_shift,
    ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- Let `G` be K-injective. The map `RΓ(C, SheafHom(F, G)) ⟶ RΓ(C, RSheafHom(F, G))` commutes with
the shifts of `G`. -/
private lemma derivedModuleGlobalSections_map_sheafHomComplexUnit_shift
    (F G : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) [G.IsKInjective] (n : ℤ) :
    (derivedModuleGlobalSections X).map (sheafHomComplexUnit X F (G⟦n⟧)) ≫
        (derivedModuleGlobalSections X).map
            (derivedSheafHomTargetShiftIsoOfKInjective X F G n).hom ≫
          ((derivedModuleGlobalSections X).commShiftIso n).hom.app _ =
      (derivedModuleGlobalSections X).map
          (DerivedCategory.Q.map (sheafHomTargetShiftIso X (K := F) (M := G) n).inv) ≫
        (derivedModuleGlobalSections X).map
            ((DerivedCategory.Q.commShiftIso n).hom.app (sheafHomComplex X F G).obj) ≫
          ((derivedModuleGlobalSections X).commShiftIso n).hom.app _ ≫
            ((derivedModuleGlobalSections X).map (sheafHomComplexUnit X F G))⟦n⟧' := by
  rw [← Functor.map_comp_assoc, sheafHomComplexUnit_derivedSheafHomTargetShiftIsoOfKInjective,
    ← CategoryTheory.Functor.commShiftIso_hom_naturality]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]

/-- Let `G` be K-injective. The map `Hom^•(F, G) ⟶ RHom_O(F, G)` commutes with the shifts of `G`. -/
theorem homComplexToGlobalDerivedHom_shift
    (F G : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    [G.IsKInjective] (n : ℤ) :
    DerivedCategory.Q.map (homComplexTargetShiftIso F G n).hom ≫
        homComplexToGlobalDerivedHom X F (G⟦n⟧) ≫
          (derivedModuleGlobalSections X).map
              (derivedSheafHomTargetShiftIsoOfKInjective X F G n).hom ≫
            ((derivedModuleGlobalSections X).commShiftIso n).hom.app
              (((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj F))).obj
                (DerivedCategory.Q.obj G)) =
      (DerivedCategory.Q.commShiftIso n).hom.app (F.HomComplex G) ≫
        (CategoryTheory.shiftFunctor (DerivedCategory AddCommGrpCat.{u}) n).map
          (homComplexToGlobalDerivedHom X F G) := by
  have h₁ : DerivedCategory.Q.map (homComplexTargetShiftIso F G n).hom ≫
        DerivedCategory.Q.map ((uliftComplexSelfIso (F.HomComplex (G⟦n⟧))).inv ≫
          (sheafHomComplex X F (G⟦n⟧)).globalSectionsIso.inv) = _ :=
    (DerivedCategory.Q.map_comp _ _).symm.trans <|
      (congrArg DerivedCategory.Q.map (globalSectionsIso_inv_shift X F G n)).trans
        (DerivedCategory.Q.map_comp _ _)
  have h₄ := CategoryTheory.Functor.commShiftIso_hom_naturality DerivedCategory.Q
    ((uliftComplexSelfIso (F.HomComplex G)).inv ≫ (sheafHomComplex X F G).globalSectionsIso.inv) n
  simp only [homComplexToGlobalDerivedHom, globalDerivedHom, Functor.comp_obj,
    Functor.whiskeringRight_obj_obj, Category.assoc]
  rw [reassoc_of% h₁, derivedModuleGlobalSections_map_sheafHomComplexUnit_shift,
    reassoc_of% globalSectionsDerivedUnit_sheafHomTargetShiftIso X F G n, reassoc_of% h₄]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]

end AlgebraicGeometry.RingedSite

end
