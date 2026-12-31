/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/GlobalDerivedHomShiftCompatibility.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomShift
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHom
public import Preliminaries.MoreOnAlgebra.HomComplex.TargetShift

/-!
# The canonical map to the global derived Hom and the shift

Let `(C, O)` be a ringed site. The canonical map `Hom^•(F, G) ⟶ RHom(F, G)` is composed of the
description of the global sections of `SheafHom(F, G)`, of the map from global sections to derived
global sections and of the map `SheafHom(F, G) ⟶ RSheafHom(F, G)`. This file proves that each of
them is compatible with the shift of `G`.

## Main results

* `AlgebraicGeometry.RingedSite.sheafHomComplexUnit_derivedSheafHomTargetShiftIsoOfKInjective`,
  `AlgebraicGeometry.RingedSite.globalSectionsIso_sheafHomTargetShiftIso`,
  `AlgebraicGeometry.RingedSite.globalSectionsDerivedUnit_shift`: the three compatibilities.
* `AlgebraicGeometry.RingedSite.derivedSheafHomTargetShiftIso_hom_eq`: the isomorphism
  `RSheafHom(K, L[n]) ≅ RSheafHom(K, L)[n]` in terms of any complexes that represent `K` and `L`.

## References

* [Stacks Project, Tag 0A8Z](https://stacks.math.columbia.edu/tag/0A8Z)
* [Stacks Project, Tag 0A97](https://stacks.math.columbia.edu/tag/0A97)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex DerivedCategory Opposite
open DCAG.Cohomology.ModuleSections
open DCAG.SheafOfModules.Tensor (ringSheaf)

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u}) (F G H : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)

/-- For K-injective `G`, the map `SheafHom(F, G) ⟶ RSheafHom(F, G)` is compatible with the shift of
`G`. -/
theorem sheafHomComplexUnit_derivedSheafHomTargetShiftIsoOfKInjective [G.IsKInjective] (n : ℤ) :
    sheafHomComplexUnit X F (G⟦n⟧) ≫ (derivedSheafHomTargetShiftIsoOfKInjective X F G n).hom =
      Q.map (sheafHomTargetShiftIso X (K := F) (M := G) n).inv ≫
        (Q.commShiftIso n).hom.app (sheafHomComplex X F G).obj ≫
          (sheafHomComplexUnit X F G)⟦n⟧' := by
  rw [sheafHomComplexUnit_eq_derivedSheafHomComparison_inv,
    sheafHomComplexUnit_eq_derivedSheafHomComparison_inv,
    derivedSheafHomTargetShiftIsoOfKInjective_hom, Iso.inv_hom_id_assoc]

/-- The isomorphism `Γ(C, H[n]) ≅ Γ(C, H)[n]`. -/
def globalSectionsComplexShiftIso (n : ℤ) :
    globalSectionsComplex X (H⟦n⟧) ≅ (globalSectionsComplex X H)⟦n⟧ :=
  (((moduleGlobalSections X).mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).app H

/-- `globalSectionsComplexShiftIso` is the identity in each degree. -/
@[simp]
theorem globalSectionsComplexShiftIso_hom_f (n i : ℤ) :
    (globalSectionsComplexShiftIso X H n).hom.f i = 𝟙 _ := rfl

/-- The inverse of `globalSectionsComplexShiftIso` is the identity in each degree. -/
@[simp]
theorem globalSectionsComplexShiftIso_inv_f (n i : ℤ) :
    (globalSectionsComplexShiftIso X H n).inv.f i = 𝟙 _ := rfl

/-- The components of the cochain of degree `n` that belongs to the image of a global section `s` of
`SheafHom(F, G)^{n + a}` in `SheafHom(F, G[a])^n` are those of the cochain of `s`. -/
private lemma globalSectionsIso_sheafHomTargetShiftIso_v (a n p q : ℤ) (hpq : p + n = q)
    (s : (globalSectionsComplex X (sheafHomComplex X F G).obj).X (n + a)) :
    (AddCommGrpCat.Hom.hom ((sheafHomComplex X F (G⟦a⟧)).globalSectionsIso.hom.f n)
        (AddCommGrpCat.Hom.hom ((globalSectionsComplexMap X
          (sheafHomTargetShiftIso X (K := F) (M := G) a).hom).f n) s)).down.v p q hpq =
      (AddCommGrpCat.Hom.hom ((sheafHomComplex X F G).globalSectionsIso.hom.f (n + a))
        s).down.v p (q + a) (by lia) := by
  refine sheafOfModules_hom_ext_apply fun U x ↦ ?_
  obtain ⟨U⟩ := U
  refine (sheafHomComplex_globalSectionsIso_v_app X F (G⟦a⟧) n p q hpq _ U x).trans <|
    Eq.trans ?_ (sheafHomComplex_globalSectionsIso_v_app X F G (n + a) p (q + a) _ s U x).symm
  have h := (congrArg (fun c : Cochain (restrictComplex X F U) (restrictComplex X (G⟦a⟧) U) n ↦
      c.v p q hpq) (sectionsEquiv_sheafHomTargetShiftIso_hom X (K := F) (M := G) a n U
        (show ((((sheafHomComplex X F G).obj)⟦a⟧).X n).val.obj (op U) from s.val (op U)))).trans
    (cochainTargetShift_v X U a (n + a) n (by lia) _ p q hpq)
  exact congrArg (fun f : (F.X p).over U ⟶ (G.X (q + a)).over U ↦
    f.val.app (op (Over.mk (𝟙 U))) x) h

/-- The isomorphism `Γ(C, SheafHom(F, G)) ≅ Hom^•(F, G)` is compatible with the shift of `G`. -/
theorem globalSectionsIso_sheafHomTargetShiftIso (a : ℤ) :
    (globalSectionsComplexShiftIso X (sheafHomComplex X F G).obj a).inv ≫
        globalSectionsComplexMap X (sheafHomTargetShiftIso X (K := F) (M := G) a).hom ≫
          (sheafHomComplex X F (G⟦a⟧)).globalSectionsIso.hom =
      (shiftFunctor (CochainComplex AddCommGrpCat.{u} ℤ) a).map
          (sheafHomComplex X F G).globalSectionsIso.hom ≫
        ((AddCommGrpCat.uliftFunctor.{u, u}.mapHomologicalComplex
            (ComplexShape.up ℤ)).commShiftIso a).inv.app (F.HomComplex G) ≫
          (AddCommGrpCat.uliftFunctor.{u, u}.mapHomologicalComplex (ComplexShape.up ℤ)).map
            (homComplexTargetShiftIso F G a).hom := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ConcreteCategory.hom_ext _ _ fun s ↦
    ULift.ext (Cochain.ext _ _ fun p q hpq ↦ ?_)
  refine (globalSectionsIso_sheafHomTargetShiftIso_v X F G a n p q hpq s).trans <|
    Eq.trans ?_ (Cochain.rightShift_v (AddCommGrpCat.Hom.hom
      ((sheafHomComplex X F G).globalSectionsIso.hom.f (n + a)) s).down a n rfl p q hpq (q + a)
        (by lia)).symm
  exact (Category.comp_id _).symm

/-- The map from global sections to derived global sections commutes with shifts. -/
theorem commShiftCore_globalSectionsDerivedUnitNatTrans (n : ℤ) :
    NatTrans.CommShiftCore (globalSectionsDerivedUnitNatTrans X) n := by
  constructor
  ext H
  have p1 := NatTrans.shift_app_comm (Functor.whiskerLeft
    ((moduleGlobalSections X).mapHomologicalComplex (ComplexShape.up ℤ))
    (quotientCompQhIso AddCommGrpCat.{u}).inv) n H
  have p2 := NatTrans.shift_app_comm (Functor.whiskerRight
    (((moduleGlobalSections X).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv) Qh) n H
  have p3 := NatTrans.shift_app_comm (Functor.whiskerLeft
    (HomotopyCategory.quotient (SheafOfModules.{u} (ringSheaf X.O)) (ComplexShape.up ℤ))
    (derivedModuleGlobalSectionsUnit X)) n H
  have p4 := NatTrans.shift_app_comm (Functor.whiskerRight
    (quotientCompQhIso (SheafOfModules.{u} (ringSheaf X.O))).hom
    (derivedModuleGlobalSections X)) n H
  simp only [globalSectionsDerivedUnitNatTrans, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.commShiftIso_comp_hom_app, Functor.comp_obj,
    Functor.comp_map, CategoryTheory.Functor.map_comp, Category.assoc] at p1 p2 p3 p4 ⊢
  rw [reassoc_of% p1, reassoc_of% p2, reassoc_of% p3, p4]

/-- The map `Γ(C, H) ⟶ RΓ(C, H)` is compatible with the shift of `H`. -/
theorem globalSectionsDerivedUnit_shift (n : ℤ) :
    Q.map (globalSectionsComplexShiftIso X H n).hom ≫
        (Q.commShiftIso n).hom.app (globalSectionsComplex X H) ≫
          (globalSectionsDerivedUnit X H)⟦n⟧' =
      globalSectionsDerivedUnit X (H⟦n⟧) ≫
        (derivedModuleGlobalSections X).map ((Q.commShiftIso n).hom.app H) ≫
          ((derivedModuleGlobalSections X).commShiftIso n).hom.app (Q.obj H) := by
  have h := NatTrans.CommShiftCore.shift_app_comm (globalSectionsDerivedUnitNatTrans X)
    (commShiftCore_globalSectionsDerivedUnitNatTrans X n) H
  simp only [globalSectionsDerivedUnitNatTrans_app, Functor.commShiftIso_comp_hom_app,
    Functor.comp_obj, Category.assoc] at h
  exact h

variable {F G} in
/-- If `F` represents `K` and the K-injective complex `G` represents `L`, then the isomorphism
`RSheafHom(K, L[n]) ≅ RSheafHom(K, L)[n]` is the isomorphism `SheafHom(F, G[n]) ≅ SheafHom(F, G)[n]`
on classes. -/
theorem derivedSheafHomTargetShiftIso_hom_eq [G.IsKInjective]
    {K L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))} (eK : Q.obj F ≅ K)
    (eL : Q.obj G ≅ L) (n : ℤ) :
    (derivedSheafHomTargetShiftIso X K L n).hom =
      (derivedSheafHomObjectsModelIso X eK (shiftModelIso X eL n)).hom ≫
        (derivedSheafHomTargetShiftIsoOfKInjective X F G n).hom ≫
          (derivedSheafHomObjectsModelIso X eK eL).inv⟦n⟧' := by
  obtain ⟨a, ha⟩ := exists_Q_map_eq_of_isKInjective X
    (eK.hom ≫ 𝟙 K ≫ (kInjectiveModelIso X K).inv)
  obtain ⟨b, hb⟩ := exists_Q_map_eq_of_isKInjective X
    ((kInjectiveModelIso X L).hom ≫ 𝟙 L ≫ eL.inv)
  have h₁ := derivedSheafHomObjectsModelIso_hom_naturality X _ _ _ _ (𝟙 K) ((𝟙 L)⟦n⟧') a (b⟦n⟧') ha
    (Q_map_shift_eq X _ _ (𝟙 L) b hb n)
  have h₃ := derivedSheafHomObjectsModelIso_inv_naturality X _ _ _ _ (𝟙 K) (𝟙 L) a b ha hb
  simp only [op_id, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id,
    Category.id_comp] at h₁ h₃
  rw [h₁]
  simp only [Category.assoc]
  rw [reassoc_of% derivedSheafHomTargetShiftIsoOfKInjective_hom_naturality X a b n,
    ← Functor.map_comp, h₃]
  simp only [derivedSheafHomTargetShiftIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]

/-- `derivedSheafHomTargetShiftIso` on the classes of `F` and of a K-injective complex `G`. -/
theorem derivedSheafHomTargetShiftIso_eq_ofKInjective [G.IsKInjective] (n : ℤ) :
    (((derivedSheafHomBifunctor X).map (𝟙 (Q.obj F)).op).app ((Q.obj G)⟦n⟧) ≫
          ((derivedSheafHomBifunctor X).obj (op (Q.obj F))).map ((Q.commShiftIso n).inv.app G)) ≫
        (derivedSheafHomTargetShiftIsoOfKInjective X F G n).hom =
      (derivedSheafHomTargetShiftIso X (Q.obj F) (Q.obj G) n).hom := by
  rw [derivedSheafHomTargetShiftIso_hom_eq X (Iso.refl _) (Iso.refl _) n]
  simp [derivedSheafHomObjectsModelIso]

end AlgebraicGeometry.RingedSite

end
