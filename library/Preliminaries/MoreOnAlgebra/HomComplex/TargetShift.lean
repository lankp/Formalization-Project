/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/HomComplex/TargetShiftDegree.lean
StacksFrontier/Homology/HomComplex/TargetShiftIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom

/-!
# The Hom complex into a shifted complex

Let `K` and `L` be cochain complexes in a preadditive category.  The shift of the Hom complex is the
Hom complex into the shift, `Hom^•(K, L)[a] ≅ Hom^•(K, L[a])`.  No sign appears: the reindexing of
cochains multiplies the differential by `(-1)^a`, as the shift does.

So a class in `H^n(Hom^•(K, L))` gives a morphism `K ⟶ L[n]` of the homotopy category in two ways:
in degree `n`, or in degree `0` after moving it to `H^0(Hom^•(K, L[n]))`.  The two agree.

## Main definitions

* `CochainComplex.HomComplex.homComplexTargetShiftIso`: the isomorphism
  `Hom^•(K, L)[a] ≅ Hom^•(K, L[a])`.
* `CochainComplex.HomComplex.homComplexDegreeShift`: the map
  `H^n(Hom^•(K, L)) ⟶ H^0(Hom^•(K, L[n]))`.

## Main results

* `CochainComplex.HomComplex.homComplexHomologyAddEquiv_degreeShift`: the two morphisms agree.
* `CochainComplex.HomComplex.homComplexHomologyAddEquiv_degreeShift_Q`: the same for a class in the
  cohomology of the Hom complex as an object of `D(Ab)`.
* `CochainComplex.HomComplex.derivedCategoryIsoShift_inv_app_Q_obj`: the isomorphism
  `H^n(D) ≅ H^0(D[n])` of the derived category is the one of cochain complexes.

## References

* [Stacks Project, Tag 0A5X](https://stacks.math.columbia.edu/tag/0A5X)
* [Stacks Project, Tag 0CS6](https://stacks.math.columbia.edu/tag/0CS6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CochainComplex.HomComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] (K L : CochainComplex C ℤ)

/-- The isomorphism `Hom^•(K, L)[a] ≅ Hom^•(K, L[a])`; in degree `n` it is
`CochainComplex.HomComplex.Cochain.rightShift`. -/
def homComplexTargetShiftIso (a : ℤ) : (K.HomComplex L)⟦a⟧ ≅ K.HomComplex (L⟦a⟧) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ addEquivIsoAddCommGroupIso.hom
      (Cochain.rightShiftAddEquiv K L (n + a) a n rfl))
    (fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      ext γ
      change δ i (i + 1) ((show Cochain K L (i + a) from γ).rightShift a i rfl) =
        (a.negOnePow • δ (i + a) (i + 1 + a) (show Cochain K L (i + a) from γ)).rightShift
          a (i + 1) rfl
      rw [Cochain.δ_rightShift _ a i (i + 1) rfl (i + 1 + a) rfl]
      exact (map_zsmul (Cochain.rightShiftAddEquiv K L _ a (i + 1) rfl) (a.negOnePow : ℤ) _).symm)

variable (n : ℤ)

/-- The map `H^n(Hom^•(K, L)) ⟶ H^0(Hom^•(K, L)[n]) ≅ H^0(Hom^•(K, L[n]))`. -/
def homComplexDegreeShift :
    (K.HomComplex L).homology n ⟶ (K.HomComplex (L⟦n⟧)).homology 0 :=
  ((HomologicalComplex.homologyFunctor AddCommGrpCat.{v} (ComplexShape.up ℤ) 0).shiftIso
      n 0 n (add_zero n)).inv.app (K.HomComplex L) ≫
    HomologicalComplex.homologyMap (homComplexTargetShiftIso K L n).hom 0

/-- The morphism of short complexes that induces
`CochainComplex.HomComplex.homComplexDegreeShift`. -/
private def degreeShiftShortComplex : (K.HomComplex L).sc n ⟶ (K.HomComplex (L⟦n⟧)).sc 0 :=
  (shiftShortComplexFunctorIso AddCommGrpCat.{v} n 0 n (add_zero n)).inv.app (K.HomComplex L) ≫
    (HomologicalComplex.shortComplexFunctor _ (ComplexShape.up ℤ) 0).map
      (homComplexTargetShiftIso K L n).hom

private lemma homComplexDegreeShift_eq :
    homComplexDegreeShift K L n = ShortComplex.homologyMap (degreeShiftShortComplex K L n) :=
  (congrArg (· ≫ _) (ShiftSequence.shiftIso_inv_app (C := AddCommGrpCat.{v}) n 0 n
    (add_zero n) (K.HomComplex L))).trans (ShortComplex.homologyMap_comp _ _).symm

private lemma cochain_XIsoOfEq_inv_v {K L : CochainComplex C ℤ} {m m' : ℤ} (h : m = m')
    (c : Cochain K L m') (p q : ℤ) (hpq : p + m = q) :
    (AddCommGrpCat.Hom.hom ((HomologicalComplex.XIsoOfEq (K.HomComplex L) h).inv) c).v p q hpq =
      c.v p q (by rw [← h]; exact hpq) := by
  subst h
  rfl

private lemma degreeShiftShortComplex_τ₂ (c : Cochain K L n) :
    AddCommGrpCat.Hom.hom (degreeShiftShortComplex K L n).τ₂ c = c.rightShift n 0 (zero_add n) := by
  refine Cochain.ext _ _ fun p q hpq ↦ ?_
  refine Eq.trans ?_ (Cochain.rightShift_v c n 0 (zero_add n) p q hpq (q + n) (by lia)).symm
  refine (Cochain.rightShift_v _ n 0 rfl p q hpq (q + n) (by lia)).trans ?_
  refine congrArg (· ≫ (L.shiftFunctorObjXIso n q (q + n) rfl).inv) ?_
  refine (congrArg (fun f ↦ Cochain.v (AddCommGrpCat.Hom.hom f c) p (q + n) (by lia))
    (shiftShortComplexFunctorIso_inv_app_τ₂ _ n 0 n (add_zero n) (K.HomComplex L))).trans ?_
  exact cochain_XIsoOfEq_inv_v _ c p (q + n) (by lia)

private lemma homologyAddEquiv_homologyπ (m : ℤ) (w : (K.HomComplex L).cycles m) :
    homologyAddEquiv K L m ((K.HomComplex L).homologyπ m w) =
      CohomologyClass.mk ((leftHomologyData K L m).cyclesIso.hom w) :=
  ConcreteCategory.congr_hom
    (ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom
      ((K.HomComplex L).sc m) (leftHomologyData K L m)) w

/-- `CochainComplex.HomComplex.homComplexDegreeShift` sends the class of a cocycle to the class of
its right shift. -/
lemma homologyAddEquiv_homComplexDegreeShift_homologyπ (w : (K.HomComplex L).cycles n) :
    homologyAddEquiv K (L⟦n⟧) 0
        (homComplexDegreeShift K L n ((K.HomComplex L).homologyπ n w)) =
      CohomologyClass.mk (((leftHomologyData K L n).cyclesIso.hom w).rightShift n 0
        (zero_add n)) := by
  let ψ := degreeShiftShortComplex K L n
  have h : homComplexDegreeShift K L n ((K.HomComplex L).homologyπ n w) =
      (K.HomComplex (L⟦n⟧)).homologyπ 0 (ShortComplex.cyclesMap ψ w) :=
    (ConcreteCategory.congr_hom (homComplexDegreeShift_eq K L n) _).trans
      (ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality ψ) w)
  refine (congrArg _ h).trans ((homologyAddEquiv_homologyπ K (L⟦n⟧) 0 _).trans
    (congrArg CohomologyClass.mk (Cocycle.ext ?_)))
  refine (ConcreteCategory.congr_hom (leftHomologyData K (L⟦n⟧) 0).cyclesIso_hom_comp_i _).trans ?_
  refine (ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i ψ) w).trans ?_
  refine (congrArg (AddCommGrpCat.Hom.hom ψ.τ₂)
    (ConcreteCategory.congr_hom (leftHomologyData K L n).cyclesIso_hom_comp_i w).symm).trans ?_
  exact (degreeShiftShortComplex_τ₂ K L n _).trans (Cocycle.rightShift_coe _ n 0 (zero_add n)).symm

private lemma homOf_rightShift_zero {K M : CochainComplex C ℤ} (z : Cocycle K M 0) :
    Cocycle.homOf (z.rightShift 0 0 (zero_add 0)) ≫
        ((CategoryTheory.shiftFunctorZero (CochainComplex C ℤ) ℤ).app M).hom =
      Cocycle.homOf z := by
  ext p
  simp [Cocycle.homOf, Iso.app_hom,
    Cochain.rightShift_v _ 0 0 (zero_add 0) p p (add_zero p) p (add_zero p),
    CochainComplex.shiftFunctorZero_hom_app_f, CochainComplex.shiftFunctorObjXIso,
    HomologicalComplex.XIsoOfEq]

private lemma toHom_rightShift {K L : CochainComplex C ℤ} {n : ℤ} (z : Cocycle K L n) :
    CohomologyClass.toHom (CohomologyClass.mk (z.rightShift n 0 (zero_add n))) ≫
        (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
          ((CategoryTheory.shiftFunctorZero (CochainComplex C ℤ) ℤ).app (L⟦n⟧)).hom =
      CohomologyClass.toHom (CohomologyClass.mk z) := by
  rw [CohomologyClass.toHom_mk, CohomologyClass.toHom_mk,
    Cocycle.equivHomShift_symm_apply, Cocycle.equivHomShift_symm_apply,
    ← CategoryTheory.Functor.map_comp, homOf_rightShift_zero]

/-- A class in `H^n(Hom^•(K, L))` and its image in `H^0(Hom^•(K, L[n]))` give the same morphism
`K ⟶ L[n]` of the homotopy category, up to `(L[n])[0] ≅ L[n]`. -/
lemma homComplexHomologyAddEquiv_degreeShift (ξ : (K.HomComplex L).homology n) :
    homComplexHomologyAddEquiv K (L⟦n⟧) 0 (homComplexDegreeShift K L n ξ) ≫
        (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
          ((CategoryTheory.shiftFunctorZero (CochainComplex C ℤ) ℤ).app (L⟦n⟧)).hom =
      homComplexHomologyAddEquiv K L n ξ := by
  obtain ⟨w, rfl⟩ : ∃ w, (K.HomComplex L).homologyπ n w = ξ :=
    (AddCommGrpCat.epi_iff_surjective _).mp inferInstance ξ
  rw [homComplexHomologyAddEquiv, homComplexHomologyAddEquiv, AddEquiv.trans_apply,
    AddEquiv.trans_apply, homologyAddEquiv_homologyπ,
    homologyAddEquiv_homComplexDegreeShift_homologyπ]
  exact toHom_rightShift _

section DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A]

private lemma homotopyCategoryIsoShiftZero_hom [CategoryWithHomology A] :
    ((HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) 0).isoShiftZero ℤ).hom = 𝟙 _ := by
  apply ((Functor.whiskeringLeft _ _ _).obj
    (HomotopyCategory.quotient A (ComplexShape.up ℤ))).map_injective
  ext D
  refine (Functor.ShiftSequence.induced.isoZero_hom_app_obj
    (HomotopyCategory.homologyFunctorFactors A (ComplexShape.up ℤ) 0) ℤ
      (HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ))
      (HomotopyCategory.homologyFunctorFactors A (ComplexShape.up ℤ)) D).trans ?_
  change (HomotopyCategory.homologyFunctorFactors A (ComplexShape.up ℤ) 0).hom.app D ≫
      𝟙 _ ≫ (HomotopyCategory.homologyFunctorFactors A (ComplexShape.up ℤ) 0).inv.app D = 𝟙 _
  rw [Category.id_comp, Iso.hom_inv_id_app]

private lemma derivedCategoryIsoShiftZero_hom [HasDerivedCategory A] :
    ((DerivedCategory.homologyFunctor A 0).isoShiftZero ℤ).hom = 𝟙 _ := by
  apply ((Functor.whiskeringLeft _ _ _).obj (DerivedCategory.Qh (C := A))).map_injective
  ext X
  refine (Functor.ShiftSequence.induced.isoZero_hom_app_obj
    (DerivedCategory.homologyFunctorFactorsh A 0) ℤ (DerivedCategory.homologyFunctor A)
      (DerivedCategory.homologyFunctorFactorsh A) X).trans ?_
  rw [show ((HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) 0).isoShiftZero ℤ).hom.app X =
      𝟙 _ from NatTrans.congr_app homotopyCategoryIsoShiftZero_hom X]
  change (DerivedCategory.homologyFunctorFactorsh A 0).hom.app X ≫
      𝟙 _ ≫ (DerivedCategory.homologyFunctorFactorsh A 0).inv.app X = 𝟙 _
  rw [Category.id_comp, Iso.hom_inv_id_app]

private lemma derivedCategoryIsoShift_inv_app [HasDerivedCategory A] (n : ℤ)
    (Y : DerivedCategory A) :
    ((DerivedCategory.homologyFunctor A 0).isoShift n).inv.app Y =
      ((DerivedCategory.homologyFunctor A 0).shiftIso n 0 n (add_zero n)).inv.app Y := by
  rw [Functor.isoShift]
  simp only [Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_inv,
    Functor.whiskerLeft_app, Iso.symm_inv, NatTrans.congr_app derivedCategoryIsoShiftZero_hom]
  exact Category.comp_id _

/-- On the image of a complex, the shift isomorphism of the cohomology functors of the derived
category is the one of cochain complexes. -/
lemma shiftIso_hom_app_Q_obj [HasDerivedCategory A] (D : CochainComplex A ℤ) (m a a' : ℤ)
    (h : m + a = a') :
    (DerivedCategory.homologyFunctor A a).map ((DerivedCategory.Q.commShiftIso m).hom.app D) ≫
        ((DerivedCategory.homologyFunctor A 0).shiftIso m a a' h).hom.app
          (DerivedCategory.Q.obj D) =
      (DerivedCategory.homologyFunctorFactors A a).hom.app (D⟦m⟧) ≫
        ((HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) 0).shiftIso m a a' h).hom.app
            D ≫
          (DerivedCategory.homologyFunctorFactors A a').inv.app D := by
  have hid := DerivedCategory.shiftMap_homologyFunctor_map_Q (C := A) (𝟙 (D⟦m⟧)) a a' h
  simp only [Functor.shiftMap, ShiftedHom.map, DerivedCategory.Q.map_id, Category.id_comp] at hid
  refine hid.trans ?_
  congr 2
  rw [CategoryTheory.Functor.map_id]
  exact Category.id_comp _

private lemma inv_comp_eq_of_comp_hom_eq {D : Type*} [Category D] {X₁ X₂ X₃ X₄ X₅ : D}
    (s : X₂ ≅ X₁) (a : X₃ ≅ X₂) (p : X₃ ⟶ X₄) (t : X₄ ≅ X₅) (u : X₅ ≅ X₁)
    (h : a.hom ≫ s.hom = p ≫ t.hom ≫ u.hom) :
    s.inv ≫ a.inv ≫ p = u.inv ≫ t.inv := by
  rw [Iso.inv_comp_eq, Iso.inv_comp_eq, ← Category.assoc, ← Category.assoc, h]
  simp

/-- On the image of a complex `D`, the isomorphism `H^n(D) ≅ H^0(D[n])` of the derived category is
the one of cochain complexes. -/
@[reassoc]
lemma derivedCategoryIsoShift_inv_app_Q_obj [HasDerivedCategory A] (D : CochainComplex A ℤ)
    (n : ℤ) :
    ((DerivedCategory.homologyFunctor A 0).isoShift n).inv.app (DerivedCategory.Q.obj D) ≫
        (DerivedCategory.homologyFunctor A 0).map
            ((DerivedCategory.Q.commShiftIso n).inv.app D) ≫
          (DerivedCategory.homologyFunctorFactors A 0).hom.app (D⟦n⟧) =
      (DerivedCategory.homologyFunctorFactors A n).hom.app D ≫
        ((HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) 0).shiftIso n 0 n
          (add_zero n)).inv.app D := by
  rw [derivedCategoryIsoShift_inv_app]
  exact inv_comp_eq_of_comp_hom_eq
    (((DerivedCategory.homologyFunctor A 0).shiftIso n 0 n (add_zero n)).app
      (DerivedCategory.Q.obj D))
    ((DerivedCategory.homologyFunctor A 0).mapIso ((DerivedCategory.Q.commShiftIso n).app D))
    ((DerivedCategory.homologyFunctorFactors A 0).hom.app (D⟦n⟧))
    (((HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) 0).shiftIso n 0 n
      (add_zero n)).app D)
    ((DerivedCategory.homologyFunctorFactors A n).app D).symm
    (shiftIso_hom_app_Q_obj D n 0 n (add_zero n))

end DerivedCategory

private lemma homComplexDegreeShift_Q [HasDerivedCategory AddCommGrpCat.{v}]
    (η : ((DerivedCategory.homologyFunctor AddCommGrpCat.{v} n).obj
      (DerivedCategory.Q.obj (K.HomComplex L)) : Type v)) :
    ((DerivedCategory.homologyFunctorFactors AddCommGrpCat.{v} 0).app
          (K.HomComplex (L⟦n⟧))).hom
        ((DerivedCategory.homologyFunctor AddCommGrpCat.{v} 0).map
          ((DerivedCategory.Q.commShiftIso n).inv.app (K.HomComplex L) ≫
            DerivedCategory.Q.map (homComplexTargetShiftIso K L n).hom)
          (((DerivedCategory.homologyFunctor AddCommGrpCat.{v} 0).isoShift n).inv.app
            (DerivedCategory.Q.obj (K.HomComplex L)) η)) =
      homComplexDegreeShift K L n
        (((DerivedCategory.homologyFunctorFactors AddCommGrpCat.{v} n).app
          (K.HomComplex L)).hom η) := by
  have key : ((DerivedCategory.homologyFunctor AddCommGrpCat.{v} 0).isoShift n).inv.app
          (DerivedCategory.Q.obj (K.HomComplex L)) ≫
        (DerivedCategory.homologyFunctor AddCommGrpCat.{v} 0).map
            ((DerivedCategory.Q.commShiftIso n).inv.app (K.HomComplex L) ≫
              DerivedCategory.Q.map (homComplexTargetShiftIso K L n).hom) ≫
          (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{v} 0).hom.app
            (K.HomComplex (L⟦n⟧)) =
      (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{v} n).hom.app (K.HomComplex L) ≫
        homComplexDegreeShift K L n := by
    rw [CategoryTheory.Functor.map_comp, homComplexDegreeShift]
    have hnat : (DerivedCategory.homologyFunctor AddCommGrpCat.{v} 0).map
            (DerivedCategory.Q.map (homComplexTargetShiftIso K L n).hom) ≫
          (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{v} 0).hom.app
            (K.HomComplex (L⟦n⟧)) =
        (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{v} 0).hom.app
            ((K.HomComplex L)⟦n⟧) ≫
          HomologicalComplex.homologyMap (homComplexTargetShiftIso K L n).hom 0 :=
      (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{v} 0).hom.naturality
        (homComplexTargetShiftIso K L n).hom
    rw [Category.assoc, hnat]
    exact derivedCategoryIsoShift_inv_app_Q_obj_assoc (K.HomComplex L) n _
  exact ConcreteCategory.congr_hom key η

/-- `CochainComplex.HomComplex.homComplexHomologyAddEquiv_degreeShift` for a class in the cohomology
of the Hom complex as an object of `D(Ab)`. -/
lemma homComplexHomologyAddEquiv_degreeShift_Q [HasDerivedCategory AddCommGrpCat.{v}]
    (η : ((DerivedCategory.homologyFunctor AddCommGrpCat.{v} n).obj
      (DerivedCategory.Q.obj (K.HomComplex L)) : Type v)) :
    CohomologyClass.homAddEquiv (homologyAddEquiv K (L⟦n⟧) 0
          (((DerivedCategory.homologyFunctorFactors AddCommGrpCat.{v} 0).app
              (K.HomComplex (L⟦n⟧))).hom
            ((DerivedCategory.homologyFunctor AddCommGrpCat.{v} 0).map
              ((DerivedCategory.Q.commShiftIso n).inv.app (K.HomComplex L) ≫
                DerivedCategory.Q.map (homComplexTargetShiftIso K L n).hom)
              (((DerivedCategory.homologyFunctor AddCommGrpCat.{v} 0).isoShift n).inv.app
                (DerivedCategory.Q.obj (K.HomComplex L)) η)))) ≫
        (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
          ((CategoryTheory.shiftFunctorZero (CochainComplex C ℤ) ℤ).app (L⟦n⟧)).hom =
      homComplexHomologyAddEquiv K L n
        (((DerivedCategory.homologyFunctorFactors AddCommGrpCat.{v} n).app
          (K.HomComplex L)).hom η) := by
  rw [homComplexDegreeShift_Q]
  exact homComplexHomologyAddEquiv_degreeShift K L n _

end CochainComplex.HomComplex

end
