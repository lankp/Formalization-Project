/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank

This file is not part of AxiomMath/Stacks (https://github.com/AxiomMath/Stacks); it was added to this
copy of commit f56a316 in 2026.  results/AXIOMMATH_EDITS.md lists the changes.
-/
module

public import StacksFrontier.Homology.DerivedCategory.Monoidal.KFlatLocalization
public import StacksFrontier.Homology.KFlat.AcyclicModule
public import StacksFrontier.Homology.KFlat.BifunctorCommShiftTwoInstances
public import StacksFrontier.Homology.KFlat.BifunctorComparisonOneVariable
public import StacksFrontier.Homology.KFlat.BifunctorComplexLocalization
public import StacksFrontier.Homology.KFlat.BifunctorOneSidedComparison
public import StacksFrontier.Homology.KFlat.Closure
public import StacksFrontier.Homology.Tor.ModuleKFlatResolutions

/-!
# Transporting the compatibility of the K-flat comparison with the shifts

Let `R` be a commutative ring.  The derived bifunctor
`CochainComplex.KFlatBifunctor.derivedBifunctor` of the total tensor complex on `D(R)` commutes
with the shifts in each variable, and its one-sided K-flat comparison
`CochainComplex.KFlatBifunctor.comparisonRight` with the total tensor complex commutes with those
shifts (`comparisonFirst_commShift`, `comparisonSecond_commShift`).  This file transports that
compatibility along an isomorphism `e : derivedBifunctor ≅ F` to any bifunctor `F` equipped with
comparisons `c` that `e` identifies with `comparisonRight`, `F` carrying the commutation with the
shifts transported along `e`.  This is how the comparison of a derived tensor product datum over a
ring (`CochainComplex.DerivedTensor.DerivedTensorProduct`, Stacks 064M) is shown to commute with
the shifts.

## Main results

* `CochainComplex.DerivedTensor.comparison_commShift_left_of_iso`,
  `CochainComplex.DerivedTensor.comparison_commShift_right_of_iso`: the transported comparison
  commutes with the shifts in each variable.

## References

* [Stacks Project, Tag 064M](https://stacks.math.columbia.edu/tag/064M)
* [Stacks Project, Tag 0FNG](https://stacks.math.columbia.edu/tag/0FNG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

namespace CochainComplex.DerivedTensor

variable {R : Type u} [CommRing R] [HasDerivedCategory (ModuleCat.{u} R)]

/-- Two isomorphisms out of one object, the first being a morphism `x` followed by the inverse of
the second: then the second is the inverse of the first followed by `x`. -/
private theorem hom_eq_inv_comp_of_eq {D : Type*} [Category D] {A B C : D} (E : A ≅ B)
    {x : A ⟶ C} {c : B ≅ C} (h : E.hom = x ≫ c.inv) : c.hom = E.inv ≫ x := by
  rw [Iso.eq_inv_comp, h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Cancelling an epimorphism `a` from an equation, against a commuting square through `a`. -/
private theorem eq_of_epi_comp {D : Type*} [Category D] {P P' Y M N : D} (a : P ⟶ P') [Epi a]
    {y : P ⟶ Y} {z : Y ⟶ M} {w : M ⟶ N} {x : P' ⟶ M} {l : P' ⟶ N}
    (h : a ≫ l = y ≫ z ≫ w) (hφ : a ≫ x = y ≫ z) : l = x ≫ w := by
  rw [← cancel_epi a, h, ← Category.assoc, ← hφ, Category.assoc]

/-- The transport of the shift compatibility of a comparison along an isomorphism of
bifunctors, in a form free of the bifunctors. -/
private theorem transport_eq {E : Type*} [Category E] (F : E ⥤ E)
    {A A' B B' X Y N M' : E}
    {t : A ⟶ B} {tc1 : B ⟶ M'} {ei1 : B ⟶ B'} {c1 : B' ⟶ M'} {g : M' ⟶ F.obj N}
    {ts : A ⟶ F.obj X} {ei0 : A ⟶ A'} {s : A' ⟶ F.obj Y} {eh : Y ⟶ X} {tcK : X ⟶ N}
    {eiK : X ⟶ Y} {crK : Y ⟶ N} {d : A' ⟶ B'} {dinv : B' ⟶ A'}
    (H1 : tc1 = ei1 ≫ c1) (H2 : tcK = eiK ≫ crK) (H3 : ts = ei0 ≫ s ≫ F.map eh)
    (hnat : t ≫ ei1 = ei0 ≫ d) (hd : d ≫ dinv = 𝟙 _) (h : dinv ≫ s ≫ F.map crK = c1 ≫ g)
    (huv : eh ≫ eiK = 𝟙 _) : t ≫ tc1 ≫ g = ts ≫ F.map tcK := by
  subst H1 H2 H3
  simp only [Category.assoc, Functor.map_comp]
  rw [← F.map_comp_assoc, huv, F.map_id, Category.id_comp, reassoc_of% hnat, ← h,
    reassoc_of% hd]

variable (F : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R) ⥤
    DerivedCategory (ModuleCat.{u} R))
  (e : KFlatBifunctor.derivedBifunctor (curriedTensor (ModuleCat.{u} R)) ≅ F)
  (c : ∀ (K L : CochainComplex (ModuleCat.{u} R) ℤ), K.KFlat → L.KFlat →
    ((F.obj (DerivedCategory.Q.obj K)).obj (DerivedCategory.Q.obj L) ≅
      DerivedCategory.Q.obj (K ⊗ L)))
  (hc : ∀ (K L : CochainComplex (ModuleCat.{u} R) ℤ) (hK : K.KFlat) (hL : L.KFlat),
    (e.hom.app (DerivedCategory.Q.obj K)).app (DerivedCategory.Q.obj L) =
      (KFlatBifunctor.comparisonRight (curriedTensor (ModuleCat.{u} R)) K L hL).hom ≫
        (c K L hK hL).inv)

include hc in
/-- **The comparison of a datum built on an isomorph of the derived bifunctor commutes with the
shift in the first variable**: if `e : derivedBifunctor ≅ F` identifies the one-sided K-flat
comparison `CochainComplex.KFlatBifunctor.comparisonRight` of the total tensor complex with a
family `c` of comparisons of `F` with the total tensor complex, then `c` commutes with the shifts
in the first variable, `F` carrying the commutation transported along `e`.  The proof is
`CochainComplex.KFlatBifunctor.comparisonFirst_commShift`, transported along `e`. -/
theorem comparison_commShift_left_of_iso (K L : CochainComplex (ModuleCat.{u} R) ℤ)
    (hK : K.KFlat) (hL : L.KFlat) (n : ℤ) :
    letI : (F.flip.obj (DerivedCategory.Q.obj L)).CommShift ℤ := Functor.CommShift.ofIso
      (F := (KFlatBifunctor.derivedBifunctor (curriedTensor (ModuleCat.{u} R))).flip.obj
        (DerivedCategory.Q.obj L))
      (((flipFunctor _ _ _).mapIso e).app (DerivedCategory.Q.obj L)) ℤ
    (F.map ((DerivedCategory.Q.commShiftIso n).inv.app K)).app (DerivedCategory.Q.obj L) ≫
        (c (K⟦n⟧) L (CochainComplex.KFlat.kFlat_shift.{u, u} K hK n) hL).hom ≫
        DerivedCategory.Q.map
          ((((curriedTensor (ModuleCat.{u} R)).map₂CochainComplex.flip.obj L).commShiftIso
            n).hom.app K) ≫
        (DerivedCategory.Q.commShiftIso n).hom.app (K ⊗ L) =
      ((F.flip.obj (DerivedCategory.Q.obj L)).commShiftIso n).hom.app (DerivedCategory.Q.obj K) ≫
        (c K L hK hL).hom⟦n⟧' := by
  let : (F.flip.obj (DerivedCategory.Q.obj L)).CommShift ℤ := Functor.CommShift.ofIso
    (F := (KFlatBifunctor.derivedBifunctor (curriedTensor (ModuleCat.{u} R))).flip.obj
      (DerivedCategory.Q.obj L))
    (((flipFunctor _ _ _).mapIso e).app (DerivedCategory.Q.obj L)) ℤ
  have hKl : KFlatBifunctor.KFlatLeft (curriedTensor (ModuleCat.{u} R)) K :=
    CochainComplex.KFlat.kFlatLeft_of_kFlat.{u, u} hK
  have hL' : KFlatBifunctor.KFlat (curriedTensor (ModuleCat.{u} R)) L := hL
  have hcomp : ∀ (K L : CochainComplex (ModuleCat.{u} R) ℤ) (hK : K.KFlat) (hL : L.KFlat)
      (hL' : KFlatBifunctor.KFlat (curriedTensor (ModuleCat.{u} R)) L),
      (c K L hK hL).hom = (e.inv.app (DerivedCategory.Q.obj K)).app (DerivedCategory.Q.obj L) ≫
        (KFlatBifunctor.comparisonRight (curriedTensor (ModuleCat.{u} R)) K L hL').hom :=
    fun K L hK hL _ ↦ hom_eq_inv_comp_of_eq ((e.app (DerivedCategory.Q.obj K)).app
      (DerivedCategory.Q.obj L)) (hc K L hK hL)
  have := KFlatBifunctor.comparisonFirst_commShift (curriedTensor (ModuleCat.{u} R)) L hL'
  have h := NatTrans.shift_app_comm
    (KFlatBifunctor.comparisonFirst (curriedTensor (ModuleCat.{u} R)) L hL').hom n
    (⟨K, hKl⟩ :
      (KFlatBifunctor.kFlatComplexesLeft (curriedTensor (ModuleCat.{u} R))).FullSubcategory)
  simp only [Functor.commShiftIso_comp_hom_app] at h
  rw [KFlatBifunctor.comparisonFirst_hom_app, KFlatBifunctor.comparisonFirst_hom_app,
    ← KFlatBifunctor.comparisonRight_eq_comparison,
    ← KFlatBifunctor.comparisonRight_eq_comparison] at h
  have hφ := KFlatBifunctor.comparisonRight_naturality_left (curriedTensor (ModuleCat.{u} R))
    ((Functor.commShiftIso (KFlatBifunctor.kFlatComplexesLeft
      (curriedTensor (ModuleCat.{u} R))).ι n).hom.app ⟨K, hKl⟩) L hL'
  simp only [Functor.map_comp, Category.assoc] at h
  have h' := eq_of_epi_comp _ h hφ
  have hnat := NatTrans.congr_app (e.inv.naturality
    ((DerivedCategory.Q.commShiftIso n).inv.app K)) (DerivedCategory.Q.obj L)
  simp only [NatTrans.comp_app] at hnat
  have H3 : ((F.flip.obj (DerivedCategory.Q.obj L)).commShiftIso n).hom.app
        (DerivedCategory.Q.obj K) =
      (e.inv.app ((DerivedCategory.Q.obj K)⟦n⟧)).app (DerivedCategory.Q.obj L) ≫
        (((KFlatBifunctor.derivedBifunctor (curriedTensor (ModuleCat.{u} R))).flip.obj
          (DerivedCategory.Q.obj L)).commShiftIso n).hom.app (DerivedCategory.Q.obj K) ≫
        ((e.hom.app (DerivedCategory.Q.obj K)).app (DerivedCategory.Q.obj L))⟦n⟧' := by
    rw [Functor.CommShift.ofIso_commShiftIso_hom_app]
    simp
  refine transport_eq (CategoryTheory.shiftFunctor (DerivedCategory (ModuleCat.{u} R)) n)
    (hcomp _ _ _ _ hL') (hcomp _ _ _ _ hL') H3 hnat ?_ h' ?_
  · simp
  · simp

include hc in
/-- **The comparison of a datum built on an isomorph of the derived bifunctor commutes with the
shift in the second variable**: the analogue of
`CochainComplex.DerivedTensor.comparison_commShift_left_of_iso`, from
`CochainComplex.KFlatBifunctor.comparisonSecond_commShift`. -/
theorem comparison_commShift_right_of_iso (K L : CochainComplex (ModuleCat.{u} R) ℤ)
    (hK : K.KFlat) (hL : L.KFlat) (n : ℤ) :
    letI : (F.obj (DerivedCategory.Q.obj K)).CommShift ℤ :=
      Functor.CommShift.ofIso (e.app (DerivedCategory.Q.obj K)) ℤ
    (F.obj (DerivedCategory.Q.obj K)).map ((DerivedCategory.Q.commShiftIso n).inv.app L) ≫
        (c K (L⟦n⟧) hK (CochainComplex.KFlat.kFlat_shift.{u, u} L hL n)).hom ≫
        DerivedCategory.Q.map
          ((((curriedTensor (ModuleCat.{u} R)).map₂CochainComplex.obj K).commShiftIso
            n).hom.app L) ≫
        (DerivedCategory.Q.commShiftIso n).hom.app (K ⊗ L) =
      ((F.obj (DerivedCategory.Q.obj K)).commShiftIso n).hom.app (DerivedCategory.Q.obj L) ≫
        (c K L hK hL).hom⟦n⟧' := by
  let : (F.obj (DerivedCategory.Q.obj K)).CommShift ℤ :=
    Functor.CommShift.ofIso (e.app (DerivedCategory.Q.obj K)) ℤ
  have hKl : KFlatBifunctor.KFlatLeft (curriedTensor (ModuleCat.{u} R)) K :=
    CochainComplex.KFlat.kFlatLeft_of_kFlat.{u, u} hK
  have hL' : KFlatBifunctor.KFlat (curriedTensor (ModuleCat.{u} R)) L := hL
  have hLn' : KFlatBifunctor.KFlat (curriedTensor (ModuleCat.{u} R)) (L⟦n⟧) :=
    CochainComplex.KFlat.kFlat_shift.{u, u} L hL n
  have hcomp : ∀ (K L : CochainComplex (ModuleCat.{u} R) ℤ) (hK : K.KFlat) (hL : L.KFlat)
      (hL' : KFlatBifunctor.KFlat (curriedTensor (ModuleCat.{u} R)) L),
      (c K L hK hL).hom = (e.inv.app (DerivedCategory.Q.obj K)).app (DerivedCategory.Q.obj L) ≫
        (KFlatBifunctor.comparisonRight (curriedTensor (ModuleCat.{u} R)) K L hL').hom :=
    fun K L hK hL _ ↦ hom_eq_inv_comp_of_eq ((e.app (DerivedCategory.Q.obj K)).app
      (DerivedCategory.Q.obj L)) (hc K L hK hL)
  have := KFlatBifunctor.comparisonSecond_commShift (curriedTensor (ModuleCat.{u} R)) K hKl
  have h := NatTrans.shift_app_comm
    (KFlatBifunctor.comparisonSecond (curriedTensor (ModuleCat.{u} R)) K hKl).hom n
    (⟨L, hL'⟩ : (KFlatBifunctor.kFlatComplexes (curriedTensor (ModuleCat.{u} R))).FullSubcategory)
  simp only [Functor.commShiftIso_comp_hom_app] at h
  rw [KFlatBifunctor.comparisonSecond_hom_app, KFlatBifunctor.comparisonSecond_hom_app,
    ← KFlatBifunctor.comparisonRight_eq_comparison,
    ← KFlatBifunctor.comparisonRight_eq_comparison] at h
  have hφ := KFlatBifunctor.comparisonRight_naturality_right (curriedTensor (ModuleCat.{u} R)) K
    ((Functor.commShiftIso (KFlatBifunctor.kFlatComplexes
      (curriedTensor (ModuleCat.{u} R))).ι n).hom.app ⟨L, hL'⟩)
    ((CategoryTheory.shiftFunctor (KFlatBifunctor.kFlatComplexes
      (curriedTensor (ModuleCat.{u} R))).FullSubcategory n).obj ⟨L, hL'⟩).2 hLn'
  simp only [Functor.map_comp, Category.assoc] at h
  have h' := eq_of_epi_comp _ h hφ
  have hnat := (e.inv.app (DerivedCategory.Q.obj K)).naturality
    ((DerivedCategory.Q.commShiftIso n).inv.app L)
  have H3 : ((F.obj (DerivedCategory.Q.obj K)).commShiftIso n).hom.app (DerivedCategory.Q.obj L) =
      (e.inv.app (DerivedCategory.Q.obj K)).app ((DerivedCategory.Q.obj L)⟦n⟧) ≫
        (((KFlatBifunctor.derivedBifunctor (curriedTensor (ModuleCat.{u} R))).obj
          (DerivedCategory.Q.obj K)).commShiftIso n).hom.app (DerivedCategory.Q.obj L) ≫
        ((e.hom.app (DerivedCategory.Q.obj K)).app (DerivedCategory.Q.obj L))⟦n⟧' := by
    rw [Functor.CommShift.ofIso_commShiftIso_hom_app]
    simp
  refine transport_eq (CategoryTheory.shiftFunctor (DerivedCategory (ModuleCat.{u} R)) n)
    (hcomp _ _ _ _ hLn') (hcomp _ _ _ _ hL') H3 hnat ?_ h' ?_
  · simp
  · simp

end CochainComplex.DerivedTensor

end
