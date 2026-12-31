/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/HomotopyCategory/AdjunctionBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Adjunction.BaseChangeSquare
public import Preliminaries.DerivedCategories.Localization.DerivingAdjoints
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology
public import Preliminaries.Categories.Adjunction.BaseChangeSquareMates

/-!
# Base change maps on homotopy categories

Consider a square of additive functors with adjunctions `pf ⊣ qf` and `pf' ⊣ qf'` and with
isomorphisms `pg ⋙ pf' ≅ pc` and `pf ⋙ pg' ≅ pc`. Its base change map `pg (qf M) ⟶ qf' (pg' M)` is
defined for the functors themselves and for those that they induce on homotopy categories. On a
complex, the second is the first in each degree.

## Main results

* `DCAG.CategoryTheory.BaseChange.map_mapHomotopyCategory_quotient_obj`: the comparison of the two
  maps.
* `DCAG.CategoryTheory.BaseChange.isIso_map_mapHomotopyCategory`: if the base change maps of the
  functors are isomorphisms, so are those on homotopy categories.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace DCAG.CategoryTheory.BaseChange

variable {ι : Type*} (c : ComplexShape ι)
  {VY VX VY' VX' : Type*} [Category* VY] [Category* VX] [Category* VY'] [Category* VX']
  [Preadditive VY] [Preadditive VX] [Preadditive VY'] [Preadditive VX']
  {pf : VY ⥤ VX} {qf : VX ⥤ VY} {pf' : VY' ⥤ VX'} {qf' : VX' ⥤ VY'}
  {pg : VY ⥤ VY'} {pg' : VX ⥤ VX'} {pc : VY ⥤ VX'}
  [pf.Additive] [qf.Additive] [pf'.Additive] [qf'.Additive] [pg.Additive] [pg'.Additive]
  [pc.Additive]
  (a : pf ⊣ qf) (a' : pf' ⊣ qf') (eg : pg ⋙ pf' ≅ pc) (ef : pf ⋙ pg' ≅ pc)

/-- The base change map on homotopy categories, at a complex, is the base change map of the functors
in each degree. -/
theorem map_mapHomotopyCategory_quotient_obj (K : HomologicalComplex VX c) :
    map (a.mapHomotopyCategoryAdjunction c) (a'.mapHomotopyCategoryAdjunction c)
        (Functor.mapHomotopyCategoryCompIso eg c) (Functor.mapHomotopyCategoryCompIso ef c)
        ((HomotopyCategory.quotient VX c).obj K) =
      (HomotopyCategory.quotient VY' c).map
        ((NatTrans.mapHomologicalComplex (twoSquare a a' eg ef) c).app K) := by
  rw [map_eq, Adjunction.homEquiv_unit]
  refine Eq.trans (b := (HomotopyCategory.quotient VY' c).map
    ((NatTrans.mapHomologicalComplex a'.unit c).app ((pg.mapHomologicalComplex c).obj
        ((qf.mapHomologicalComplex c).obj K)) ≫
      (qf'.mapHomologicalComplex c).map
        ((NatTrans.mapHomologicalComplex eg.hom c).app ((qf.mapHomologicalComplex c).obj K) ≫
          (NatTrans.mapHomologicalComplex ef.inv c).app ((qf.mapHomologicalComplex c).obj K) ≫
          (pg'.mapHomologicalComplex c).map ((NatTrans.mapHomologicalComplex a.counit c).app K))))
    rfl ?_
  congr 1
  ext n
  simp [twoSquare, pullbackComparison, mateEquiv_apply]

section Integers

variable {VY VX VY' VX' : Type*} [Category* VY] [Category* VX] [Category* VY'] [Category* VX']
  [Preadditive VY] [Preadditive VX] [Preadditive VY'] [Preadditive VX']
  {pf : VY ⥤ VX} {qf : VX ⥤ VY} {pf' : VY' ⥤ VX'} {qf' : VX' ⥤ VY'}
  {pg : VY ⥤ VY'} {pg' : VX ⥤ VX'}
  [pf.Additive] [qf.Additive] [pf'.Additive] [qf'.Additive] [pg.Additive] [pg'.Additive]

/-- If the base change map of the functors is an isomorphism at each term of a complex `K`, then the
base change map on homotopy categories is an isomorphism at `K`. The isomorphisms of the square are
given as composites, one of them with the identification `P t₁ = P t₂` for `t₁ = t₂`. -/
theorem isIso_map_mapHomotopyCategory_quotient_obj {T : Sort*} (P : T → (VY ⥤ VX'))
    [∀ t, (P t).Additive] {t₁ t₂ : T} (h : t₁ = t₂)
    {pcg pcf : VY ⥤ VX'} [pcg.Additive] [pcf.Additive] (a : pf ⊣ qf) (a' : pf' ⊣ qf')
    (eg₀ : pg ⋙ pf' ≅ pcg) (eg₁ : pcg ≅ P t₂) (ef₀ : pf ⋙ pg' ≅ pcf) (ef₁ : pcf ≅ P t₁)
    (K : CochainComplex VX ℤ)
    (hiso : ∀ n, IsIso (map a a' (eg₀ ≪≫ eg₁) ((ef₀ ≪≫ ef₁) ≪≫ eqToIso (congrArg P h)) (K.X n))) :
    IsIso (map (a.mapHomotopyCategoryAdjunction (ComplexShape.up ℤ))
      (a'.mapHomotopyCategoryAdjunction (ComplexShape.up ℤ))
      (Functor.mapHomotopyCategoryCompIso eg₀ (ComplexShape.up ℤ) ≪≫
        DCAG.Homology.mapHomotopyCategoryIso eg₁ (ComplexShape.up ℤ))
      ((Functor.mapHomotopyCategoryCompIso ef₀ (ComplexShape.up ℤ) ≪≫
        DCAG.Homology.mapHomotopyCategoryIso ef₁ (ComplexShape.up ℤ)) ≪≫
          eqToIso (congrArg (fun t ↦ (P t).mapHomotopyCategory (ComplexShape.up ℤ)) h))
      ((HomotopyCategory.quotient VX (ComplexShape.up ℤ)).obj K)) := by
  subst h
  simp only [eqToIso_refl, Iso.trans_refl] at hiso ⊢
  rw [DCAG.Homology.mapHomotopyCategoryCompIso_trans_mapHomotopyCategoryIso,
    DCAG.Homology.mapHomotopyCategoryCompIso_trans_mapHomotopyCategoryIso,
    map_mapHomotopyCategory_quotient_obj]
  have : ∀ n, IsIso (((NatTrans.mapHomologicalComplex
      (twoSquare a a' (eg₀ ≪≫ eg₁) (ef₀ ≪≫ ef₁)) (ComplexShape.up ℤ)).app K).f n) :=
    fun n ↦ hiso n
  have : IsIso ((NatTrans.mapHomologicalComplex (twoSquare a a' (eg₀ ≪≫ eg₁) (ef₀ ≪≫ ef₁))
      (ComplexShape.up ℤ)).app K) :=
    HomologicalComplex.Hom.isIso_of_components _
  exact Functor.map_isIso _ _

/-- If the base change map of the functors is an isomorphism at every object, so is that on homotopy
categories. The isomorphisms of the square are given as in
`isIso_map_mapHomotopyCategory_quotient_obj`. -/
theorem isIso_map_mapHomotopyCategory {T : Sort*} (P : T → (VY ⥤ VX')) [∀ t, (P t).Additive]
    {t₁ t₂ : T} (h : t₁ = t₂)
    {pcg pcf : VY ⥤ VX'} [pcg.Additive] [pcf.Additive] (a : pf ⊣ qf) (a' : pf' ⊣ qf')
    (eg₀ : pg ⋙ pf' ≅ pcg) (eg₁ : pcg ≅ P t₂) (ef₀ : pf ⋙ pg' ≅ pcf) (ef₁ : pcf ≅ P t₁)
    (hiso : ∀ M, IsIso (map a a' (eg₀ ≪≫ eg₁) ((ef₀ ≪≫ ef₁) ≪≫ eqToIso (congrArg P h)) M))
    (K : HomotopyCategory VX (ComplexShape.up ℤ)) :
    IsIso (map (a.mapHomotopyCategoryAdjunction (ComplexShape.up ℤ))
      (a'.mapHomotopyCategoryAdjunction (ComplexShape.up ℤ))
      (Functor.mapHomotopyCategoryCompIso eg₀ (ComplexShape.up ℤ) ≪≫
        DCAG.Homology.mapHomotopyCategoryIso eg₁ (ComplexShape.up ℤ))
      ((Functor.mapHomotopyCategoryCompIso ef₀ (ComplexShape.up ℤ) ≪≫
        DCAG.Homology.mapHomotopyCategoryIso ef₁ (ComplexShape.up ℤ)) ≪≫
          eqToIso (congrArg (fun t ↦ (P t).mapHomotopyCategory (ComplexShape.up ℤ)) h)) K) := by
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  exact isIso_map_mapHomotopyCategory_quotient_obj P h a a' eg₀ eg₁ ef₀ ef₁ K
    (fun n ↦ hiso (K.X n))

omit [pf.Additive] [pf'.Additive] in
/-- The base change map of additive functors is an isomorphism at a zero object. -/
theorem isIso_map_of_isZero [Limits.HasZeroObject VY'] {pc : VY ⥤ VX'} (a : pf ⊣ qf)
    (a' : pf' ⊣ qf') (eg : pg ⋙ pf' ≅ pc) (ef : pf ⋙ pg' ≅ pc) {M : VX} (hM : Limits.IsZero M) :
    IsIso (map a a' eg ef M) :=
  Limits.isIso_of_source_target_iso_zero _
    (Functor.map_isZero pg (Functor.map_isZero qf hM)).isoZero
    (Functor.map_isZero qf' (Functor.map_isZero pg' hM)).isoZero

end Integers

end DCAG.CategoryTheory.BaseChange
