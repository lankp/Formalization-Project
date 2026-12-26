/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.BaseChange.MorphismOfAdjoints
import FourierMukai.Mates.BraidedPull
import FourierMukai.Mates.DeltaMonoidal
import FourierMukai.Mates.DeltaQc
import FourierMukai.Mates.MonoidalPseudofunctor

/-!
# Pullback and pushforward on `D_qc`: the solution of the comparator for [GL26]

The statements of `Preprints/Full/GL26.lean` on the adjoint pair of the derived pullback and the
derived direct image on `D_qc` (Lemma 2.13), proved from the library's tagged theorems.  This is a
part of the solution module `FourierMukaiTest.Comparator.Full.GL26`.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

namespace GL26

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space Opposite
open FourierMukai.AlgebraicSpace FourierMukai.Mates FourierMukai.RelativelyQuasiPerfect
open CategoryTheory.MonoidalCategory CategoryTheory.Functor

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})}

attribute [local instance 10000] AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective in
/-- **Lemma 2.13**, the categories, by `FourierMukai.Mates.closedDeltaCategory_dqc`'s
ingredients and `FourierMukai.Mates.isTriangulated_of_tensorQcRight_adjunction`. -/
theorem lem_spacey_Lipman_Hashimoto_closed (X : Sp B S hS hZ) :
    (Dqc X.obj).IsTriangulated ∧
      letI := monoidalDqc X.obj
      letI := tensorQcCommShift₂ (X := X.obj)
      (∀ E, ((curriedTensor (Dqc X.obj).FullSubcategory).obj E).IsTriangulated) ∧
        (∀ E, ((curriedTensor (Dqc X.obj).FullSubcategory).flip.obj E).IsTriangulated) ∧
        ∀ E, ((curriedTensor (Dqc X.obj).FullSubcategory).flip.obj E).IsLeftAdjoint ∧
          ∀ {H : (Dqc X.obj).FullSubcategory ⥤ (Dqc X.obj).FullSubcategory}
            (adj : (curriedTensor (Dqc X.obj).FullSubcategory).flip.obj E ⊣ H),
            letI := adj.rightAdjointCommShift ℤ
            H.IsTriangulated :=
  ⟨Dqc_isTriangulated X.obj, tensorQc_isTriangulated, tensorQcRight_isTriangulated, fun E ↦
    ⟨(tensorQcRightQcHomAdj (coheratorAdj hZ X.obj X.property.1 X.property.2) E).isLeftAdjoint,
      fun adj ↦ isTriangulated_of_tensorQcRight_adjunction adj⟩⟩

/-- **Lemma 2.13**, the adjoint pair of pseudofunctors, by
`FourierMukai.Mates.dqcPullPushData`. -/
theorem lem_spacey_Lipman_Hashimoto_pseudofunctors :
    (∀ {W X Y Z : Sp B S hS hZ} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z),
      (pullCompQc (a ≫ b) c).hom ≫ whiskerLeft (pullQc c.hom) (pullCompQc a b).hom =
        eqToHom (by rw [Category.assoc]) ≫ (pullCompQc a (b ≫ c)).hom ≫
          whiskerRight (pullCompQc b c).hom (pullQc a.hom) ≫
            (Functor.associator (pullQc c.hom) (pullQc b.hom) (pullQc a.hom)).hom) ∧
      (∀ {X Y : Sp B S hS hZ} (f : X ⟶ Y),
        (pullCompQc (𝟙 X) f).hom ≫ whiskerLeft (pullQc f.hom) (pullIdQc X).hom =
          eqToHom (by rw [Category.id_comp]) ≫ (Functor.rightUnitor (pullQc f.hom)).inv) ∧
      (∀ {X Y : Sp B S hS hZ} (f : X ⟶ Y),
        (pullCompQc f (𝟙 Y)).hom ≫ whiskerRight (pullIdQc Y).hom (pullQc f.hom) =
          eqToHom (by rw [Category.comp_id]) ≫ (Functor.leftUnitor (pullQc f.hom)).inv) ∧
      (∀ {W X Y Z : Sp B S hS hZ} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z),
        (pushCompQc (a ≫ b) c).hom ≫ whiskerRight (pushCompQc a b).hom (pushSp c) ≫
            (Functor.associator (pushSp a) (pushSp b) (pushSp c)).hom =
          eqToHom (by rw [Category.assoc]) ≫ (pushCompQc a (b ≫ c)).hom ≫
            whiskerLeft (pushSp a) (pushCompQc b c).hom) ∧
      (∀ {X Y : Sp B S hS hZ} (f : X ⟶ Y),
        (pushCompQc (𝟙 X) f).hom ≫ whiskerRight (pushIdQc X).hom (pushSp f) =
          eqToHom (by rw [Category.id_comp]) ≫ (Functor.leftUnitor (pushSp f)).inv) ∧
      (∀ {X Y : Sp B S hS hZ} (f : X ⟶ Y),
        (pushCompQc f (𝟙 Y)).hom ≫ whiskerLeft (pushSp f) (pushIdQc Y).hom =
          eqToHom (by rw [Category.comp_id]) ≫ (Functor.rightUnitor (pushSp f)).inv) ∧
      (∀ {X Y Z : Sp B S hS hZ} (f : X ⟶ Y) (g : Y ⟶ Z),
        conjugateEquiv ((adjQc g).comp (adjQc f)) (adjQc (f ≫ g)) (pullCompQc f g).hom =
          (pushCompQc f g).inv) ∧
      ∀ X : Sp B S hS hZ,
        conjugateEquiv Adjunction.id (adjQc (𝟙 X)) (pullIdQc X).hom = (pushIdQc X).inv :=
  let P := dqcPullPushData (S := S) (hS := hS) hZ
  ⟨P.pull_assoc, P.pull_id_comp, P.pull_comp_id, P.push_assoc, P.push_id_comp, P.push_comp_id,
    P.conj_comp, P.conj_id⟩

attribute [local instance 10000] AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective in
/-- **Lemma 2.13**, the pseudofunctors are triangulated, by the theorems of
`FourierMukai/Mates/DeltaQc.lean`. -/
theorem lem_spacey_Lipman_Hashimoto_triangulated :
    (∀ X : Sp B S hS hZ, (Dqc X.obj).IsTriangulated) ∧
      (∀ {X Y : Sp B S hS hZ} (f : X ⟶ Y), (pullQc f.hom).IsTriangulated ∧
        (pushSp f).IsTriangulated ∧ (adjQc f).CommShift ℤ) ∧
      (∀ {X Y Z : Sp B S hS hZ} (f : X ⟶ Y) (g : Y ⟶ Z),
        NatTrans.CommShift (pullCompQc f g).hom ℤ ∧ NatTrans.CommShift (pushCompQc f g).hom ℤ) ∧
      ∀ X : Sp B S hS hZ,
        NatTrans.CommShift (pullIdQc X).hom ℤ ∧ NatTrans.CommShift (pushIdQc X).hom ℤ :=
  ⟨fun X ↦ Dqc_isTriangulated X.obj,
    fun f ↦ ⟨dqcRestriction_pull_isTriangulated hZ f, dqcRestriction_push_isTriangulated hZ f,
      dqcRestriction_adj_commShift hZ f⟩,
    fun f g ↦ ⟨dqcRestriction_pullComp_hom_commShift hZ f g, dqc_pushComp_hom_commShift hZ f g⟩,
    fun X ↦ ⟨dqcRestriction_pullId_hom_commShift hZ X, dqc_pushId_hom_commShift hZ X⟩⟩

/-- **Lemma 2.13**, the pseudofunctors are monoidal, by
`FourierMukai.Mates.dqcPullPushData_isMonoidal` and
`FourierMukai.Mates.pullQcBraided`. -/
theorem lem_spacey_Lipman_Hashimoto_monoidal :
    letI (X : Sp B S hS hZ) := monoidalDqc X.obj
    letI (X : Sp B S hS hZ) := (symmetricDqc X.obj).toBraidedCategory
    letI {X Y : Sp B S hS hZ} (f : X ⟶ Y) := pullQcMonoidal f.hom
    letI {X Y : Sp B S hS hZ} (f : X ⟶ Y) := (adjQc f).rightAdjointLaxMonoidal
    (∀ {X Y : Sp B S hS hZ} (f : X ⟶ Y) (E F : (Dqc Y.obj).FullSubcategory),
      (OplaxMonoidal.δ (pullQc f.hom) E F).hom =
          (smallEtaleDerivedPullbackTensorIso f.hom).hom.app (E.obj, F.obj) ∧
        LaxMonoidal.μ (pullQc f.hom) E F ≫ (pullQc f.hom).map (β_ E F).hom =
          (β_ ((pullQc f.hom).obj E) ((pullQc f.hom).obj F)).hom ≫
            LaxMonoidal.μ (pullQc f.hom) F E) ∧
      (∀ {X Y : Sp B S hS hZ} (f : X ⟶ Y), (adjQc f).IsMonoidal) ∧
      (∀ {X Y Z : Sp B S hS hZ} (f : X ⟶ Y) (g : Y ⟶ Z),
        NatTrans.IsMonoidal (pullCompQc f g).hom ∧ NatTrans.IsMonoidal (pushCompQc f g).hom) ∧
      ∀ X : Sp B S hS hZ,
        NatTrans.IsMonoidal (pullIdQc X).hom ∧ NatTrans.IsMonoidal (pushIdQc X).hom :=
  ⟨fun f E F ↦
      ⟨FourierMukai.BaseChange.pullQcMonoidal_δ_hom f.hom E F, (pullQcBraided f.hom).braided E F⟩,
    dqcPullPushData_isMonoidal.2.2.2.2,
    fun f g ↦ ⟨dqcPullPushData_isMonoidal.2.1 f g, dqcPullPushData_isMonoidal.2.2.2.1 f g⟩,
    fun X ↦ ⟨dqcPullPushData_isMonoidal.1 X, dqcPullPushData_isMonoidal.2.2.1 X⟩⟩

end GL26
