/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SheafificationHomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.DerivedCategories.HomotopyCategory.AdjunctionComparison
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Sheafification of the homology of a complex of presheaves
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Homology (mapHomotopyCategoryIso homotopyHomologyIso)

namespace DCAG.Cohomology

universe w u

/-- A functor isomorphic to the identity does not change the homology of a complex. -/
def mapHomotopyCategoryHomologyIso {A : Type*} [Category* A] [Abelian A] {G : A ⥤ A} [G.Additive]
    (e : G ≅ 𝟭 A) (c : ComplexShape ℤ) (q : ℤ) :
    G.mapHomotopyCategory c ⋙ HomotopyCategory.homologyFunctor A c q ≅
      HomotopyCategory.homologyFunctor A c q :=
  let hA := HomotopyCategory.homologyFunctor A c q
  let eId : G.mapHomotopyCategory c ≅ (𝟭 A).mapHomotopyCategory c := mapHomotopyCategoryIso e c
  Functor.isoWhiskerRight eId hA ≪≫
    Functor.isoWhiskerRight (Functor.mapHomotopyCategoryIdIso A c) hA ≪≫ Functor.leftUnitor hA

/-- The sheafification of the `q`-th homology presheaf of a complex of sheaves of modules is its
`q`-th homology sheaf. -/
def sheafificationHomologyIso {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasDerivedCategory.{w} (PresheafOfModules.{u} R.obj)]
    (q : ℤ) :
    (((SheafOfModules.forget R).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh) ⋙
        DerivedCategory.homologyFunctor (PresheafOfModules.{u} R.obj) q) ⋙
        PresheafOfModules.sheafification (𝟙 R.obj) ≅
      HomotopyCategory.homologyFunctor (SheafOfModules.{u} R) (ComplexShape.up ℤ) q := by
  let A := SheafOfModules.{u} R
  let P := PresheafOfModules.{u} R.obj
  let c := ComplexShape.up ℤ
  let F := SheafOfModules.forget R
  let a := PresheafOfModules.sheafification (𝟙 R.obj)
  let HqP := DerivedCategory.homologyFunctor P q
  let hP := HomotopyCategory.homologyFunctor P c q
  let hA := HomotopyCategory.homologyFunctor A c q
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)
  haveI : PreservesFiniteColimits a := by
    have := adj.leftAdjoint_preservesColimits.{0, 0}
    exact ⟨fun _ _ _ ↦ inferInstance⟩
  haveI : a.Additive := rightExactFunctor_le_additiveFunctor _ _ a ‹PreservesFiniteColimits a›
  let Fmap := F.mapHomotopyCategory c
  let amap := a.mapHomotopyCategory c
  let eL : ((Fmap ⋙ DerivedCategory.Qh) ⋙ HqP) ⋙ a ≅ Fmap ⋙ ((DerivedCategory.Qh ⋙ HqP) ⋙ a) :=
    Functor.isoWhiskerRight (Functor.associator Fmap DerivedCategory.Qh HqP) a ≪≫
      Functor.associator Fmap (DerivedCategory.Qh ⋙ HqP) a
  let eFactor : (DerivedCategory.Qh ⋙ HqP) ⋙ a ≅ hP ⋙ a :=
    Functor.isoWhiskerRight (DerivedCategory.homologyFunctorFactorsh P q) a
  let eH : Fmap ⋙ (hP ⋙ a) ≅ Fmap ⋙ (amap ⋙ hA) :=
    Functor.isoWhiskerLeft Fmap (by simpa [amap, hP, hA, c] using homotopyHomologyIso a q)
  let eComp : Fmap ⋙ (amap ⋙ hA) ≅ (F ⋙ a).mapHomotopyCategory c ⋙ hA :=
    (Functor.associator Fmap amap hA).symm ≪≫ (by
        simpa [Fmap, amap] using Functor.isoWhiskerRight
            (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ a)) c) hA)
  have hCounit : IsIso adj.counit := (NatTrans.isIso_iff_isIso_app _).2 fun G ↦
    Adjunction.instIsIsoAppCounitOfFullOfFaithful adj G
  let eF : F ⋙ a ≅ 𝟭 A := @asIso _ _ _ _ adj.counit hCounit
  exact eL ≪≫ Functor.isoWhiskerLeft Fmap eFactor ≪≫ eH ≪≫ eComp ≪≫
    mapHomotopyCategoryHomologyIso eF c q

end DCAG.Cohomology
