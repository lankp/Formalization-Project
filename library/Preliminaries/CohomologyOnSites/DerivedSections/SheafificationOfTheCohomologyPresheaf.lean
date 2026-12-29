/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedSections/SheafificationOfTheCohomologyPresheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.Localization.RestrictionOfModules
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
import Preliminaries.Tags.StacksAttribute

/-!
# Sheafification of the cohomology presheaf on a ringed site

Let `(C, O)` be a ringed site and `K` an object of the unbounded derived category `D(O)`. The
sheafification of the presheaf `U ↦ H^q(U, K)` is the `q`-th cohomology sheaf `H^q(K)` of `K`,
naturally in `K`. The presheaf is the right derived functor of the forgetful functor from
sheaves of modules to presheaves of modules, followed by `H^q`; its value at an object `U` is
derived cohomology over `U`, and also cohomology on the localized site `C/U` (Tag 0D6F).

## Main definitions

* `DCAG.Cohomology.SiteCohomologyPresheaf.homotopySectionsPresheaf`: the functor whose right
  derived functor assembles derived sections over all objects of the site.
* `DCAG.Cohomology.SiteCohomologyPresheaf.derivedSectionsPresheaf`: that right derived functor.
* `DCAG.Cohomology.SiteCohomologyPresheaf.homotopySheafificationHomologyIso`: the underived
  comparison between sheafified homology of the underlying presheaves and homology.

## Main results

* `DCAG.Cohomology.SiteCohomologyPresheaf.cohomologyPresheafEvaluationIso` (Tag 0BKV, values
  on objects): the value of the presheaf on `U` is derived cohomology over `U`.
* `DCAG.Cohomology.SiteCohomologyPresheaf.sheafificationCohomologyPresheafIso` (Tag 0BKV,
  associated sheaf): the sheafification of that presheaf is the cohomology sheaf of `K`,
  naturally in `K`.

## References

* [Stacks Project, Tag 0BKV](https://stacks.math.columbia.edu/tag/0BKV)
* [Stacks Project, Tag 0D6F](https://stacks.math.columbia.edu/tag/0D6F)
* [Stacks Project, Tag 0BKJ](https://stacks.math.columbia.edu/tag/0BKJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Homology (mapHomotopyCategoryIso homotopyHomologyIso)

namespace DCAG.Cohomology.SiteCohomologyPresheaf

universe u v w uB vB uH vH wG wD g

attribute [local instance] HasDerivedCategory.standard

section Postcomposition

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{wG} A]
  [HasDerivedCategory.{wD} A] {B : Type uB} [Category.{vB} B] {H : Type uH} [Category.{vH} H]

/-- The canonical comparison exhibiting `RF ⋙ G` as a candidate right derived functor of
`F ⋙ G`: it is the unit of `RF` whiskered with `G`. -/
def totalRightDerivedCompUnit (F : HomotopyCategory A (ComplexShape.up ℤ) ⥤ B)
    [F.HasRightDerivedFunctor (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    (G : B ⥤ H) :
    F ⋙ G ⟶ DerivedCategory.Qh ⋙ (F.totalRightDerived DerivedCategory.Qh
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) ⋙ G) :=
  Functor.whiskerRight (F.totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))) G ≫
    (Functor.associator DerivedCategory.Qh _ G).hom

omit [IsGrothendieckAbelian.{wG} A] in
/-- The comparison `totalRightDerivedCompUnit` is `G` applied to the unit of `RF`. -/
@[simp]
theorem totalRightDerivedCompUnit_app (F : HomotopyCategory A (ComplexShape.up ℤ) ⥤ B)
    [F.HasRightDerivedFunctor (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    (G : B ⥤ H) (K : HomotopyCategory A (ComplexShape.up ℤ)) :
    (totalRightDerivedCompUnit F G).app K =
      G.map ((F.totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))).app K) := by
  simp [totalRightDerivedCompUnit]

/-- Over a Grothendieck abelian category, postcomposing a total right derived functor with any
functor again gives a right derived functor. -/
theorem isRightDerivedFunctor_totalRightDerived_comp
    (F : HomotopyCategory A (ComplexShape.up ℤ) ⥤ B)
    [F.HasRightDerivedFunctor (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    (G : B ⥤ H) :
    (F.totalRightDerived DerivedCategory.Qh
        (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) ⋙ G).IsRightDerivedFunctor
      (totalRightDerivedCompUnit F G) (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) := by
  refine DCAG.Cohomology.Localization.rightDerived_of_kInjectives _ _ _ (fun I hI => ?_)
  have := DCAG.Cohomology.Localization.derivedUnit_isIsoOnKInjective F
    (F.totalRightDerived DerivedCategory.Qh
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)))
    (F.totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))) I
  rw [totalRightDerivedCompUnit_app]
  infer_instance

/-- Postcomposing a total right derived functor with any functor gives a right derived functor
of the composite, with comparison the unit of `RF` whiskered on the right by `G`. -/
instance isRightDerivedFunctor_totalRightDerived_whiskerRight
    (F : HomotopyCategory A (ComplexShape.up ℤ) ⥤ B)
    [F.HasRightDerivedFunctor (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    (G : B ⥤ H) :
    (F.totalRightDerived DerivedCategory.Qh
        (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) ⋙ G).IsRightDerivedFunctor
      (Functor.whiskerRight (F.totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))) G)
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) := by
  refine DCAG.Cohomology.Localization.rightDerived_of_kInjectives _ _ _ (fun I hI => ?_)
  have := DCAG.Cohomology.Localization.derivedUnit_isIsoOnKInjective F
    (F.totalRightDerived DerivedCategory.Qh
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)))
    (F.totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))) I
  exact Functor.map_isIso G _

end Postcomposition

section RingedSite

/-- The functor underlying derived sections over all objects of a ringed site. -/
abbrev homotopySectionsPresheaf (X : RingedSite.{u, v, w})
    [HasSheafify X.J AddCommGrpCat.{w}]
    [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] :
    HomotopyCategory (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) (.up ℤ) ⥤
      DerivedCategory (PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj) :=
  letI : (SheafOfModules.forget.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).Additive :=
    SheafOfModules.instAdditivePresheafOfModulesObjFunctorOppositeRingCatIsSheafForget
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
  (SheafOfModules.forget.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).mapHomotopyCategory
    (.up ℤ) ⋙
    DerivedCategory.Qh

/-- Derived sections, with all restriction maps, as a derived presheaf. -/
abbrev derivedSectionsPresheaf (X : RingedSite.{u, v, w})
    [HasSheafify X.J AddCommGrpCat.{w}]
    [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(homotopySectionsPresheaf X).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
        (.up ℤ))] :
    DerivedCategory (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ⥤
      DerivedCategory (PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj) :=
  (homotopySectionsPresheaf X).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
      (.up ℤ))

/-- Sheafification of presheaves of modules along the identity is additive. -/
instance additive_sheafification {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{w}) [HasSheafify J AddCommGrpCat.{g}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{g}] :
    (PresheafOfModules.sheafification (𝟙 R.obj) :
      PresheafOfModules.{g} R.obj ⥤ SheafOfModules.{g} R).Additive := by
  have hbig := (PresheafOfModules.sheafificationAdjunction
    (𝟙 R.obj)).leftAdjoint_preservesColimits
  have : PreservesFiniteColimits (PresheafOfModules.sheafification (𝟙 R.obj) :
      PresheafOfModules.{g} R.obj ⥤ SheafOfModules.{g} R) :=
    ⟨fun _ _ _ => hbig.preservesColimitsOfShape⟩
  have : (PresheafOfModules.sheafification (𝟙 R.obj) :
      PresheafOfModules.{g} R.obj ⥤ SheafOfModules.{g} R).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_preserves_terminal_object
  have : PreservesBinaryBiproducts (PresheafOfModules.sheafification (𝟙 R.obj) :
      PresheafOfModules.{g} R.obj ⥤ SheafOfModules.{g} R) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  exact Functor.additive_of_preservesBinaryBiproducts _

/-- Sheafification of presheaves of modules along the identity preserves finite colimits. -/
instance preservesFiniteColimits_sheafification {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{w})
    [HasSheafify J AddCommGrpCat.{g}] [J.WEqualsLocallyBijective AddCommGrpCat.{g}] :
    PreservesFiniteColimits (PresheafOfModules.sheafification (𝟙 R.obj) :
      PresheafOfModules.{g} R.obj ⥤ SheafOfModules.{g} R) :=
  ⟨fun _ _ _ => (PresheafOfModules.sheafificationAdjunction
    (𝟙 R.obj)).leftAdjoint_preservesColimits.preservesColimitsOfShape⟩

/-- The underived comparison: sheafifying the homology of the underlying complex of
presheaves recovers the homology sheaf of the complex. -/
def homotopySheafificationHomologyIso (X : RingedSite.{u, v, w})
    [HasSheafify X.J AddCommGrpCat.{w}]
    [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (q : ℤ) :
    (homotopySectionsPresheaf X ⋙
      DerivedCategory.homologyFunctor (PresheafOfModules.{w}
        (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj) q) ⋙
        PresheafOfModules.sheafification (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj) ≅
      HomotopyCategory.homologyFunctor (SheafOfModules.{w}
        (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
        (.up ℤ) q := by
  let A := SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
  let P := PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj
  let c := ComplexShape.up ℤ
  let F : A ⥤ P := SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
  let a : P ⥤ A :=
    PresheafOfModules.sheafification (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj)
  letI : F.Additive :=
    SheafOfModules.instAdditivePresheafOfModulesObjFunctorOppositeRingCatIsSheafForget
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
  letI := additive_sheafification (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
  let HqP := DerivedCategory.homologyFunctor P q
  let hP := HomotopyCategory.homologyFunctor P c q
  let hA := HomotopyCategory.homologyFunctor A c q
  let Fmap := F.mapHomotopyCategory c
  let amap := a.mapHomotopyCategory c
  let eL : ((Fmap ⋙ DerivedCategory.Qh) ⋙ HqP) ⋙ a ≅
      Fmap ⋙ ((DerivedCategory.Qh ⋙ HqP) ⋙ a) :=
    Functor.isoWhiskerRight (Functor.associator Fmap DerivedCategory.Qh HqP) a ≪≫
      Functor.associator Fmap (DerivedCategory.Qh ⋙ HqP) a
  let eFactor : (DerivedCategory.Qh ⋙ HqP) ⋙ a ≅ hP ⋙ a :=
    Functor.isoWhiskerRight (DerivedCategory.homologyFunctorFactorsh P q) a
  let eH : Fmap ⋙ (hP ⋙ a) ≅ Fmap ⋙ (amap ⋙ hA) :=
    Functor.isoWhiskerLeft Fmap (by simpa [amap, hP, hA, c] using homotopyHomologyIso a q)
  let eComp : Fmap ⋙ (amap ⋙ hA) ≅ (F ⋙ a).mapHomotopyCategory c ⋙ hA :=
    (Functor.associator Fmap amap hA).symm ≪≫
      (by
        simpa [Fmap, amap] using
          Functor.isoWhiskerRight
            (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ a)) c) hA)
  let adj := PresheafOfModules.sheafificationAdjunction.{w}
    (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj)
  have hCounit : IsIso adj.counit := by
    change IsIso (PresheafOfModules.sheafificationAdjunction.{w}
      (R := (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
      (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj)).counit
    infer_instance
  let eF : F ⋙ a ≅ 𝟭 A := @asIso _ _ _ _ adj.counit hCounit
  let eHF : (F ⋙ a).mapHomotopyCategory c ⋙ hA ≅ hA := by
    let eId : (F ⋙ a).mapHomotopyCategory c ≅ (𝟭 A).mapHomotopyCategory c :=
      mapHomotopyCategoryIso eF c
    let idIso : (𝟭 A).mapHomotopyCategory c ≅ 𝟭 (HomotopyCategory A c) := by
      refine NatIso.ofComponents (fun K => Iso.refl K) ?_
      intro K L f
      obtain ⟨K₀, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
      obtain ⟨L₀, rfl⟩ := HomotopyCategory.quotient_obj_surjective L
      obtain ⟨f₀, rfl⟩ := (HomotopyCategory.quotient A c).map_surjective f
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    exact Functor.isoWhiskerRight eId hA ≪≫
      Functor.isoWhiskerRight idIso hA ≪≫ Functor.leftUnitor hA
  have hmain : ((Fmap ⋙ DerivedCategory.Qh) ⋙ HqP) ⋙ a ≅ hA :=
    eL ≪≫ Functor.isoWhiskerLeft Fmap eFactor ≪≫ eH ≪≫ eComp ≪≫ eHF
  simpa [homotopySectionsPresheaf, Fmap, HqP, hP, hA, F, A, P, c] using hmain

end RingedSite

section AssociatedSheaf

variable (X : RingedSite.{u, v, w})
  [HasSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The homology functor on the derived category is a right derived functor of the homology
functor on the homotopy category, with unit the inverse of the canonical factorization. -/
theorem isRightDerivedFunctor_homologyFunctor (q : ℤ) :
    (DerivedCategory.homologyFunctor (SheafOfModules.{w}
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) q).IsRightDerivedFunctor
      (DerivedCategory.homologyFunctorFactorsh (SheafOfModules.{w}
        (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) q).inv
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
        (.up ℤ)) := by
  refine (Functor.isRightDerivedFunctor_iff_of_inverts _ _
    (HomotopyCategory.homologyFunctor_inverts_quasiIso (SheafOfModules.{w}
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
      (ComplexShape.up ℤ) q)).2 ?_
  infer_instance

variable [IsGrothendieckAbelian.{g} (SheafOfModules.{w}
  (DCAG.SheafOfModules.Tensor.ringSheaf X.O))]

/-- Sheafifying the presheaf `U ↦ H^q(U, K)` gives the `q`-th cohomology sheaf of `K`,
naturally in the derived object `K`. -/
@[stacks 0BKV "associated sheaf"]
def sheafificationCohomologyPresheafIso (q : ℤ) :
    derivedSectionsPresheaf X ⋙
          DerivedCategory.homologyFunctor (PresheafOfModules.{w}
            (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj) q ⋙
          PresheafOfModules.sheafification (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj) ≅
        DerivedCategory.homologyFunctor (SheafOfModules.{w}
          (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) q :=
  have := isRightDerivedFunctor_homologyFunctor X q
  have := isRightDerivedFunctor_totalRightDerived_comp (homotopySectionsPresheaf X)
    (DerivedCategory.homologyFunctor (PresheafOfModules.{w}
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj) q ⋙
      PresheafOfModules.sheafification (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj))
  Functor.rightDerivedNatIso _ _
    (totalRightDerivedCompUnit (homotopySectionsPresheaf X)
      (DerivedCategory.homologyFunctor (PresheafOfModules.{w}
        (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj) q ⋙
        PresheafOfModules.sheafification (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj)))
    (DerivedCategory.homologyFunctorFactorsh (SheafOfModules.{w}
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) q).inv
    (HomotopyCategory.quasiIso (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
      (.up ℤ))
    (homotopySheafificationHomologyIso X q)

end AssociatedSheaf

section Evaluation

open DCAG.Cohomology.Localization

/-- Sections of a presheaf of modules over an object of the site, as abelian groups. -/
public abbrev presheafSections (X : RingedSite.{u, u, u}) (U : X.C) :
    PresheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj ⥤ AddCommGrpCat.{u} :=
  PresheafOfModules.evaluation (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj (Opposite.op U) ⋙
    forget₂ (ModuleCat.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj
      (Opposite.op U))) AddCommGrpCat.{u}

/-- Evaluation of the hypercohomology presheaf at `U` is the established cohomology functor
`H^q(U, -)`. -/
@[stacks 0BKV "values on objects"]
public def cohomologyPresheafEvaluationIso (X : RingedSite.{u, u, u}) (U : X.C) (q : ℤ) :
    derivedSectionsPresheaf X ⋙
        DerivedCategory.homologyFunctor (PresheafOfModules.{u}
          (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj) q ⋙
        PresheafOfModules.evaluation (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj
          (Opposite.op U) ⋙
        forget₂ (ModuleCat.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj
          (Opposite.op U))) AddCommGrpCat.{u} ≅
      derivedSectionsOverObject X U ⋙
        DerivedCategory.homologyFunctor AddCommGrpCat.{u} q :=
  let : (SheafOfModules.forget.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).Additive :=
    SheafOfModules.instAdditivePresheafOfModulesObjFunctorOppositeRingCatIsSheafForget
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
  Functor.rightDerivedNatIso _ _
    (Functor.whiskerRight ((homotopySectionsPresheaf X).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
        (ComplexShape.up ℤ)))
      (DerivedCategory.homologyFunctor (PresheafOfModules.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj) q ⋙
        presheafSections X U))
    (Functor.whiskerRight ((homotopySectionsOverObject X U).totalRightDerivedUnit
      DerivedCategory.Qh
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
        (ComplexShape.up ℤ)))
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q))
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
      (ComplexShape.up ℤ))
    (DCAG.Homology.derivedSourceIso (SheafOfModules.forget.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
      (presheafSections X U) q)

end Evaluation

end DCAG.Cohomology.SiteCohomologyPresheaf

end
