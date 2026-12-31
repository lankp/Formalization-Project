/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/HypercohomologyEdge/EdgeMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Preliminaries.CohomologyOnSites.Localization.RestrictionOfModules
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.Postcomposition
public import Preliminaries.DerivedCategories.HomotopyCategory.AdjunctionComparison
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology

/-!
# The hypercohomology edge morphism on a ringed site

Let `(C, O)` be a ringed site, `U` an object of `C` and `K` an object of the unbounded derived
category of `O`-modules. The edge morphism `H^q(U, K) ⟶ Γ(U, H^q(K))` is the unit of sheafification
at the presheaf `U ↦ H^q(U, K)`, whose sheafification is the cohomology sheaf `H^q(K)`. The
universes of the site, of the rings and of the modules are independent.

## Main definitions

* `DCAG.Cohomology.HypercohomologyEdge.homotopySections`,
  `DCAG.Cohomology.HypercohomologyEdge.derivedSections`: the sections over `U` on the homotopy
  category and `RΓ(U, -)`.
* `DCAG.Cohomology.HypercohomologyEdge.homotopySectionsPresheaf`,
  `DCAG.Cohomology.HypercohomologyEdge.derivedSectionsPresheaf`: the same over all objects at once,
  with values in presheaves of modules.
* `DCAG.Cohomology.HypercohomologyEdge.sectionsEvaluationIso`: the value at `U` of the presheaf of
  cohomology is `H^q(U, K)`.
* `DCAG.Cohomology.HypercohomologyEdge.sheafificationCohomologyPresheafIso`: the sheafification of
  the presheaf of cohomology is the cohomology sheaf.
* `DCAG.Cohomology.HypercohomologyEdge.hypercohomologyEdge`: the edge morphism.

## References

* [Stacks Project, Tag 0BKZ](https://stacks.math.columbia.edu/tag/0BKZ)
* [Stacks Project, Tag 0BKV](https://stacks.math.columbia.edu/tag/0BKV)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Cohomology.HypercohomologyEdge

universe u v wRing wModule g

attribute [local instance] HasDerivedCategory.standard

open DCAG.Cohomology.SiteCohomologyPresheaf
open DCAG.Homology (mapHomotopyCategoryIso homotopyHomologyIso)

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Sheaf J RingCat.{wRing})
  [HasSheafify J AddCommGrpCat.{wModule}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{wModule}]

omit [HasSheafify J AddCommGrpCat.{wModule}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{wModule}] in
/-- Evaluation of sheaves of `O`-modules at an object of the site is additive. -/
lemma evaluation_additive (U : C) :
    (SheafOfModules.evaluation O (.op U) :
      SheafOfModules.{wModule} O ⥤ ModuleCat.{wModule} (O.obj.obj (.op U))).Additive := by
  dsimp [SheafOfModules.evaluation]
  infer_instance

attribute [local instance] evaluation_additive

/-- The functor of sections over `U` on the homotopy category, whose right derived functor is
`RΓ(U, -)`. -/
abbrev homotopySections (U : C) :
    HomotopyCategory (SheafOfModules.{wModule} O) (ComplexShape.up ℤ) ⥤
      DerivedCategory (ModuleCat.{wModule} (O.obj.obj (.op U))) :=
  (SheafOfModules.evaluation O (.op U)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh

/-- The forgetful functor to presheaves of modules on the homotopy category, whose right derived
functor consists of the derived sections over all objects of the site. -/
abbrev homotopySectionsPresheaf :
    HomotopyCategory (SheafOfModules.{wModule} O) (ComplexShape.up ℤ) ⥤
      DerivedCategory (PresheafOfModules.{wModule} O.obj) :=
  (SheafOfModules.forget O).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh

/-- The value at `U` of the cohomology of the complex of presheaves underlying a complex of sheaves
is the cohomology of its sections over `U`. -/
def homotopySectionsEvaluationIso (U : C) (q : ℤ) :
    homotopySectionsPresheaf O ⋙
        DerivedCategory.homologyFunctor (PresheafOfModules.{wModule} O.obj) q ⋙
        PresheafOfModules.evaluation O.obj (.op U) ≅
      homotopySections O U ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{wModule} (O.obj.obj (.op U))) q := by
  let c := ComplexShape.up ℤ
  let F := SheafOfModules.forget O
  let E := PresheafOfModules.evaluation O.obj (.op U)
  let Fmap := F.mapHomotopyCategory c
  let Emap := E.mapHomotopyCategory c
  let HqP := DerivedCategory.homologyFunctor (PresheafOfModules.{wModule} O.obj) q
  let HqM := DerivedCategory.homologyFunctor (ModuleCat.{wModule} (O.obj.obj (.op U))) q
  let hP := HomotopyCategory.homologyFunctor (PresheafOfModules.{wModule} O.obj) c q
  let hM := HomotopyCategory.homologyFunctor (ModuleCat.{wModule} (O.obj.obj (.op U))) c q
  let eL : ((Fmap ⋙ DerivedCategory.Qh) ⋙ HqP) ⋙ E ≅
      Fmap ⋙ ((DerivedCategory.Qh ⋙ HqP) ⋙ E) :=
    Functor.isoWhiskerRight (Functor.associator Fmap DerivedCategory.Qh HqP) E ≪≫
      Functor.associator Fmap (DerivedCategory.Qh ⋙ HqP) E
  let eFactor : (DerivedCategory.Qh ⋙ HqP) ⋙ E ≅ hP ⋙ E :=
    Functor.isoWhiskerRight (DerivedCategory.homologyFunctorFactorsh
      (PresheafOfModules.{wModule} O.obj) q) E
  let eH : Fmap ⋙ (hP ⋙ E) ≅ Fmap ⋙ (Emap ⋙ hM) :=
    Functor.isoWhiskerLeft Fmap (homotopyHomologyIso E q)
  let eComp : Fmap ⋙ (Emap ⋙ hM) ≅ (F ⋙ E).mapHomotopyCategory c ⋙ hM :=
    (Functor.associator Fmap Emap hM).symm ≪≫
      Functor.isoWhiskerRight (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ E)) c) hM
  let eHF : (F ⋙ E).mapHomotopyCategory c ⋙ hM ≅
      ((F ⋙ E).mapHomotopyCategory c ⋙ DerivedCategory.Qh) ⋙ HqM :=
    Functor.isoWhiskerLeft ((F ⋙ E).mapHomotopyCategory c)
      (DerivedCategory.homologyFunctorFactorsh
        (ModuleCat.{wModule} (O.obj.obj (.op U))) q).symm ≪≫
      (Functor.associator ((F ⋙ E).mapHomotopyCategory c) DerivedCategory.Qh HqM).symm
  exact (Functor.associator (Fmap ⋙ DerivedCategory.Qh) HqP E).symm ≪≫ eL ≪≫
    Functor.isoWhiskerLeft Fmap eFactor ≪≫ eH ≪≫ eComp ≪≫ eHF

/-- Sheafification of presheaves of `O`-modules preserves finite colimits. -/
lemma sheafification_preservesFiniteColimits :
    PreservesFiniteColimits (PresheafOfModules.sheafification (𝟙 O.obj) :
      PresheafOfModules.{wModule} O.obj ⥤ SheafOfModules.{wModule} O) :=
  ⟨fun _ _ _ ↦ (PresheafOfModules.sheafificationAdjunction
    (𝟙 O.obj)).leftAdjoint_preservesColimits.preservesColimitsOfShape⟩

/-- Sheafification of presheaves of `O`-modules is additive. -/
lemma sheafification_additive :
    (PresheafOfModules.sheafification (𝟙 O.obj) :
      PresheafOfModules.{wModule} O.obj ⥤ SheafOfModules.{wModule} O).Additive := by
  let a : PresheafOfModules.{wModule} O.obj ⥤ SheafOfModules.{wModule} O :=
    PresheafOfModules.sheafification (𝟙 O.obj)
  have : PreservesFiniteColimits a := sheafification_preservesFiniteColimits O
  have : a.PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_preserves_terminal_object
  have : PreservesBinaryBiproducts a := preservesBinaryBiproducts_of_preservesBinaryCoproducts a
  exact Functor.additive_of_preservesBinaryBiproducts a

attribute [local instance] sheafification_additive sheafification_preservesFiniteColimits

/-- The sheafification of the cohomology of the complex of presheaves underlying a complex of
sheaves is the cohomology sheaf of that complex. -/
def homotopySheafificationHomologyIso (q : ℤ) :
    (homotopySectionsPresheaf O ⋙
      DerivedCategory.homologyFunctor (PresheafOfModules.{wModule} O.obj) q) ⋙
        PresheafOfModules.sheafification (𝟙 O.obj) ≅
      HomotopyCategory.homologyFunctor (SheafOfModules.{wModule} O) (ComplexShape.up ℤ) q := by
  let A := SheafOfModules.{wModule} O
  let P := PresheafOfModules.{wModule} O.obj
  let c := ComplexShape.up ℤ
  let F := SheafOfModules.forget O
  let a : P ⥤ A := PresheafOfModules.sheafification (𝟙 O.obj)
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
    Functor.isoWhiskerLeft Fmap (homotopyHomologyIso a q)
  let eComp : Fmap ⋙ (amap ⋙ hA) ≅ (F ⋙ a).mapHomotopyCategory c ⋙ hA :=
    (Functor.associator Fmap amap hA).symm ≪≫
      Functor.isoWhiskerRight (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ a)) c) hA
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 O.obj)
  have hCounit : IsIso adj.counit := NatIso.isIso_of_isIso_app _
  let eF : F ⋙ a ≅ 𝟭 A := @asIso _ _ _ _ adj.counit hCounit
  let eHF : (F ⋙ a).mapHomotopyCategory c ⋙ hA ≅ hA :=
    Functor.isoWhiskerRight (mapHomotopyCategoryIso eF c) hA ≪≫
      Functor.isoWhiskerRight (Functor.mapHomotopyCategoryIdIso A c) hA ≪≫ Functor.leftUnitor hA
  exact eL ≪≫ Functor.isoWhiskerLeft Fmap eFactor ≪≫ eH ≪≫ eComp ≪≫ eHF

variable [IsGrothendieckAbelian.{g} (SheafOfModules.{wModule} O)]

/-- The unbounded derived functor `RΓ(U, -)` of the sections over an object `U` of a ringed site. -/
abbrev derivedSections (U : C) :
    DerivedCategory (SheafOfModules.{wModule} O) ⥤
      DerivedCategory (ModuleCat.{wModule} (O.obj.obj (.op U))) :=
  (homotopySections O U).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{wModule} O) (ComplexShape.up ℤ))

/-- The unbounded right derived functor of the forgetful functor to presheaves of modules. Its
cohomology in degree `q` is the presheaf `U ↦ H^q(U, K)`. -/
abbrev derivedSectionsPresheaf :
    DerivedCategory (SheafOfModules.{wModule} O) ⥤
      DerivedCategory (PresheafOfModules.{wModule} O.obj) :=
  (homotopySectionsPresheaf O).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{wModule} O) (ComplexShape.up ℤ))

omit [IsGrothendieckAbelian.{g} (SheafOfModules.{wModule} O)] in
/-- The cohomology functor on the derived category is the right derived functor of the cohomology
functor on the homotopy category. -/
lemma isRightDerivedFunctor_homologyFunctor (q : ℤ) :
    (DerivedCategory.homologyFunctor (SheafOfModules.{wModule} O) q).IsRightDerivedFunctor
      (DerivedCategory.homologyFunctorFactorsh (SheafOfModules.{wModule} O) q).inv
      (HomotopyCategory.quasiIso (SheafOfModules.{wModule} O) (ComplexShape.up ℤ)) :=
  (Functor.isRightDerivedFunctor_iff_of_inverts _ _
    (HomotopyCategory.homologyFunctor_inverts_quasiIso (SheafOfModules.{wModule} O)
      (ComplexShape.up ℤ) q)).2 inferInstance

/-- The value at `U` of the presheaf of cohomology of `K` in degree `q` is `H^q(U, K)`, naturally in
`K`. -/
def sectionsEvaluationIso (U : C) (q : ℤ) :
    derivedSectionsPresheaf O ⋙
        DerivedCategory.homologyFunctor (PresheafOfModules.{wModule} O.obj) q ⋙
        PresheafOfModules.evaluation O.obj (.op U) ≅
      derivedSections O U ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{wModule} (O.obj.obj (.op U))) q :=
  have := isRightDerivedFunctor_totalRightDerived_comp (homotopySectionsPresheaf O)
    (DerivedCategory.homologyFunctor (PresheafOfModules.{wModule} O.obj) q ⋙
      PresheafOfModules.evaluation O.obj (.op U))
  have := isRightDerivedFunctor_totalRightDerived_comp (homotopySections O U)
    (DerivedCategory.homologyFunctor (ModuleCat.{wModule} (O.obj.obj (.op U))) q)
  Functor.rightDerivedNatIso _ _
    (totalRightDerivedCompUnit (homotopySectionsPresheaf O) _)
    (totalRightDerivedCompUnit (homotopySections O U) _)
    (HomotopyCategory.quasiIso (SheafOfModules.{wModule} O) (ComplexShape.up ℤ))
    (homotopySectionsEvaluationIso O U q)

/-- The sheafification of the presheaf of cohomology of `K` in degree `q` is the cohomology sheaf
`H^q(K)`, naturally in `K`. See [Stacks, Tag 0BKV]. -/
def sheafificationCohomologyPresheafIso (q : ℤ) :
    derivedSectionsPresheaf O ⋙
        DerivedCategory.homologyFunctor (PresheafOfModules.{wModule} O.obj) q ⋙
        PresheafOfModules.sheafification (𝟙 O.obj) ≅
      DerivedCategory.homologyFunctor (SheafOfModules.{wModule} O) q :=
  have := isRightDerivedFunctor_homologyFunctor O q
  have := isRightDerivedFunctor_totalRightDerived_comp (homotopySectionsPresheaf O)
    (DerivedCategory.homologyFunctor (PresheafOfModules.{wModule} O.obj) q ⋙
      PresheafOfModules.sheafification (𝟙 O.obj))
  Functor.rightDerivedNatIso _ _
    (totalRightDerivedCompUnit (homotopySectionsPresheaf O) _)
    (DerivedCategory.homologyFunctorFactorsh (SheafOfModules.{wModule} O) q).inv
    (HomotopyCategory.quasiIso (SheafOfModules.{wModule} O) (ComplexShape.up ℤ))
    (homotopySheafificationHomologyIso O q)

/-- The unit of sheafification at the presheaf of cohomology in degree `q`, on sections over `U`. -/
def cohomologyPresheafUnit (U : C) (q : ℤ) :
    derivedSectionsPresheaf O ⋙
        DerivedCategory.homologyFunctor (PresheafOfModules.{wModule} O.obj) q ⋙
        PresheafOfModules.evaluation O.obj (.op U) ⟶
      (derivedSectionsPresheaf O ⋙
          DerivedCategory.homologyFunctor (PresheafOfModules.{wModule} O.obj) q ⋙
          PresheafOfModules.sheafification (𝟙 O.obj)) ⋙
        SheafOfModules.evaluation O (.op U) :=
  Functor.whiskerLeft (derivedSectionsPresheaf O ⋙
      DerivedCategory.homologyFunctor (PresheafOfModules.{wModule} O.obj) q)
    (Functor.whiskerRight (PresheafOfModules.sheafificationAdjunction (𝟙 O.obj)).unit
      (PresheafOfModules.evaluation O.obj (.op U)))

/-- The value of `cohomologyPresheafUnit` at an object of the derived category. -/
lemma cohomologyPresheafUnit_app (U : C) (q : ℤ)
    (K : DerivedCategory (SheafOfModules.{wModule} O)) :
    (cohomologyPresheafUnit O U q).app K =
      (PresheafOfModules.evaluation O.obj (.op U)).map
        ((PresheafOfModules.sheafificationAdjunction (𝟙 O.obj)).unit.app
          ((DerivedCategory.homologyFunctor (PresheafOfModules.{wModule} O.obj) q).obj
            ((derivedSectionsPresheaf O).obj K))) :=
  rfl

/-- The edge morphism `H^q(U, K) ⟶ Γ(U, H^q(K))`, naturally in `K`: the unit of sheafification at
the presheaf `V ↦ H^q(V, K)`, on sections over `U`. See [Stacks, Tag 0BKZ]. -/
def hypercohomologyEdge (U : C) (q : ℤ) :
    derivedSections O U ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{wModule} (O.obj.obj (.op U))) q ⟶
      DerivedCategory.homologyFunctor (SheafOfModules.{wModule} O) q ⋙
        SheafOfModules.evaluation O (.op U) :=
  (sectionsEvaluationIso O U q).inv ≫ cohomologyPresheafUnit O U q ≫
    Functor.whiskerRight (sheafificationCohomologyPresheafIso O q).hom
      (SheafOfModules.evaluation O (.op U))

/-- The value of the edge morphism at an object of the derived category. -/
lemma hypercohomologyEdge_app (U : C) (q : ℤ)
    (K : DerivedCategory (SheafOfModules.{wModule} O)) :
    (hypercohomologyEdge O U q).app K =
      (sectionsEvaluationIso O U q).inv.app K ≫ (cohomologyPresheafUnit O U q).app K ≫
        (SheafOfModules.evaluation O (.op U)).map
          ((sheafificationCohomologyPresheafIso O q).hom.app K) :=
  rfl

/-- The edge morphism at `K` is an isomorphism if and only if the unit of sheafification at the
presheaf of cohomology of `K` is one on sections over `U`. -/
lemma isIso_hypercohomologyEdge_app_iff (U : C) (q : ℤ)
    (K : DerivedCategory (SheafOfModules.{wModule} O)) :
    IsIso ((hypercohomologyEdge O U q).app K) ↔
      IsIso ((cohomologyPresheafUnit O U q).app K) := by
  rw [hypercohomologyEdge_app, isIso_comp_left_iff, isIso_comp_right_iff]

end DCAG.Cohomology.HypercohomologyEdge

end
