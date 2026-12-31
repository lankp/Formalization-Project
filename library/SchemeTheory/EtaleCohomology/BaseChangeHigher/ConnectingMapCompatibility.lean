/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/BaseChangeHigher/ConnectingMapCompatibility.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianBaseChangeMap
public import Preliminaries.DerivedCategories.ConnectingMorphismNatTrans
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.EtaleCohomology.BaseChangeHigher.BaseChangeCondition
import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic

/-!
# The base change map commutes with the shift

A natural transformation `τ : G ∘ F ⟶ F' ∘ G'` of additive functors defines a transformation
`RG ∘ RF ⟶ RF' ∘ RG'` on bounded below derived categories.

## Main results

* `DCAG.Cohomology.BaseChange.natTransCommShift_mapPlus`: a natural transformation commutes with the
  shift on bounded below homotopy categories.
* `DCAG.Cohomology.BaseChange.natTransCommShift_derived`: the transformation on derived categories
  commutes with the shift.

## References

* [Stacks Project, Tag 0F03](https://stacks.math.columbia.edu/tag/0F03)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace DCAG.Cohomology.BaseChange

section Degreewise

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] (τ : F ⟶ G)

/-- A natural transformation of additive functors commutes with the shift of cochain complexes. -/
theorem natTransCommShift_mapHomologicalComplex :
    NatTrans.CommShift (NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)) ℤ := by
  constructor
  intro a
  ext K i
  simp only [Functor.whiskerRight_app, Functor.whiskerLeft_app, NatTrans.comp_app,
    HomologicalComplex.comp_f, Functor.mapHomologicalComplex_commShiftIso_hom_app_f,
    Category.id_comp, Category.comp_id]
  rfl

/-- The transformation on homotopy categories is induced by that on complexes. -/
theorem whiskerLeft_quotient_mapHomotopyCategory :
    Functor.whiskerLeft (HomotopyCategory.quotient C (ComplexShape.up ℤ))
      (NatTrans.mapHomotopyCategory τ (ComplexShape.up ℤ)) =
    (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom ≫
      Functor.whiskerRight (NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ))
        (HomotopyCategory.quotient D (ComplexShape.up ℤ)) ≫
      (G.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv := by
  ext K
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A natural transformation of additive functors commutes with the shift on homotopy categories. -/
theorem natTransCommShift_mapHomotopyCategory :
    NatTrans.CommShift (NatTrans.mapHomotopyCategory τ (ComplexShape.up ℤ)) ℤ := by
  have := natTransCommShift_mapHomologicalComplex τ
  refine DCAG.Triangulated.natTransCommShift_of_whiskerLeft ℤ
    (HomotopyCategory.quotient C (ComplexShape.up ℤ))
    HomotopyCategory.quotient_obj_surjective _ ?_
  rw [whiskerLeft_quotient_mapHomotopyCategory τ]
  infer_instance

end Degreewise

section CompIso

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Preadditive C] [Preadditive D] [Preadditive E]

/-- The composition of the functors on homotopy categories is induced by the composition on
complexes. -/
def mapHomotopyCategoryCompFactors (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive] :
    HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙
        (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          G.mapHomotopyCategory (ComplexShape.up ℤ)) ≅
      (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          G.mapHomologicalComplex (ComplexShape.up ℤ)) ⋙
        HomotopyCategory.quotient E (ComplexShape.up ℤ) :=
  (Functor.associator (HomotopyCategory.quotient C (ComplexShape.up ℤ))
      (F.mapHomotopyCategory (ComplexShape.up ℤ))
      (G.mapHomotopyCategory (ComplexShape.up ℤ))).symm ≪≫
    Functor.isoWhiskerRight (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ))
      (G.mapHomotopyCategory (ComplexShape.up ℤ)) ≪≫
    Functor.associator (F.mapHomologicalComplex (ComplexShape.up ℤ))
      (HomotopyCategory.quotient D (ComplexShape.up ℤ))
      (G.mapHomotopyCategory (ComplexShape.up ℤ)) ≪≫
    Functor.isoWhiskerLeft (F.mapHomologicalComplex (ComplexShape.up ℤ))
      (G.mapHomotopyCategoryFactors (ComplexShape.up ℤ)) ≪≫
    (Functor.associator (F.mapHomologicalComplex (ComplexShape.up ℤ))
      (G.mapHomologicalComplex (ComplexShape.up ℤ))
      (HomotopyCategory.quotient E (ComplexShape.up ℤ))).symm

/-- The isomorphism `mapHomotopyCategoryCompFactors` commutes with the shift. -/
theorem natTransCommShift_mapHomotopyCategoryCompFactors (F : C ⥤ D) (G : D ⥤ E)
    [F.Additive] [G.Additive] :
    NatTrans.CommShift (mapHomotopyCategoryCompFactors F G).hom ℤ := by
  dsimp only [mapHomotopyCategoryCompFactors, Iso.trans_hom, Iso.symm_hom,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom]
  infer_instance

/-- The isomorphism `mapHomotopyCategoryCompFactors` is the identity at a complex. -/
theorem mapHomotopyCategoryCompFactors_hom_app (F : C ⥤ D) (G : D ⥤ E)
    [F.Additive] [G.Additive] (K : HomologicalComplex C (ComplexShape.up ℤ)) :
    (mapHomotopyCategoryCompFactors F G).hom.app K = 𝟙 _ := by
  simp only [mapHomotopyCategoryCompFactors, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.mapHomotopyCategoryFactors,
    Category.id_comp, Category.comp_id]
  refine Eq.trans ?_ ((Category.comp_id ((G.mapHomotopyCategory (ComplexShape.up ℤ)).map
    (𝟙 ((F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      HomotopyCategory.quotient D (ComplexShape.up ℤ)).obj K)))).trans
    ((G.mapHomotopyCategory (ComplexShape.up ℤ)).map_id _))
  rfl

variable {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E} (e : F ⋙ G ≅ H)
  [F.Additive] [G.Additive] [H.Additive]

/-- The isomorphism of `G ∘ F` with `H` on cochain complexes commutes with the shift. -/
theorem natTransCommShift_mapHomologicalComplexCompIso :
    NatTrans.CommShift (Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℤ)).hom ℤ := by
  constructor
  intro a
  ext K i
  simp [Functor.commShiftIso_comp_hom_app]

/-- The isomorphism of `G ∘ F` with `H` on homotopy categories is induced by that on complexes. -/
theorem whiskerLeft_quotient_mapHomotopyCategoryCompIso :
    Functor.whiskerLeft (HomotopyCategory.quotient C (ComplexShape.up ℤ))
        (Functor.mapHomotopyCategoryCompIso e (ComplexShape.up ℤ)).hom =
      (mapHomotopyCategoryCompFactors F G).hom ≫
        Functor.whiskerRight (Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℤ)).hom
          (HomotopyCategory.quotient E (ComplexShape.up ℤ)) ≫
        (H.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv := by
  ext K
  dsimp only [NatTrans.comp_app]
  rw [mapHomotopyCategoryCompFactors_hom_app F G K]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The isomorphism of `G ∘ F` with `H` on homotopy categories commutes with the shift. -/
theorem natTransCommShift_mapHomotopyCategoryCompIso :
    NatTrans.CommShift (Functor.mapHomotopyCategoryCompIso e (ComplexShape.up ℤ)).hom ℤ := by
  have := natTransCommShift_mapHomologicalComplexCompIso e
  exact DCAG.Triangulated.natTransCommShift_of_whiskerLeft_eq ℤ
    (HomotopyCategory.quotient C (ComplexShape.up ℤ))
    HomotopyCategory.quotient_obj_surjective _ (mapHomotopyCategoryCompFactors F G)
    (H.mapHomotopyCategoryFactors (ComplexShape.up ℤ))
    (Functor.whiskerRight (Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℤ)).hom
      (HomotopyCategory.quotient E (ComplexShape.up ℤ)))
    (natTransCommShift_mapHomotopyCategoryCompFactors F G) inferInstance inferInstance
    (whiskerLeft_quotient_mapHomotopyCategoryCompIso e)

/-- The isomorphism of `G ∘ F` with `H` on bounded below homotopy categories commutes with the
shift. -/
theorem natTransCommShift_mapHomotopyCategoryPlusCompIso :
    NatTrans.CommShift (Functor.mapHomotopyCategoryPlusCompIso e).hom ℤ := by
  have := natTransCommShift_mapHomotopyCategoryCompIso e
  exact DCAG.Triangulated.natTransCommShift_liftComp (HomotopyCategory.plus D)
    (HomotopyCategory.plus E) ℤ _ _ _
    ((Functor.associator (HomotopyCategory.Plus.ι C) (F.mapHomotopyCategory (ComplexShape.up ℤ))
        (G.mapHomotopyCategory (ComplexShape.up ℤ))).hom ≫
      Functor.whiskerLeft (HomotopyCategory.Plus.ι C)
        (Functor.mapHomotopyCategoryCompIso e (ComplexShape.up ℤ)).hom)
    inferInstance (Functor.mapHomotopyCategoryPlusCompIso e).hom
    (fun _ ↦ (Category.id_comp _).symm)

end CompIso

section DegreewisePlus

variable {A D : Type*} [Category* A] [Category* D] [Abelian A] [Abelian D]

/-- A natural transformation of additive functors commutes with the shift on bounded below homotopy
categories. -/
theorem natTransCommShift_mapPlus {E H : A ⥤ D} [E.Additive] [H.Additive] (τ : E ⟶ H) :
    NatTrans.CommShift (mapPlus τ) ℤ := by
  have := natTransCommShift_mapHomotopyCategory τ
  exact DCAG.Triangulated.natTransCommShift_lift (HomotopyCategory.plus D) ℤ _ _
    (Functor.whiskerLeft (HomotopyCategory.Plus.ι A)
      (NatTrans.mapHomotopyCategory τ (ComplexShape.up ℤ)))
    inferInstance (mapPlus τ) (fun _ ↦ rfl)

end DegreewisePlus

section DerivedShift

attribute [local instance] HasDerivedCategory.standard
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C]
  (F : A ⥤ B) (F' : C ⥤ D) (G : B ⥤ D) (G' : A ⥤ C)
  [F.Additive] [F'.Additive] [G.Additive] [G'.Additive]

/-- The transformation `onHomotopy` of a square of functors commutes with the shift if its factors
do. -/
theorem natTransCommShift_onHomotopy (τ : F ⋙ G ⟶ G' ⋙ F')
    (e : G.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ≅
      DerivedCategory.Plus.Qh ⋙ G.rightDerivedFunctorPlus)
    (he : NatTrans.CommShift e.hom ℤ)
    (hτ : NatTrans.CommShift (mapPlus τ) ℤ)
    (h₁ : NatTrans.CommShift
      (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).hom ℤ)
    (h₂ : NatTrans.CommShift
      (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (G' ⋙ F'))).hom ℤ) :
    NatTrans.CommShift (onHomotopy F F' G G' τ e) ℤ := by
  dsimp only [onHomotopy]
  infer_instance

/-- The transformation `derived` of a square of functors commutes with the shift if `onHomotopy`
does. -/
theorem natTransCommShift_derived (τ : F ⋙ G ⟶ G' ⋙ F')
    (e : G.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ≅
      DerivedCategory.Plus.Qh ⋙ G.rightDerivedFunctorPlus)
    (hβ : NatTrans.CommShift (onHomotopy F F' G G' τ e) ℤ) :
    NatTrans.CommShift (derived F F' G G' τ e) ℤ := by
  let α := Functor.whiskerRight F.rightDerivedFunctorPlusUnith G.rightDerivedFunctorPlus ≫
    (Functor.associator DerivedCategory.Plus.Qh F.rightDerivedFunctorPlus
      G.rightDerivedFunctorPlus).hom
  let _ : (F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus).IsRightDerivedFunctor α
      (HomotopyCategory.Plus.quasiIso A) :=
    (HomotopyCategory.Plus.localizerMorphism_derives _).isRightDerivedFunctor_of_isIso α
      (fun K ↦ by dsimp [α]; infer_instance)
  exact DCAG.Triangulated.natTransCommShift_rightDerivedDesc
    (F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus) α
    (HomotopyCategory.Plus.quasiIso A) ℤ
    (G'.rightDerivedFunctorPlus ⋙ F'.rightDerivedFunctorPlus) (onHomotopy F F' G G' τ e)

end DerivedShift

end DCAG.Cohomology.BaseChange
