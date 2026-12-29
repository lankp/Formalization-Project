/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/BaseChangeHigher/ConnectingMapCompatibility.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
public import Preliminaries.DerivedCategories.ConnectingMorphismNatTrans
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import SchemeTheory.EtaleCohomology.BaseChangeHigher.BaseChangeCondition

/-!
# The base change map and the connecting morphisms

Let `h ≫ f' = e ≫ g` be a commutative square of schemes as in [Stacks, Tag 0F02] and let
`0 ⟶ F ⟶ I ⟶ Q ⟶ 0` be a short exact sequence of abelian sheaves on the small étale site of `T`.
The comparison diagram of [Stacks, Tag 0F03] needs the two connecting morphisms
`(f')⁻¹R ⁿg_* Q ⟶ (f')⁻¹R ⁿ⁺¹g_* F` and `R ⁿh_* e⁻¹Q ⟶ R ⁿ⁺¹h_* e⁻¹F` and the commutativity of
the square they form with the base change maps of [Stacks, Tag 0F02] in degrees `n` and `n + 1`.
This file constructs those two connecting morphisms and proves that square commutes.

Both connecting morphisms are the ones the long exact homology sequence of the bounded below
derived category attaches to the distinguished triangle `F[0] ⟶ I[0] ⟶ Q[0] ⟶ F[0]⟦1⟧` of the
short exact sequence, read through the identifications `baseChangeSourceIso` and
`baseChangeTargetIso` of `(f')⁻¹R ⁿg_*` and `R ⁿh_* e⁻¹` with cohomology of the bounded below
derived composites. The base change map in degree `n` is by construction the degree-`n`
cohomology of the derived comparison `smallEtaleDerivedBaseChangeAb`, so the square to be proved
is, after the identifications are stripped off, the compatibility of that single natural
transformation of functors on derived categories with the connecting morphisms — which is
`DCAG.Triangulated.homologySequenceδ_natTrans` as soon as the transformation is compatible
with the shift.

That compatibility with the shift is reduced, by
`DCAG.EtaleCohomology.natTransCommShift_smallEtaleDerivedBaseChangeAb`, to two statements about
*underived*, degreewise data on bounded below homotopy categories: that a natural transformation
of additive functors applied degreewise commutes with the shift, and that the comparison
isomorphism of a composite of two such degreewise functors does. The reduction runs through two
general steps, `DCAG.Cohomology.BaseChange.natTransCommShift_derived` and
`DCAG.Cohomology.BaseChange.natTransCommShift_onHomotopy`, which apply to any square of
additive functors, not only to the small étale sites.

Both degreewise statements are proved here, in each case by first proving the statement for
cochain complexes, then transporting it to the homotopy category of all cochain complexes along
the quotient functor, which is surjective on objects, and finally transporting it to the bounded
below subcategory along its inclusion, which is faithful. The three functors on bounded below
homotopy categories that occur are lifts through the full subcategory of bounded below complexes,
and the two criteria `DCAG.Triangulated.natTransCommShift_lift` and
`DCAG.Triangulated.natTransCommShift_liftComp` carry the compatibility down to such a lift from
the ambient homotopy category. The derived base change comparison is therefore compatible with
the shift unconditionally (`DCAG.EtaleCohomology.commShift_smallEtaleDerivedBaseChangeAb`), and
so is the commuting square (`DCAG.EtaleCohomology.higherBaseChangeMapAb_comm'`).

## Main results

* `DCAG.Cohomology.BaseChange.natTransCommShift_mapHomologicalComplex`,
  `DCAG.Cohomology.BaseChange.natTransCommShift_mapHomotopyCategory`,
  `DCAG.Cohomology.BaseChange.natTransCommShift_mapPlus` — a natural
  transformation of additive functors applied degreewise to cochain complexes, to their
  homotopy category, and to the bounded below homotopy category, commutes with the shift.
* `DCAG.Cohomology.BaseChange.natTransCommShift_mapHomologicalComplexCompIso`,
  `DCAG.Cohomology.BaseChange.natTransCommShift_mapHomotopyCategoryCompIso`,
  `DCAG.Cohomology.BaseChange.natTransCommShift_mapHomotopyCategoryPlusCompIso` — the
  comparison isomorphism of a composite of additive functors applied degreewise to cochain
  complexes, to their homotopy category, and to the bounded below homotopy category, commutes
  with the shift.
* `DCAG.Cohomology.BaseChange.natTransCommShift_derived` — the derived descent of a comparison
  of a square of additive functors is compatible with the shift as soon as the comparison on
  bounded below homotopy categories is.
* `DCAG.Cohomology.BaseChange.natTransCommShift_onHomotopy` — the comparison on bounded below
  homotopy categories is compatible with the shift as soon as its degreewise ingredients are.

## References

* [Stacks Project, Tag 0F02](https://stacks.math.columbia.edu/tag/0F02)
* [Stacks Project, Tag 0F03](https://stacks.math.columbia.edu/tag/0F03)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace DCAG.Cohomology.BaseChange

/-! ### Degreewise natural transformations and the shift -/

section Degreewise

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] (τ : F ⟶ G)

/-- **A natural transformation applied degreewise to cochain complexes is compatible with the
shift.** Both commutation isomorphisms are the identity in every degree, and the two sides of
the compatibility are `τ` in the shifted degree. -/
public theorem natTransCommShift_mapHomologicalComplex :
    NatTrans.CommShift (NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)) ℤ := by
  constructor
  intro a
  ext K i
  simp only [Functor.whiskerRight_app, Functor.whiskerLeft_app, NatTrans.comp_app,
    HomologicalComplex.comp_f, Functor.mapHomologicalComplex_commShiftIso_hom_app_f,
    Category.id_comp, Category.comp_id]
  rfl

/-- The degreewise transformation on the homotopy category, whiskered by the quotient functor, is
the degreewise transformation on complexes read through the comparison isomorphisms of
`CategoryTheory.Functor.mapHomotopyCategoryFactors`. -/
public theorem whiskerLeft_quotient_mapHomotopyCategory :
    Functor.whiskerLeft (HomotopyCategory.quotient C (ComplexShape.up ℤ))
      (NatTrans.mapHomotopyCategory τ (ComplexShape.up ℤ)) =
    (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom ≫
      Functor.whiskerRight (NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ))
        (HomotopyCategory.quotient D (ComplexShape.up ℤ)) ≫
      (G.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv := by
  ext K
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **A natural transformation applied degreewise to the homotopy category of cochain complexes
is compatible with the shift.** Every object of the homotopy category is the image of a complex,
so the compatibility may be checked after whiskering by the quotient functor, where it is the
compatibility on complexes conjugated by two shift-compatible isomorphisms. -/
public theorem natTransCommShift_mapHomotopyCategory :
    NatTrans.CommShift (NatTrans.mapHomotopyCategory τ (ComplexShape.up ℤ)) ℤ := by
  have := natTransCommShift_mapHomologicalComplex τ
  refine DCAG.Triangulated.natTransCommShift_of_whiskerLeft ℤ
    (HomotopyCategory.quotient C (ComplexShape.up ℤ))
    HomotopyCategory.quotient_obj_surjective _ ?_
  rw [whiskerLeft_quotient_mapHomotopyCategory τ]
  infer_instance

end Degreewise

/-! ### Comparison isomorphisms for composites of degreewise functors -/

section CompIso

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Preadditive C] [Preadditive D] [Preadditive E]

/-- **The composite of two degreewise functors on the homotopy category is induced by the
composite of the degreewise functors on cochain complexes.** This is the two-step analogue of
`CategoryTheory.Functor.mapHomotopyCategoryFactors`, assembled from two copies of it. -/
public def mapHomotopyCategoryCompFactors (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive] :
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

/-- **The two-step comparison isomorphism is compatible with the shift.** Each of its five
factors is: the associators and the two one-step comparison isomorphisms are. -/
public theorem natTransCommShift_mapHomotopyCategoryCompFactors (F : C ⥤ D) (G : D ⥤ E)
    [F.Additive] [G.Additive] :
    NatTrans.CommShift (mapHomotopyCategoryCompFactors F G).hom ℤ := by
  dsimp only [mapHomotopyCategoryCompFactors, Iso.trans_hom, Iso.symm_hom,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom]
  infer_instance

/-- The two-step comparison isomorphism is the identity at the image of a cochain complex. -/
public theorem mapHomotopyCategoryCompFactors_hom_app (F : C ⥤ D) (G : D ⥤ E)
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

/-- **The comparison isomorphism of a composite of additive functors applied degreewise to
cochain complexes is compatible with the shift.** Every commutation isomorphism involved is the
identity in each degree, and both sides of the compatibility are `e` in the shifted degree. -/
public theorem natTransCommShift_mapHomologicalComplexCompIso :
    NatTrans.CommShift (Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℤ)).hom ℤ := by
  constructor
  intro a
  ext K i
  simp [Functor.commShiftIso_comp_hom_app]

/-- The comparison isomorphism on the homotopy category, whiskered by the quotient functor, is
the comparison isomorphism on complexes read through the two comparison isomorphisms of
`mapHomotopyCategoryCompFactors` and `CategoryTheory.Functor.mapHomotopyCategoryFactors`. -/
public theorem whiskerLeft_quotient_mapHomotopyCategoryCompIso :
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

/-- **The comparison isomorphism of a composite of additive functors applied degreewise to the
homotopy category of cochain complexes is compatible with the shift.** Every object of the
homotopy category is the image of a complex, so the compatibility may be checked after whiskering
by the quotient functor, where it is the comparison on complexes conjugated by two
shift-compatible isomorphisms. -/
public theorem natTransCommShift_mapHomotopyCategoryCompIso :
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

/-- **The comparison isomorphism of a composite of additive functors applied degreewise to the
bounded below homotopy category is compatible with the shift.** The three functors involved are
lifts through the full subcategories of bounded below complexes, and the comparison isomorphism
lifts the one on the homotopy category of all cochain complexes. -/
public theorem natTransCommShift_mapHomotopyCategoryPlusCompIso :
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

/-! ### Degreewise constructions on the bounded below homotopy category -/

section DegreewisePlus

variable {A D : Type*} [Category* A] [Category* D] [Abelian A] [Abelian D]

/-- **A natural transformation applied degreewise on the bounded below homotopy category is
compatible with the shift.** The functors it goes between are the lifts through the full
subcategory of bounded below complexes of the degreewise functors on the homotopy category of all
cochain complexes, and `mapPlus τ` lifts the degreewise transformation there, which is compatible
with the shift by `natTransCommShift_mapHomotopyCategory`. -/
public theorem natTransCommShift_mapPlus {E H : A ⥤ D} [E.Additive] [H.Additive] (τ : E ⟶ H) :
    NatTrans.CommShift (mapPlus τ) ℤ := by
  have := natTransCommShift_mapHomotopyCategory τ
  exact DCAG.Triangulated.natTransCommShift_lift (HomotopyCategory.plus D) ℤ _ _
    (Functor.whiskerLeft (HomotopyCategory.Plus.ι A)
      (NatTrans.mapHomotopyCategory τ (ComplexShape.up ℤ)))
    inferInstance (mapPlus τ) (fun _ ↦ rfl)

end DegreewisePlus

/-! ### Shift-compatibility of a descended base change comparison -/

section DerivedShift

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] DCAG.DerivedIndexing.commShiftRightDerivedFunctorPlus

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C]
  (F : A ⥤ B) (F' : C ⥤ D) (G : B ⥤ D) (G' : A ⥤ C)
  [F.Additive] [F'.Additive] [G.Additive] [G'.Additive]

/-- **The comparison on bounded below homotopy categories is compatible with the shift as soon
as its ingredients are.** `onHomotopy` is built from the comparison `e` for `RG`, the degreewise
transformation `mapPlus τ`, the two comparison isomorphisms for composites of degreewise
functors, and the derived-functor units of `RG'` and `RF'`; the units are compatible with the
shift, and the four remaining ingredients are the hypotheses. -/
public theorem natTransCommShift_onHomotopy (τ : F ⋙ G ⟶ G' ⋙ F')
    (e : G.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ≅
      DerivedCategory.Plus.Qh ⋙ G.rightDerivedFunctorPlus)
    (he : NatTrans.CommShift e.hom ℤ)
    (hτ : NatTrans.CommShift (mapPlus τ) ℤ)
    (h₁ : NatTrans.CommShift
      (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).hom ℤ)
    (h₂ : NatTrans.CommShift
      (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (G' ⋙ F'))).hom ℤ) :
    NatTrans.CommShift (onHomotopy F F' G G' τ e) ℤ := by
  have := DCAG.DerivedIndexing.natTransCommShiftRightDerivedFunctorPlusUnit F'
  have := DCAG.DerivedIndexing.natTransCommShiftRightDerivedFunctorPlusUnit G'
  dsimp only [onHomotopy]
  infer_instance

/-- **The derived descent of a comparison is compatible with the shift as soon as the comparison
on bounded below homotopy categories is.** `derived` is the unique natural transformation out of
`RF ⋙ RG` through which `onHomotopy` factors, and `RF ⋙ RG` is a right derived functor with a
unit compatible with the shift, so the descent inherits the compatibility. -/
public theorem natTransCommShift_derived (τ : F ⋙ G ⟶ G' ⋙ F')
    (e : G.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ≅
      DerivedCategory.Plus.Qh ⋙ G.rightDerivedFunctorPlus)
    (hβ : NatTrans.CommShift (onHomotopy F F' G G' τ e) ℤ) :
    NatTrans.CommShift (derived F F' G G' τ e) ℤ := by
  have := DCAG.DerivedIndexing.natTransCommShiftRightDerivedFunctorPlusUnit F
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

end
