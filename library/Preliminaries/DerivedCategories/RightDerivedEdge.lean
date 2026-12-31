/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/RightDerivedEdge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Geometry.RingedSpace.SheafedSpace
public import Mathlib.Topology.Spectral.Basic
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianBaseChangeMap
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Preliminaries.Categories.Abelian.InjectiveResolution.DescHomotopy
public import Preliminaries.Categories.Abelian.InjectiveResolutionLift

/-!
# The edge morphism of a composite of right derived functors

Let `P : A ⥤ B` and `Q : B ⥤ D` be additive functors of abelian categories with injective
resolutions, such that `P` preserves injective objects. There is a natural morphism
`RⁿQ(P(X)) ⟶ Rⁿ(P ⋙ Q)(X)`. It is the edge morphism of the Grothendieck spectral sequence. For the
direct image `P = f_*` and the global sections `Q` it is the pullback `Hⁿ(Y, f_*(F)) ⟶ Hⁿ(X, F)`.

## Main definitions

* `DCAG.Cohomology.RightDerivedEdge.resolutionComparison`: the morphism from the injective
  resolution of `P(X)` to the image under `P` of that of `X`.
* `DCAG.Cohomology.RightDerivedEdge.edge`: the edge morphism.

## Main results

* `DCAG.Cohomology.RightDerivedEdge.edge_app_eq`: the edge morphism is given by every morphism of
  resolutions that is compatible with the augmentations.

## Implementation notes

The functors `(P ⋙ Q).mapHomologicalComplex c` and
`P.mapHomologicalComplex c ⋙ Q.mapHomologicalComplex c` agree by definition. The isomorphism
`isoRightDerivedObjComp` is `CategoryTheory.InjectiveResolution.isoRightDerivedObj` written with the
second one.

## References

* [Stacks Project, Tag 015M](https://stacks.math.columbia.edu/tag/015M)
* [Stacks Project, Tag 01F2](https://stacks.math.columbia.edu/tag/01F2)
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace DCAG.Cohomology.RightDerivedEdge

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B]
  {D : Type u₃} [Category.{v₃} D] [Abelian D]

/-- The image under `P` of a complex of injective objects is a complex of injective objects. -/
theorem injective_mapHomologicalComplex_obj (P : A ⥤ B) [P.Additive]
    [P.PreservesInjectiveObjects] (K : CochainComplex A ℕ) (hK : ∀ n, Injective (K.X n)) (n : ℕ) :
    Injective (((P.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).X n) :=
  P.injective_obj_of_injective (hK n)

omit [Abelian A] [Abelian B] in
/-- A functor maps a commutative square to a commutative square. -/
theorem map_comp_eq_map_comp (P : A ⥤ B) {W X Y Z : A} (a : W ⟶ X) (b : X ⟶ Z) (c : W ⟶ Y)
    (d : Y ⟶ Z) (h : a ≫ b = c ≫ d) :
    P.map a ≫ P.map b = P.map c ≫ P.map d := by
  rw [← P.map_comp, ← P.map_comp, h]

omit [Abelian A] [Abelian B] in
/-- An equality of composites for the compatibility with the augmentations. -/
theorem comp_aug_eq {W V V' U T₀ T₁ : B} (i : W ⟶ V) (a : V ⟶ V') (u : W ⟶ U) (j : U ⟶ V')
    (r : V' ⟶ T₁) (m : U ⟶ T₁) (c : V ⟶ T₀) (k : W ⟶ T₀) (e : T₀ ⟶ T₁)
    (ha : i ≫ a = u ≫ j) (hj : j ≫ r = m) (hc : i ≫ c = k) (hk : k ≫ e = u ≫ m) :
    i ≫ a ≫ r = i ≫ c ≫ e := by
  rw [← Category.assoc, ha, Category.assoc, hj, ← Category.assoc, hc, hk]

omit [Abelian A] [Abelian B] in
omit [Abelian A] [Abelian B] in
/-- A functor maps a commutative triangle to a commutative triangle. -/
theorem map_comp_eq_map (P : A ⥤ B) {W X Z : A} (a : W ⟶ X) (b : X ⟶ Z) (d : W ⟶ Z)
    (h : a ≫ b = d) : P.map a ≫ P.map b = P.map d := by
  rw [← P.map_comp, h]

/-- The composite `P(X) ⟶ P(I⁰) ⟶ P(I¹)` is zero, for an injective resolution `I` of `X`. -/
theorem map_ι_f_zero_comp_d (P : A ⥤ B) [P.Additive] {X : A} (I : InjectiveResolution X) :
    P.map (I.ι.f 0) ≫
        ((P.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).d 0 1 = 0 :=
  calc P.map (I.ι.f 0) ≫
        ((P.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).d 0 1
      = P.map (I.ι.f 0 ≫ I.cocomplex.d 0 1) := (P.map_comp _ _).symm
    _ = P.map 0 := congrArg (fun t ↦ P.map t) I.ι_f_zero_comp_complex_d
    _ = 0 := P.map_zero _ _

/-- Two morphisms from an injective resolution of `Z` to a complex of injective objects that agree
on the augmentation give the same morphism on the cohomology of the images under `Q`. -/
theorem homologyMap_map_eq_of_aug (Q : B ⥤ D) [Q.Additive] {Z : B} (J : InjectiveResolution Z)
    {K : CochainComplex B ℕ} (hK : ∀ n, Injective (K.X n)) (g h : J.cocomplex ⟶ K)
    (w : J.ι.f 0 ≫ g.f 0 = J.ι.f 0 ≫ h.f 0) (n : ℕ) :
    HomologicalComplex.homologyMap ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).map g) n =
      HomologicalComplex.homologyMap ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).map h) n :=
  have := hK
  InjectiveResolution.homologyMap_mapHomologicalComplex_map_eq Q g h
    (InjectiveResolution.ι_comp_ext g h w) n

section

variable [HasInjectiveResolutions A] [HasInjectiveResolutions B]
  (P : A ⥤ B) [P.Additive] [P.PreservesInjectiveObjects]

/-- The morphism from the injective resolution of `P(X)` to the image under `P` of the injective
resolution of `X`, compatible with the augmentations. -/
def resolutionComparison (X : A) :
    (injectiveResolution (P.obj X)).cocomplex ⟶
      (P.mapHomologicalComplex (ComplexShape.up ℕ)).obj (injectiveResolution X).cocomplex :=
  CategoryTheory.InjectiveResolution.descToComplex (injectiveResolution (P.obj X)) _
    (injective_mapHomologicalComplex_obj P _ (injectiveResolution X).injective)
    (P.map ((injectiveResolution X).ι.f 0)) (map_ι_f_zero_comp_d P (injectiveResolution X))

/-- The morphism `resolutionComparison` is compatible with the augmentations. -/
@[reassoc]
theorem ι_f_zero_comp_resolutionComparison (X : A) :
    (injectiveResolution (P.obj X)).ι.f 0 ≫ (resolutionComparison P X).f 0 =
      P.map ((injectiveResolution X).ι.f 0) :=
  CategoryTheory.InjectiveResolution.ι_comp_descToComplex _ _ _ _ _

variable (Q : B ⥤ D) [Q.Additive]

/-- The isomorphism of `Rⁿ(P ⋙ Q)(X)` with the cohomology of `Q(P(I))`, for an injective resolution
`I` of `X`. -/
def isoRightDerivedObjComp {X : A} (I : InjectiveResolution X) (n : ℕ) :
    ((P ⋙ Q).rightDerived n).obj X ≅
      (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).obj
        ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).obj
          ((P.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)) :=
  I.isoRightDerivedObj (P ⋙ Q) n

omit [HasInjectiveResolutions B] [P.PreservesInjectiveObjects] in
/-- The isomorphism `isoRightDerivedObjComp` is natural. -/
@[reassoc]
theorem isoRightDerivedObjComp_inv_naturality {X Y : A} (g : X ⟶ Y) (I : InjectiveResolution X)
    (J : InjectiveResolution Y) (φ : I.cocomplex ⟶ J.cocomplex)
    (comm : I.ι.f 0 ≫ φ.f 0 = g ≫ J.ι.f 0) (n : ℕ) :
    (isoRightDerivedObjComp P Q I n).inv ≫ ((P ⋙ Q).rightDerived n).map g =
      (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).map
          ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).map
            ((P.mapHomologicalComplex (ComplexShape.up ℕ)).map φ)) ≫
        (isoRightDerivedObjComp P Q J n).inv :=
  InjectiveResolution.isoRightDerivedObj_inv_naturality g I J φ comm (P ⋙ Q) n

/-- Let `I`, `I'`, `J` and `J'` be injective resolutions of `X`, `Y`, `P(X)` and `P(Y)`. Two
morphisms `J ⟶ P(I)` and `J' ⟶ P(I')` that are compatible with the augmentations give morphisms from
`RⁿQ(P(-))` to `Rⁿ(P ⋙ Q)` at `X` and at `Y` that are compatible with every morphism `X ⟶ Y`. -/
private theorem map_comp_comparison (n : ℕ) {X Y : A} (g : X ⟶ Y) (I : InjectiveResolution X)
    (I' : InjectiveResolution Y) (J : InjectiveResolution (P.obj X))
    (J' : InjectiveResolution (P.obj Y))
    (φ : J.cocomplex ⟶ (P.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)
    (hφ : J.ι.f 0 ≫ φ.f 0 = P.map (I.ι.f 0))
    (φ' : J'.cocomplex ⟶ (P.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex)
    (hφ' : J'.ι.f 0 ≫ φ'.f 0 = P.map (I'.ι.f 0)) :
    (Q.rightDerived n).map (P.map g) ≫ (J'.isoRightDerivedObj Q n).hom ≫
        (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).map
          ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).map φ') ≫
        (isoRightDerivedObjComp P Q I' n).inv =
      ((J.isoRightDerivedObj Q n).hom ≫
        (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).map
          ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) ≫
        (isoRightDerivedObjComp P Q I n).inv) ≫ ((P ⋙ Q).rightDerived n).map g := by
  have ha := InjectiveResolution.desc_commutes_zero (P.map g) J' J
  have hb := InjectiveResolution.desc_commutes_zero g I' I
  simp only [Category.assoc]
  rw [InjectiveResolution.isoRightDerivedObj_hom_naturality_assoc (P.map g) J J'
      (InjectiveResolution.desc (P.map g) J' J) ha Q n,
    isoRightDerivedObjComp_inv_naturality P Q g I I' (InjectiveResolution.desc g I' I) hb n]
  refine (cancel_epi _).mpr ?_
  simp only [← Category.assoc]
  refine (cancel_mono _).mpr ?_
  simp only [← CategoryTheory.Functor.map_comp]
  exact homologyMap_map_eq_of_aug Q J (injective_mapHomologicalComplex_obj P _ I'.injective)
    (InjectiveResolution.desc (P.map g) J' J ≫ φ')
    (φ ≫ (P.mapHomologicalComplex (ComplexShape.up ℕ)).map (InjectiveResolution.desc g I' I))
    (comp_aug_eq _ _ _ _ _ _ _ _ _ ha hφ' hφ (map_comp_eq_map_comp P _ _ _ _ hb)) n

/-- The edge morphism `RⁿQ(P(X)) ⟶ Rⁿ(P ⋙ Q)(X)`. -/
def edge (n : ℕ) : P ⋙ Q.rightDerived n ⟶ (P ⋙ Q).rightDerived n where
  app X := ((injectiveResolution (P.obj X)).isoRightDerivedObj Q n).hom ≫
    (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).map
      ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).map (resolutionComparison P X)) ≫
    (isoRightDerivedObjComp P Q (injectiveResolution X) n).inv
  naturality _ _ g := by
    exact map_comp_comparison P Q n g _ _ _ _ _
      (ι_f_zero_comp_resolutionComparison P _) _ (ι_f_zero_comp_resolutionComparison P _)

/-- Let `I` be an injective resolution of `X` and `J` one of `P(X)`. Every morphism `J ⟶ P(I)` that
is compatible with the augmentations gives the edge morphism. -/
theorem edge_app_eq (n : ℕ) {X : A} (I : InjectiveResolution X)
    (J : InjectiveResolution (P.obj X))
    (φ : J.cocomplex ⟶ (P.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)
    (hφ : J.ι.f 0 ≫ φ.f 0 = P.map (I.ι.f 0)) :
    (edge P Q n).app X = (J.isoRightDerivedObj Q n).hom ≫
      HomologicalComplex.homologyMap
        ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) n ≫
      (I.isoRightDerivedObj (P ⋙ Q) n).inv := by
  have h := map_comp_comparison P Q n (𝟙 X) (injectiveResolution X) I
    (injectiveResolution (P.obj X)) J (resolutionComparison P X)
    (ι_f_zero_comp_resolutionComparison P X) φ hφ
  rw [P.map_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact (h.trans (Category.comp_id _)).symm

end

end DCAG.Cohomology.RightDerivedEdge

end
