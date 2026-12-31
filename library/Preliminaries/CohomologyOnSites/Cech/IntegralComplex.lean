/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Cech/IntegralComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Preliminaries.CohomologyOnSites.Cech.ComplexAlongACoefficientFunctor
import Preliminaries.Tags.StacksAttribute

/-!
# The integral Čech complex of a family of morphisms

Let `{U_i ⟶ X}` be a family of morphisms, and let `ℤ_U` be the presheaf `V ↦ ℤ[Hom(V, U)]` of free
abelian groups. The integral Čech complex of the family is the complex of presheaves with the term
`⨁_{(i_0, …, i_p)} ℤ_{U_{i_0} ×_X ⋯ ×_X U_{i_p}}` in degree `p`. The complex of morphisms from it
to a presheaf `F` is the Čech complex of `F`.

## Main definitions

* `DCAG.CechSite.freeAbelianYoneda`: the functor `U ↦ ℤ_U`.
* `DCAG.CechSite.integralCechComplex`: the integral Čech complex.
* `DCAG.CechSite.homIntegralCechComplexIso`: the isomorphism of the complex of morphisms to `F` with
  the Čech complex of `F`, functorial in `F`.

## References

* [Stacks Project, Tag 03AS](https://stacks.math.columbia.edu/tag/03AS)
* [SGA 4, Exposé Vbis, 2.3.1]
-/

@[expose] public noncomputable section

universe w v v' u a

namespace DCAG.CechSite

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite

variable {C : Type u} [Category.{v} C] {X : C}

section FreeAbelianYoneda

/-- The presheaf `V ↦ ℤ[Hom(V, U)]`, as a functor of `U`. -/
def freeAbelianYoneda : C ⥤ (Cᵒᵖ ⥤ AddCommGrpCat.{max v a}) :=
  uliftYoneda.{a} ⋙ (Functor.whiskeringRight Cᵒᵖ (Type (max v a)) AddCommGrpCat.{max v a}).obj
    AddCommGrpCat.free

/-- The morphisms from `ℤ_U` to `A` are the sections of `A` over `U`. -/
@[sga "4 Vbis 2.3.1" "Bijection Hom(r_D(i)"]
def freeAbelianYonedaEquiv (U : C) (A : Cᵒᵖ ⥤ AddCommGrpCat.{max v a}) :
    (freeAbelianYoneda.{v, u, a}.obj U ⟶ A) ≃+ A.obj (op U) where
  toEquiv := ((AddCommGrpCat.adj.whiskerRight Cᵒᵖ).homEquiv (uliftYoneda.{a}.obj U) A).trans
    uliftYonedaEquiv
  map_add' _ _ := rfl

/-- The section of a morphism from `ℤ_U` is natural in the target. -/
@[sga "4 Vbis 2.3.1" "partial"]
theorem freeAbelianYonedaEquiv_naturality_right (U : C) (A B : Cᵒᵖ ⥤ AddCommGrpCat.{max v a})
    (f : A ⟶ B) (η : freeAbelianYoneda.{v, u, a}.obj U ⟶ A) :
    freeAbelianYonedaEquiv U B (η ≫ f) = f.app (op U) (freeAbelianYonedaEquiv U A η) :=
  rfl

/-- The section of a morphism from `ℤ_U` is natural in `U`. -/
@[sga "4 Vbis 2.3.1" "partial"]
theorem freeAbelianYonedaEquiv_naturality_left (U U' : C) (A : Cᵒᵖ ⥤ AddCommGrpCat.{max v a})
    (f : U ⟶ U') (η : freeAbelianYoneda.{v, u, a}.obj U' ⟶ A) :
    freeAbelianYonedaEquiv U A (freeAbelianYoneda.{v, u, a}.map f ≫ η) =
      A.map f.op (freeAbelianYonedaEquiv U' A η) :=
  (congrArg uliftYonedaEquiv ((AddCommGrpCat.adj.whiskerRight Cᵒᵖ).homEquiv_naturality_left
    (uliftYoneda.{a}.map f) η)).trans (uliftYonedaEquiv_naturality _ f.op).symm

end FreeAbelianYoneda

/-- The isomorphism `Hom(ℤ_U, F) ≅ F(U)`, natural in `U`. -/
def freeAbelianYonedaIso (F : Cᵒᵖ ⥤ AddCommGrpCat.{max v a}) :
    freeAbelianYoneda.{v, u, a}.op ⋙ preadditiveYoneda.obj F ≅
      F ⋙ AddCommGrpCat.uliftFunctor.{u, max v a} :=
  NatIso.ofComponents (fun U ↦ ((freeAbelianYonedaEquiv.{v, u, a} U.unop F).trans
      AddEquiv.ulift.symm).toAddCommGrpIso) fun f ↦
    AddCommGrpCat.hom_ext (AddMonoidHom.ext fun η ↦
      congrArg ULift.up (freeAbelianYonedaEquiv_naturality_left _ _ F f.unop η))

section Realization

/-- In the factor of index `i` the morphism induced by `α` is `α`. -/
theorem evalOp_map_app_comp_π {D : Type*} [Category* D] {A : Type*} [Category* A]
    [HasProducts.{w} A]
    {P Q : Dᵒᵖ ⥤ A} (α : P ⟶ Q) (Z : (FormalCoproduct.{w} D)ᵒᵖ) (i : Z.unop.I) :
    ((FormalCoproduct.evalOp.{w} D A).map α).app Z ≫ Pi.π (fun i ↦ Q.obj (op (Z.unop.obj i))) i =
      Pi.π (fun i ↦ P.obj (op (Z.unop.obj i))) i ≫ α.app (op (Z.unop.obj i)) :=
  Pi.map_π (fun i ↦ α.app (op (Z.unop.obj i))) i

/-- The group of morphisms from a coproduct is the product of the groups of morphisms. -/
def homCoproductIso {A : Type*} [Category.{v'} A] [Preadditive A] {J : Type w} (G : J → A)
    [HasCoproduct G] (F : A) [HasProduct fun j ↦ AddCommGrpCat.of (G j ⟶ F)] :
    AddCommGrpCat.of (∐ G ⟶ F) ≅ ∏ᶜ fun j ↦ AddCommGrpCat.of (G j ⟶ F) where
  hom := Pi.lift fun j ↦ AddCommGrpCat.ofHom (Preadditive.leftComp F (Sigma.ι G j))
  inv := AddCommGrpCat.ofHom
    { toFun x := Sigma.desc fun j ↦ Pi.π (fun j ↦ AddCommGrpCat.of (G j ⟶ F)) j x
      map_zero' := by ext; simp
      map_add' x y := by ext; simp }
  hom_inv_id := by ext f j; simp [Preadditive.leftComp]
  inv_hom_id := by ext x j; simp [Preadditive.leftComp]

/-- The factor of index `j` of a morphism `∐ G ⟶ F` is its restriction to `G j`. -/
theorem homCoproductIso_hom_comp_π {A : Type*} [Category.{v'} A] [Preadditive A] {J : Type w}
    (G : J → A) [HasCoproduct G] (F : A) [HasProduct fun j ↦ AddCommGrpCat.of (G j ⟶ F)] (j : J) :
    (homCoproductIso G F).hom ≫ Pi.π (fun j ↦ AddCommGrpCat.of (G j ⟶ F)) j =
      AddCommGrpCat.ofHom (Preadditive.leftComp F (Sigma.ι G j)) :=
  Pi.lift_comp_π _ _

/-- The morphisms from `∐ G(U_i)` to `F` are the elements of `∏ Hom(G(U_i), F)`, naturally in the
formal coproduct `∐ U_i`. -/
def evalCompPreadditiveYonedaIso {D : Type*} [Category* D] {A : Type*} [Category.{v'} A]
    [Preadditive A] [HasCoproducts.{w} A] [HasProducts.{w} AddCommGrpCat.{v'}] (G : D ⥤ A) (F : A) :
    ((FormalCoproduct.eval.{w} D A).obj G).op ⋙ preadditiveYoneda.obj F ≅
      (FormalCoproduct.evalOp.{w} D AddCommGrpCat.{v'}).obj (G.op ⋙ preadditiveYoneda.obj F) :=
  NatIso.ofComponents (fun Z ↦ homCoproductIso (fun i ↦ G.obj (Z.unop.obj i)) F) fun {Z Z'} h ↦ by
    refine Pi.hom_ext _ _ fun i ↦ ?_
    have hπ : ((FormalCoproduct.evalOp.{w} D AddCommGrpCat.{v'}).obj
        (G.op ⋙ preadditiveYoneda.obj F)).map h ≫ Pi.π _ i =
          Pi.π _ (h.unop.f i) ≫ (preadditiveYoneda.obj F).map (G.map (h.unop.φ i)).op :=
      Pi.lift_comp_π _ _
    refine ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (homCoproductIso_hom_comp_π _ F i))).trans (Eq.trans ?_
        (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hπ)).trans
          ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ _) (homCoproductIso_hom_comp_π _ F (h.unop.f i))))).symm)
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ ?_)
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ x) (Sigma.ι_comp_desc _ _))).trans
      (Category.assoc _ _ _)

variable [HasCoproducts.{w} (Cᵒᵖ ⥤ AddCommGrpCat.{max v a})]

/-- The functor that takes a formal coproduct `∐ U_i` of objects over `X` to `⨁ ℤ_{U_i}`. -/
def integralCechRealization :
    FormalCoproduct.{w} (Over X) ⥤ (Cᵒᵖ ⥤ AddCommGrpCat.{max v a}) :=
  (FormalCoproduct.eval (Over X) (Cᵒᵖ ⥤ AddCommGrpCat.{max v a})).obj
    (Over.forget X ⋙ freeAbelianYoneda.{v, u, a})

/-- The isomorphism `Hom(⨁ ℤ_{U_i}, F) ≅ ∏ F(U_i)`, natural in the formal coproduct `∐ U_i`. -/
def homIntegralCechRealizationIso [HasProducts.{w} AddCommGrpCat.{max u v a}]
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{max v a}) :
    (integralCechRealization.{w, v, u, a} (X := X)).op ⋙ preadditiveYoneda.obj F ≅
      (FormalCoproduct.evalOp (Over X) AddCommGrpCat.{max u v a}).obj
        ((Over.forget X).op ⋙ F ⋙ AddCommGrpCat.uliftFunctor.{u, max v a}) :=
  evalCompPreadditiveYonedaIso _ F ≪≫ (FormalCoproduct.evalOp (Over X) _).mapIso
    (Functor.isoWhiskerLeft (Over.forget X).op (freeAbelianYonedaIso.{v, u, a} F))

/-- The factor of index `i` of a morphism `⨁ ℤ_{U_i} ⟶ F` is the section of `F` over `U_i` that its
restriction to `ℤ_{U_i}` corresponds to. -/
theorem homIntegralCechRealizationIso_hom_app_comp_π [HasProducts.{w} AddCommGrpCat.{max u v a}]
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{max v a}) (Z : (FormalCoproduct.{w} (Over X))ᵒᵖ) (i : Z.unop.I) :
    (homIntegralCechRealizationIso.{w, v, u, a} F).hom.app Z ≫ Pi.π _ i =
      AddCommGrpCat.ofHom (Preadditive.leftComp F (Sigma.ι
        (fun i ↦ freeAbelianYoneda.{v, u, a}.obj (Z.unop.obj i).left) i)) ≫
          (freeAbelianYonedaIso.{v, u, a} F).hom.app (op (Z.unop.obj i).left) :=
  ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Pi.map_π _ i))).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (homCoproductIso_hom_comp_π _ F i)))

/-- The isomorphism `Hom(⨁ ℤ_{U_i}, F) ≅ ∏ F(U_i)` is natural in `F`. -/
theorem homIntegralCechRealizationIso_naturality [HasProducts.{w} AddCommGrpCat.{max u v a}]
    {F G : Cᵒᵖ ⥤ AddCommGrpCat.{max v a}} (f : F ⟶ G) (Z : (FormalCoproduct.{w} (Over X))ᵒᵖ) :
    (preadditiveYoneda.map f).app (op (integralCechRealization.{w, v, u, a}.obj Z.unop)) ≫
        (homIntegralCechRealizationIso.{w, v, u, a} G).hom.app Z =
      (homIntegralCechRealizationIso.{w, v, u, a} F).hom.app Z ≫
        ((FormalCoproduct.evalOp (Over X) AddCommGrpCat.{max u v a}).map (Functor.whiskerLeft
          (Over.forget X).op (Functor.whiskerRight f AddCommGrpCat.uliftFunctor.{u}))).app Z := by
  refine Pi.hom_ext _ _ fun i ↦ ?_
  have hπ : ((FormalCoproduct.evalOp (Over X) AddCommGrpCat.{max u v a}).map (Functor.whiskerLeft
      (Over.forget X).op (Functor.whiskerRight f AddCommGrpCat.uliftFunctor.{u}))).app Z ≫
        Pi.π _ i = Pi.π _ i ≫ AddCommGrpCat.uliftFunctor.{u}.map (f.app _) :=
    evalOp_map_app_comp_π _ Z i
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    (homIntegralCechRealizationIso_hom_app_comp_π.{w, v, u, a} G Z i))).trans (Eq.trans ?_
      (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hπ)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (homIntegralCechRealizationIso_hom_app_comp_π.{w, v, u, a} F Z i)))).symm)
  exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ congrArg ULift.up
    ((congrArg (freeAbelianYonedaEquiv _ G) (Category.assoc _ _ _).symm).trans
      (freeAbelianYonedaEquiv_naturality_right _ F G f _)))

end Realization

section Complex

variable (E : PreZeroHypercover.{w} X) [HasCoproducts.{w} (Cᵒᵖ ⥤ AddCommGrpCat.{max v a})]
  [∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), HasProduct (fun a ↦ Over.mk (E.f (i a)))]

/-- The simplicial presheaf with the term `⨁_{(i_0, …, i_n)} ℤ_{U_{i_0} ×_X ⋯ ×_X U_{i_n}}` in
degree `n`. -/
def integralCechSimplicialObject : SimplicialObject (Cᵒᵖ ⥤ AddCommGrpCat.{max v a}) :=
  cechSimplicialObject E ⋙ integralCechRealization.{w, v, u, a}

/-- The integral Čech complex of a family of morphisms. -/
@[stacks 03AS "the integral Čech complex"]
def integralCechComplex : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{max v a}) ℕ :=
  (alternatingFaceMapComplex _).obj (integralCechSimplicialObject.{w, v, u, a} E)

/-- The differential of the integral Čech complex is the alternating sum of the maps that omit one
factor. -/
@[stacks 03AS "the differential of the integral Čech complex"]
theorem integralCechComplex_d (n : ℕ) :
    (integralCechComplex.{w, v, u, a} E).d (n + 1) n =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • (integralCechSimplicialObject.{w, v, u, a} E).δ j :=
  AlternatingFaceMapComplex.obj_d_eq _ _

/-- The complex of morphisms from a chain complex of presheaves to a presheaf, as a functor of the
presheaf. -/
def homComplexFunctor (K : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{max v a}) ℕ) :
    (Cᵒᵖ ⥤ AddCommGrpCat.{max v a}) ⥤ CochainComplex AddCommGrpCat.{max u v a} ℕ where
  obj F := ((preadditiveYoneda.obj F).mapHomologicalComplex _).obj K.op
  map f := (NatTrans.mapHomologicalComplex (preadditiveYoneda.map f) _).app K.op
  map_id F := HomologicalComplex.hom_ext _ _ fun n ↦
    congrArg (·.app (op (K.X n))) (preadditiveYoneda.map_id F)
  map_comp f g := HomologicalComplex.hom_ext _ _ fun n ↦
    congrArg (·.app (op (K.X n))) (preadditiveYoneda.map_comp f g)

/-- An additive contravariant functor takes the complex of a simplicial object to the complex of the
cosimplicial object that is its image. -/
def mapAlternatingFaceMapComplexOpIso {A : Type*} [Category* A] [Preadditive A] {B : Type*}
    [Category* B] [Preadditive B] (G : Aᵒᵖ ⥤ B) [G.Additive] (T : SimplicialObject A) :
    (G.mapHomologicalComplex _).obj ((alternatingFaceMapComplex A).obj T).op ≅
      (alternatingCofaceMapComplex B).obj (T.rightOp ⋙ G) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) fun i j hij ↦ by
    obtain rfl : i + 1 = j := hij
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    have hd := congrArg (fun f ↦ G.map f.op) (AlternatingFaceMapComplex.obj_d_eq T i)
    refine (alternatingCofaceMapComplex_obj_d (T.rightOp ⋙ G) i).trans (Eq.trans ?_ hd.symm)
    rw [op_sum]
    refine Eq.trans ?_ (G.map_sum _ _).symm
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [op_zsmul]
    exact G.map_zsmul.symm

/-- The Čech complex of `F ⋙ ulift`, as a functor of `F`. -/
def liftedCechComplexFunctor [HasProducts.{w} AddCommGrpCat.{max u v a}] :
    (Cᵒᵖ ⥤ AddCommGrpCat.{max v a}) ⥤ CochainComplex AddCommGrpCat.{max u v a} ℕ :=
  (Functor.whiskeringRight Cᵒᵖ AddCommGrpCat.{max v a} AddCommGrpCat.{max u v a}).obj
      AddCommGrpCat.uliftFunctor.{u, max v a} ⋙ cechComplexFunctor E

/-- The complex of morphisms from the integral Čech complex to `F` is the Čech complex of `F`,
functorially in `F`. -/
@[stacks 03AS "the functorial Hom identification"]
def homIntegralCechComplexIso [HasProducts.{w} AddCommGrpCat.{max u v a}] :
    homComplexFunctor (integralCechComplex.{w, v, u, a} E) ≅
      liftedCechComplexFunctor.{w, v, u, a} E :=
  NatIso.ofComponents (fun F ↦
    mapAlternatingFaceMapComplexOpIso (preadditiveYoneda.obj F)
        (integralCechSimplicialObject.{w, v, u, a} E) ≪≫
      (alternatingCofaceMapComplex _).mapIso (Functor.isoWhiskerLeft
        (cechSimplicialObject E).rightOp (homIntegralCechRealizationIso.{w, v, u, a} F)))
    fun f ↦ HomologicalComplex.hom_ext _ _ fun n ↦
      (congrArg (_ ≫ ·) (Category.id_comp _)).trans
        ((homIntegralCechRealizationIso_naturality.{w, v, u, a} f
          (op ((cechSimplicialObject E).obj (op (.mk n))))).trans
            (congrArg (· ≫ _) (Category.id_comp _).symm))

end Complex

end DCAG.CechSite
