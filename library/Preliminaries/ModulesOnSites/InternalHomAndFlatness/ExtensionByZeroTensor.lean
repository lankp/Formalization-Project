/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/InternalHomAndFlatness/ExtensionByZeroTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Sites.Abelian
public import Preliminaries.CohomologyOnSites.DerivedTensor.TensorSymmetry
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactness
public import Preliminaries.ModulesOnSites.InternalHomAndFlatness.InternalHomFirstVariable
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomRestriction
import Preliminaries.Categories.Adjunction.ConjugateNaturality

/-!
# Extension by zero and tensor products

## References

* [Stacks Project, Tag 0E8I](https://stacks.math.columbia.edu/tag/0E8I)
* [Stacks Project, Tag 03EO](https://stacks.math.columbia.edu/tag/03EO)
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open DCAG.SheafOfModules.InternalHom (sheafTensorHomEquivPlain sheafTensorHomEquivPlain_apply
  internalHomSecondFunctor internalHomOverIso sheafInternalHomMapLeft)
open DCAG.PresheafOfModules.InternalHom (presheafTensorHomEquiv_section_apply)
open DCAG.SheafOfModules.Tensor (sheafTensor sheafTensorBraiding sheafificationForgetAdjunction)
open DCAG.CategoryTheory (conjugateEquiv_eq_of_homEquiv conjugateEquiv_ofNatIsoRight
  leftAdjointUniq_naturality_of_eq)

namespace DCAG.SheafOfModules.ExtensionByZero

attribute [local implicit_reducible] DCAG.SheafOfModules.Tensor.ringSheaf

universe u

variable {C : Type u} [Category.{u} C] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasWeakSheafify J AddCommGrpCat.{u}]
  (O : Sheaf J CommRingCat.{u})

omit [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- The morphism to the internal Hom of `b` sends `x` to `y ↦ b(x ⊗ y)`. -/
theorem tensorHomEquiv_apply
    (F G' H : _root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (J := J) O))
    (b : (((sheafTensor.{u, u, u, u, u} O).flip.obj F)).obj G' ⟶ H) (U : C)
    (x : G'.val.obj (op U)) (y : F.val.obj (op U)) :
    (((sheafTensorHomEquivPlain J O G' F H b).val.app (op U) x).app
      (op (Over.mk (𝟙 U)))).hom y =
      b.val.app (op U)
        (((sheafificationForgetAdjunction O).unit.app
              ((((_root_.PresheafOfModules.tensorBifunctor.{u, u, u, u, u} O.obj).flip.obj
                F.val)).obj G'.val)).app (op U)
          (x ⊗ₜ[O.obj.obj (op U)] y)) :=
  sheafTensorHomEquivPlain_apply J O G' F H b U x y

private theorem sheafTensorHomEquivPlain_symm_naturality_left_aux {C : Type u} [Category.{u, u} C]
    {J : GrothendieckTopology C} [J.WEqualsLocallyBijective AddCommGrpCat]
    [HasWeakSheafify J AddCommGrpCat] {O : Sheaf J CommRingCat}
    {F X' X Y : SheafOfModules (Tensor.ringSheaf O)} {f : X' ⟶ X}
    {g : X ⟶ DCAG.SheafOfModules.InternalHom.siteSheafInternalHom J O F Y}
    {e : (((sheafTensor O).obj X).obj F ⟶ Y) ≃ (X ⟶ InternalHom.siteSheafInternalHom J O F Y)}
    {U : Cᵒᵖ} {x : ↑(X'.val.obj U)} {y : ↑(F.val.obj U)} (hright : (ModuleCat.Hom.hom
          (((ConcreteCategory.hom (g.val.app U)) ((ConcreteCategory.hom (f.val.app U)) x)).app
            (op (Over.mk (𝟙 (unop U))))))
        y =
      (ConcreteCategory.hom ((e.symm g).val.app (op (unop U))))
        ((ConcreteCategory.hom
            (((sheafificationForgetAdjunction O).unit.app
                  (((PresheafOfModules.tensorBifunctor O.obj).flip.obj F.val).obj X.val)).app
              (op (unop U))))
          ((ConcreteCategory.hom (f.val.app U)) x ⊗ₜ[↑(O.obj.obj (op (unop U)))] y)))
    (hcomp : ((((f ≫ g).val.app U x).app (op (Over.mk (𝟙 (unop U))))).hom y) =
      ((((g.val.app U) (f.val.app U x)).app
      (op (Over.mk (𝟙 (unop U))))).hom y)) :
    let shAdj := sheafificationForgetAdjunction O
    let tensor := ((_root_.PresheafOfModules.tensorBifunctor.{u, u, u, u, u} O.obj).flip.obj F.val)
    let e' := sheafTensorHomEquivPlain J O X' F Y
    ((ModuleCat.Hom.hom
      (((ConcreteCategory.hom ((f ≫ g).val.app U)) x).app (op (Over.mk (𝟙 (unop U))))))
      y =
      (ConcreteCategory.hom ((e'.symm (f ≫ g)).val.app (op (unop U))))
      ((ConcreteCategory.hom
      (((sheafificationForgetAdjunction O).unit.app
      (((PresheafOfModules.tensorBifunctor O.obj).flip.obj F.val).obj X'.val)).app
      (op (unop U))))
      (x ⊗ₜ[↑(O.obj.obj (op (unop U)))] y))) →
    (ModuleCat.Hom.hom
          (((shAdj.homEquiv (tensor.obj X'.val) Y)
                ((sheafTensorHomEquivPlain J O X' F Y).symm (f ≫ g))).app
            U))
        (x ⊗ₜ[↑((O.obj ⋙ forget₂ CommRingCat RingCat).obj U)] y) =
      (ModuleCat.Hom.hom
          ((tensor.map f.val ≫ (shAdj.homEquiv (tensor.obj X.val) Y) (e.symm g)).app U))
        (x ⊗ₜ[↑((O.obj ⋙ forget₂ CommRingCat RingCat).obj U)] y) := by
  intro shAdj tensor e' hleft
  have hright' := by
    have h := shAdj.homEquiv_unit (tensor.obj X.val) Y (e.symm g)
    exact congrArg
      (fun k ↦ (k.app U).hom ((tensor.map f.val).app U
        (x ⊗ₜ[O.obj.obj U] y))) h |>.symm
  exact hleft.symm.trans (hcomp.trans (hright.trans hright'))

omit [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- The bijection between the morphisms `G ⊗ F ⟶ H` and `G ⟶ Hom(F, H)` is natural in `G`. -/
private theorem sheafTensorHomEquivPlain_symm_naturality_left
    (F : _root_.SheafOfModules (DCAG.SheafOfModules.Tensor.ringSheaf (J := J) O))
    {X' X Y : _root_.SheafOfModules (DCAG.SheafOfModules.Tensor.ringSheaf (J := J) O)}
    (f : X' ⟶ X) (g : X ⟶ DCAG.SheafOfModules.InternalHom.siteSheafInternalHom J O F Y) :
    (sheafTensorHomEquivPlain J O X' F Y).symm (f ≫ g) =
      ((sheafTensor.{u, u, u, u, u} O).flip.obj F).map f ≫
        (sheafTensorHomEquivPlain J O X F Y).symm g := by
  let shAdj := sheafificationForgetAdjunction O
  let tensor := ((_root_.PresheafOfModules.tensorBifunctor.{u, u, u, u, u} O.obj).flip.obj F.val)
  let e' := sheafTensorHomEquivPlain J O X' F Y
  let e := sheafTensorHomEquivPlain J O X F Y
  apply (shAdj.homEquiv (tensor.obj X'.val) Y).injective
  refine Eq.trans ?_
    (shAdj.homEquiv_naturality_left (tensor.map f.val) (e.symm g)).symm
  apply _root_.PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x y
  have hleft := tensorHomEquiv_apply J O F X' Y (e'.symm (f ≫ g)) U.unop x y
  have hright := tensorHomEquiv_apply J O F X Y (e.symm g) U.unop (f.val.app U x) y
  have hleft := (congrArg
    (fun morphism : X' ⟶ DCAG.SheafOfModules.InternalHom.siteSheafInternalHom J O F Y ↦
      ((morphism.val.app U x).app (op (Over.mk (𝟙 U.unop)))).hom y)
    (e'.apply_symm_apply (f ≫ g))).symm.trans hleft
  have hright := (congrArg
    (fun morphism : X ⟶ DCAG.SheafOfModules.InternalHom.siteSheafInternalHom J O F Y ↦
      ((morphism.val.app U (f.val.app U x)).app
        (op (Over.mk (𝟙 U.unop)))).hom y)
    (e.apply_symm_apply g)).symm.trans hright
  have hcomp :
      ((((f ≫ g).val.app U x).app (op (Over.mk (𝟙 (unop U))))).hom y) =
        ((((g.val.app U) (f.val.app U x)).app
          (op (Over.mk (𝟙 (unop U))))).hom y) := rfl
  exact sheafTensorHomEquivPlain_symm_naturality_left_aux hright hcomp hleft

/-- The functor `F ⊗ -` is left adjoint to `Hom(F, -)`. -/
noncomputable def sheafTensorHomAdjunction
    (F : _root_.SheafOfModules (DCAG.SheafOfModules.Tensor.ringSheaf (J := J) O)) :
    ((sheafTensor.{u, u, u, u, u} O).obj F) ⊣ internalHomSecondFunctor J O F := by
  let adj : Adjunction.CoreHomEquiv ((sheafTensor.{u, u, u, u, u} O).flip.obj F)
      (internalHomSecondFunctor J O F) :=
    { homEquiv := fun G H ↦ sheafTensorHomEquivPlain J O G F H
      homEquiv_naturality_left_symm := by
        exact sheafTensorHomEquivPlain_symm_naturality_left J O F }
  exact (Adjunction.mkOfHomEquiv adj).ofNatIsoLeft ((sheafTensorBraiding.{u, u, u} O).app F).symm

omit [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- The morphism to the internal Hom of `b` sends `x` over `V ⟶ U` to `y ↦ b(x|_V ⊗ y)`. -/
theorem tensorHomEquiv_section_apply
    (F G' H : _root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (J := J) O))
    (b : (((sheafTensor.{u, u, u, u, u} O).flip.obj F)).obj G' ⟶ H) (U : C)
    (x : G'.val.obj (op U)) (V : (Over U)ᵒᵖ)
    (y : F.val.obj (op V.unop.left)) :
    (((sheafTensorHomEquivPlain J O G' F H b).val.app (op U) x).app V).hom y =
      b.val.app (op V.unop.left)
        ((((sheafificationForgetAdjunction O).unit).app
          ((((_root_.PresheafOfModules.tensorBifunctor.{u, u, u, u, u} O.obj).flip.obj F.val)).obj
            G'.val)).app
            (op V.unop.left)
          (G'.val.map V.unop.hom.op x ⊗ₜ[O.obj.obj (op V.unop.left)] y)) :=
  presheafTensorHomEquiv_section_apply O.obj G'.val F.val H.val _ U x V y

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
/-- The sheafification of `f` is `f` on sections of the presheaf. -/
private theorem sheafification_map_unit_app_apply
    {P Q : PresheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (J := J) O).obj}
    (f : P ⟶ Q) (U : Cᵒᵖ) (a : P.obj U) :
    ((DCAG.SheafOfModules.Tensor.sheafification O).map f).val.app U
        (((sheafificationForgetAdjunction O).unit.app P).app U a) =
      ((sheafificationForgetAdjunction O).unit.app Q).app U (f.app U a) :=
  (congrArg (fun k ↦ (ConcreteCategory.hom (k.app U)) a)
    ((sheafificationForgetAdjunction O).unit.naturality f)).symm

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
/-- The braiding exchanges the factors of `x ⊗ y`. -/
theorem sheafTensorBraiding_inv_app_sheafifyUnit_tmul
    (F G : _root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (J := J) O)) (U : C)
    (x : G.val.obj (op U)) (y : F.val.obj (op U)) :
    (((sheafTensorBraiding.{u, u, u} O).app F).inv.app G).val.app (op U)
        ((((sheafificationForgetAdjunction O).unit).app
          ((((_root_.PresheafOfModules.tensorBifunctor.{u, u, u, u, u} O.obj).flip.obj F.val)).obj
            G.val)).app (op U)
          (x ⊗ₜ[O.obj.obj (op U)] y)) =
      (((sheafificationForgetAdjunction O).unit).app
        ((((_root_.PresheafOfModules.tensorBifunctor.{u, u, u, u, u} O.obj).obj F.val)).obj
          G.val)).app (op U)
        (y ⊗ₜ[O.obj.obj (op U)] x) := by
  exact sheafification_map_unit_app_apply J O
    (BraidedCategory.braiding F.val G.val).inv (op U) (x ⊗ₜ[O.obj.obj (op U)] y)

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
/-- `φ ⊗ G` sends `y ⊗ x` to `φ(y) ⊗ x`. -/
theorem sheafTensor_map_app_sheafifyUnit_tmul
    {F F' : _root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (J := J) O)}
    (φ : F ⟶ F')
    (G : _root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (J := J) O)) (U : C)
    (y : F.val.obj (op U)) (x : G.val.obj (op U)) :
    (((sheafTensor.{u, u, u, u, u} O).map φ).app G).val.app (op U)
        ((((sheafificationForgetAdjunction O).unit).app
          ((((_root_.PresheafOfModules.tensorBifunctor.{u, u, u, u, u} O.obj).obj F.val)).obj
            G.val)).app (op U)
          (y ⊗ₜ[O.obj.obj (op U)] x)) =
      (((sheafificationForgetAdjunction O).unit).app
        ((((_root_.PresheafOfModules.tensorBifunctor.{u, u, u, u, u} O.obj).obj F'.val)).obj
          G.val)).app (op U)
        (φ.val.app (op U) y ⊗ₜ[O.obj.obj (op U)] x) := by
  exact sheafification_map_unit_app_apply J O (MonoidalCategory.whiskerRight φ.val G.val) (op U)
    (y ⊗ₜ[O.obj.obj (op U)] x)

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
/-- The bijection of `F ⊗ - ⊣ Hom(F, -)` sends `f` to `x ↦ (y ↦ f(y ⊗ x|_V))`. -/
theorem tensorHomAdjunction_homEquiv_section_apply
    (F G H : _root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (J := J) O))
    (f : (((sheafTensor.{u, u, u, u, u} O).obj F)).obj G ⟶ H) (U : C)
    (x : G.val.obj (op U)) (V : (Over U)ᵒᵖ)
    (y : F.val.obj (op V.unop.left)) :
    ((((sheafTensorHomAdjunction J O F).homEquiv G H f).val.app (op U) x).app V).hom y =
      f.val.app (op V.unop.left)
        ((((sheafificationForgetAdjunction O).unit).app
          ((((_root_.PresheafOfModules.tensorBifunctor.{u, u, u, u, u} O.obj).obj F.val)).obj
            G.val)).app
            (op V.unop.left)
          (y ⊗ₜ[O.obj.obj (op V.unop.left)]
            G.val.map V.unop.hom.op x)) := by
  have hadj : (sheafTensorHomAdjunction J O F).homEquiv G H f =
      sheafTensorHomEquivPlain J O G F H
        (((sheafTensorBraiding.{u, u, u} O).app F).inv.app G ≫ f) :=
    Adjunction.homEquiv_ofNatIsoLeft_apply _ _ f
  refine (congrArg
    (fun morphism : G ⟶ (internalHomSecondFunctor J O F).obj H ↦
      ((morphism.val.app (op U) x).app V).hom y) hadj).trans ?_
  refine (tensorHomEquiv_section_apply J O F G H
    (((sheafTensorBraiding.{u, u, u} O).app F).inv.app G ≫ f) U x V y).trans ?_
  exact congrArg (f.val.app (op V.unop.left))
    (sheafTensorBraiding_inv_app_sheafifyUnit_tmul J O F G V.unop.left
      (G.val.map V.unop.hom.op x) y)

/-- The natural transformation `Hom(F', -) ⟶ Hom(F, -)` of `φ : F ⟶ F'`. -/
noncomputable def internalHomSecondFunctorMapLeft
    {F F' : _root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (J := J) O)}
    (φ : F ⟶ F') :
    internalHomSecondFunctor J O F' ⟶ internalHomSecondFunctor J O F where
  app _ := sheafInternalHomMapLeft J O φ
  naturality _ _ _ := rfl

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
/-- The conjugate of `φ ⊗ -` is the precomposition with `φ`. -/
theorem conjugateEquiv_sheafTensor_map
    {F F' : _root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (J := J) O)}
    (φ : F ⟶ F') :
    conjugateEquiv (sheafTensorHomAdjunction J O F') (sheafTensorHomAdjunction J O F)
        ((sheafTensor.{u, u, u, u, u} O).map φ) =
      internalHomSecondFunctorMapLeft J O φ := by
  refine conjugateEquiv_eq_of_homEquiv _ _ _ _ ?_
  intro G H b
  apply _root_.SheafOfModules.hom_ext
  apply _root_.PresheafOfModules.hom_ext; intro U
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  apply _root_.PresheafOfModules.hom_ext; intro V
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro y
  refine Eq.trans (tensorHomAdjunction_homEquiv_section_apply J O F G H _ U.unop x V y) ?_
  refine Eq.trans ?_ (tensorHomAdjunction_homEquiv_section_apply J O F' G H b U.unop x V
    (φ.val.app (op V.unop.left) y)).symm
  exact congrArg (b.val.app (op V.unop.left))
    (sheafTensor_map_app_sheafifyUnit_tmul J O φ G V.unop.left y (G.val.map V.unop.hom.op x))

variable (X : RingedSite.{u, u, u}) (U : X.C)

section Restriction

variable [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [(X.J.over U).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [HasWeakSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify (X.J.over U) AddCommGrpCat.{u}]
  [(X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The internal Hom from `F` commutes with restriction to `U`. -/
@[sga "4 IV 12.3" "(b)", sga "4 IV 12.5" "special case"]
noncomputable def internalHomRestrictionNatIso
    (F : _root_.SheafOfModules (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    internalHomSecondFunctor X.J X.O F ⋙
        _root_.SheafOfModules.overFunctor
          (DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O) U ≅
      _root_.SheafOfModules.overFunctor (DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O) U ⋙
        internalHomSecondFunctor (X.J.over U) (X.O.over U) (F.over U) := by
  refine NatIso.ofComponents
    (fun H ↦ (_root_.SheafOfModules.fullyFaithfulForget _).preimageIso
      (internalHomOverIso X U F H)) ?_
  intro H H' f
  rfl

/-- Extension by zero commutes with the tensor product with `F`: `j_!(G) ⊗ F ≅ j_!(G ⊗ F|_U)`. -/
@[stacks 0E8I]
noncomputable def extensionByZeroTensorIso
    (F : _root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    letI := DCAG.Sites.ExtensionByZero.sheafRestrictionIsRightAdjoint X.J
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O) U
    let E := _root_.SheafOfModules.pullback.{u}
      (F := Over.forget U) (𝟙 ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U))
    E ⋙ ((sheafTensor.{u, u, u, u, u} X.O).obj F) ≅
      ((sheafTensor.{u, u, u, u, u} (X.O.over U)).obj (F.over U)) ⋙ E := by
  letI := DCAG.Sites.ExtensionByZero.sheafRestrictionIsRightAdjoint X.J
    (DCAG.SheafOfModules.Tensor.ringSheaf X.O) U
  let E := _root_.SheafOfModules.pullback.{u}
    (F := Over.forget U) (𝟙 ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U))
  let adjE := _root_.SheafOfModules.pullbackPushforwardAdjunction
    (F := Over.forget U) (𝟙 ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U))
  let adjSource := adjE.comp (sheafTensorHomAdjunction X.J X.O F)
  let adjTarget := (sheafTensorHomAdjunction (X.J.over U) (X.O.over U) (F.over U)).comp adjE
  let adjSource' := adjSource.ofNatIsoRight (internalHomRestrictionNatIso X U F)
  exact adjSource'.leftAdjointUniq adjTarget

omit [HasWeakSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify (X.J.over U) AddCommGrpCat.{u}]
  [(X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [(X.J.over U).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- `internalHomRestrictionNatIso` is natural in `F`. -/
theorem internalHomRestrictionNatIso_naturality
    {F F' : _root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)} (φ : F ⟶ F') :
    Functor.whiskerRight (internalHomSecondFunctorMapLeft X.J X.O φ)
          (_root_.SheafOfModules.overFunctor
            (DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O) U) ≫
        (internalHomRestrictionNatIso X U F).hom =
      (internalHomRestrictionNatIso X U F').hom ≫
        Functor.whiskerLeft (_root_.SheafOfModules.overFunctor
          (DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O) U)
          (internalHomSecondFunctorMapLeft (X.J.over U) (X.O.over U) (φ.over U)) := by
  ext H
  rfl

/-- Extension by zero from `U`. -/
noncomputable def extensionByZeroFunctor :
    _root_.SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U) ⥤
      _root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) :=
  letI := DCAG.Sites.ExtensionByZero.sheafRestrictionIsRightAdjoint X.J
    (DCAG.SheafOfModules.Tensor.ringSheaf X.O) U
  _root_.SheafOfModules.pullback.{u} (F := Over.forget U)
    (𝟙 ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U))

/-- Extension by zero is left adjoint to restriction to `U`. -/
@[sga "4 IV 11.3.1" "special case", sga "4 IV 14.2" "j_! ⊣ j^*"]
noncomputable def extensionByZeroAdjunction :
    extensionByZeroFunctor X U ⊣
      _root_.SheafOfModules.overFunctor (DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O) U :=
  letI := DCAG.Sites.ExtensionByZero.sheafRestrictionIsRightAdjoint X.J
    (DCAG.SheafOfModules.Tensor.ringSheaf X.O) U
  _root_.SheafOfModules.pullbackPushforwardAdjunction
    (F := Over.forget U) (𝟙 ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U))

/-- The functor `(F, G) ↦ j_!(G) ⊗ F`. -/
noncomputable def extensionTensorBifunctor :
    _root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) ⥤
      _root_.SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U) ⥤
        _root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) :=
  sheafTensor.{u, u, u, u, u} X.O ⋙ (Functor.whiskeringLeft _ _ _).obj (extensionByZeroFunctor X U)

/-- The functor `(F, G) ↦ j_!(G ⊗ F|_U)`. -/
noncomputable def tensorExtensionBifunctor :
    _root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) ⥤
      _root_.SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U) ⥤
        _root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) :=
  _root_.SheafOfModules.overFunctor (DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O) U ⋙
    sheafTensor.{u, u, u, u, u} (X.O.over U) ⋙
      (Functor.whiskeringRight _ _ _).obj (extensionByZeroFunctor X U)

/-- The functor `G ↦ j_!(G) ⊗ F` is left adjoint to `H ↦ Hom(F|_U, H|_U)`. -/
noncomputable def extensionTensorAdjunction
    (F : _root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    (extensionTensorBifunctor X U).obj F ⊣
      _root_.SheafOfModules.overFunctor (DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O) U ⋙
        internalHomSecondFunctor (X.J.over U) (X.O.over U) (F.over U) :=
  ((extensionByZeroAdjunction X U).comp
    (sheafTensorHomAdjunction X.J X.O F)).ofNatIsoRight (internalHomRestrictionNatIso X U F)

/-- The functor `G ↦ j_!(G ⊗ F|_U)` is left adjoint to `H ↦ Hom(F|_U, H|_U)`. -/
noncomputable def tensorExtensionAdjunction
    (F : _root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    (tensorExtensionBifunctor X U).obj F ⊣
      _root_.SheafOfModules.overFunctor (DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O) U ⋙
        internalHomSecondFunctor (X.J.over U) (X.O.over U) (F.over U) :=
  (sheafTensorHomAdjunction (X.J.over U) (X.O.over U) (F.over U)).comp
    (extensionByZeroAdjunction X U)

omit [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [(X.J.over U).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- The two adjunctions are natural in `F`. -/
theorem conjugateEquiv_extensionTensor_naturality
    {F F' : _root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)} (φ : F ⟶ F') :
    conjugateEquiv
        (((extensionByZeroAdjunction X U).comp
          (sheafTensorHomAdjunction X.J X.O F')).ofNatIsoRight
            (internalHomRestrictionNatIso X U F'))
        (((extensionByZeroAdjunction X U).comp
          (sheafTensorHomAdjunction X.J X.O F)).ofNatIsoRight
            (internalHomRestrictionNatIso X U F))
        (Functor.whiskerLeft (extensionByZeroFunctor X U)
          ((sheafTensor.{u, u, u, u, u} X.O).map φ)) =
      conjugateEquiv
        ((sheafTensorHomAdjunction (X.J.over U) (X.O.over U) (F'.over U)).comp
          (extensionByZeroAdjunction X U))
        ((sheafTensorHomAdjunction (X.J.over U) (X.O.over U) (F.over U)).comp
          (extensionByZeroAdjunction X U))
        (Functor.whiskerRight ((sheafTensor.{u, u, u, u, u} (X.O.over U)).map (φ.over U))
          (extensionByZeroFunctor X U)) := by
  refine (conjugateEquiv_ofNatIsoRight _ _ _ _ _).trans ?_
  refine (congrArg (fun k ↦ (internalHomRestrictionNatIso X U F').inv ≫ k ≫
    (internalHomRestrictionNatIso X U F).hom)
      (conjugateEquiv_whiskerLeft (sheafTensorHomAdjunction X.J X.O F')
        (sheafTensorHomAdjunction X.J X.O F) (extensionByZeroAdjunction X U)
        ((sheafTensor.{u, u, u, u, u} X.O).map φ))).trans ?_
  refine (congrArg (fun k ↦ (internalHomRestrictionNatIso X U F').inv ≫
    Functor.whiskerRight k (_root_.SheafOfModules.overFunctor
      (DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O) U) ≫
      (internalHomRestrictionNatIso X U F).hom)
        (conjugateEquiv_sheafTensor_map X.J X.O φ)).trans ?_
  refine ((Iso.inv_comp_eq _).2 (internalHomRestrictionNatIso_naturality X U φ)).trans ?_
  refine (congrArg (fun k ↦ Functor.whiskerLeft
    (_root_.SheafOfModules.overFunctor (DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O) U) k)
      (conjugateEquiv_sheafTensor_map (X.J.over U) (X.O.over U) (φ.over U)).symm).trans ?_
  exact (conjugateEquiv_whiskerRight
    (sheafTensorHomAdjunction (X.J.over U) (X.O.over U) (F'.over U))
    (sheafTensorHomAdjunction (X.J.over U) (X.O.over U) (F.over U))
    (extensionByZeroAdjunction X U)
    ((sheafTensor.{u, u, u, u, u} (X.O.over U)).map (φ.over U))).symm

omit [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [(X.J.over U).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- `extensionByZeroTensorIso` is the isomorphism of two left adjoints of one functor. -/
theorem extensionTensorBifunctorIsoApp_eq_leftAdjointUniq
    (F : _root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    extensionByZeroTensorIso X U F =
      Adjunction.leftAdjointUniq (extensionTensorAdjunction X U F)
        (tensorExtensionAdjunction X U F) :=
  rfl

omit [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [(X.J.over U).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- `extensionByZeroTensorIso` is natural in `F`. -/
theorem extensionTensorBifunctorIsoApp_naturality
    {F F' : _root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)} (φ : F ⟶ F') :
    (extensionTensorBifunctor X U).map φ ≫ (extensionByZeroTensorIso X U F').hom =
      (extensionByZeroTensorIso X U F).hom ≫ (tensorExtensionBifunctor X U).map φ :=
  leftAdjointUniq_naturality_of_eq _ _ _ _ _ _
    (extensionTensorBifunctorIsoApp_eq_leftAdjointUniq X U F)
    (extensionTensorBifunctorIsoApp_eq_leftAdjointUniq X U F') _ _
    (conjugateEquiv_extensionTensor_naturality X U φ)

/-- The isomorphism `j_!(G) ⊗ F ≅ j_!(G ⊗ F|_U)`, natural in `F` and `G`. -/
@[stacks 0E8I "bifunctorial form"]
noncomputable def extensionTensorBifunctorIso :
    extensionTensorBifunctor X U ≅ tensorExtensionBifunctor X U :=
  NatIso.ofComponents (extensionByZeroTensorIso X U)
    (fun φ ↦ extensionTensorBifunctorIsoApp_naturality X U φ)

end Restriction

end DCAG.SheafOfModules.ExtensionByZero
