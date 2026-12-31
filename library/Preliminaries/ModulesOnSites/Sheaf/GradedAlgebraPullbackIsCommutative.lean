/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedAlgebraPullbackIsCommutative.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraPullback
public import Preliminaries.ModulesOnSites.Sheaf.UngradedRealizationModule
import Preliminaries.DifferentialGradedSheaves.SheafSymmetricAlgebra.Transport

/-!
# The pullback of a commutative sheaf of graded algebras is commutative
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
open AlgebraicGeometry TensorProduct PresheafOfModules
open DCAG.PresheafOfModules.ChangeOfRings
open DCAG.Sheaves.BilinearChangeOfRings
open DCAG.Sheaves.RingedToposModules
open DCAG.Sheaves.ToposPullback
open DCAG.Sheaves.GradedAlgebraInverseImage

namespace DCAG.Sheaves.GradedAlgebraExtendScalars

universe v u w

variable {C : Type u} [Category.{v} C] {O₁ O₂ : Cᵒᵖ ⥤ CommRingCat.{w}} (θ : O₁ ⟶ O₂)
  {P : ℤ → PMod O₁}

/-- The extension of scalars of a commutative graded algebra is commutative. -/
lemma heq_cofApp_comm (A : DCAG.GradedAlgebra P) (i j : ℤ)
    (hc : ∀ (X : Cᵒᵖ) (m : (P i).obj X) (n : (P j).obj X),
      HEq ((A.mul i j).app X m n) ((A.mul j i).app X n m))
    (X : Cᵒᵖ) (x : cofObj θ (P i) X) (y : cofObj θ (P j) X) :
    HEq (cofApp θ (A.mul i j) X x y) (cofApp θ (A.mul j i) X y x) := by
  let := (θ.app X).hom.toAlgebra
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ =>
    exact (heq_of_eq (cofApp_add_left θ (A.mul i j) X x₁ x₂ y)).trans
      ((heq_cof_add θ (Q := P) (add_comm i j) h₁ h₂).trans
        (heq_of_eq (cofApp_add_right θ (A.mul j i) X y x₁ x₂)).symm)
  | tmul a m =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ h₁ h₂ =>
      exact (heq_of_eq (cofApp_add_right θ (A.mul i j) X _ y₁ y₂)).trans
        ((heq_cof_add θ (Q := P) (add_comm i j) h₁ h₂).trans
          (heq_of_eq (cofApp_add_left θ (A.mul j i) X y₁ y₂ _)).symm)
    | tmul c n =>
      refine (heq_of_eq (cofApp_tmul θ (A.mul i j) X a c m n)).trans
        (((?_ : HEq _ _)).trans (heq_of_eq (cofApp_tmul θ (A.mul j i) X c a n m)).symm)
      rw [mul_comm a c]
      exact heq_cof_tmul θ (Q := P) (add_comm i j) (c * a) (hc X m n)

end DCAG.Sheaves.GradedAlgebraExtendScalars

namespace DCAG.Sheaves.GradedAlgebraInverseImage

universe t w w' v u v' u'

/-- The exchange of the factors of a product under a functor that preserves products. -/
private theorem map_swap_comp_apply {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}
    {P : Sheaf K (Type w') ⥤ Type t} [PreservesFiniteProducts P] {A B Z : Sheaf K (Type w')}
    (g : B ⨯ A ⟶ Z) (x : P.obj A) (y : P.obj B) :
    P.map (prod.lift prod.snd prod.fst ≫ g) (Functor.prodObjMk x y) =
      P.map g (Functor.prodObjMk y x) := by
  rw [Functor.map_comp_apply, Functor.map_lift_apply, Functor.map_fst_prodObjMk,
    Functor.map_snd_prodObjMk]

section Operations

variable {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}
  [K.HasSheafCompose (forget RingCat.{w'})] [K.HasSheafCompose (forget AddCommGrpCat.{w'})]
  {O : Sheaf K RingCat.{w'}} (A : SheafOfModules.GradedAlgebra.{w', w'} O)

omit [K.HasSheafCompose (forget RingCat.{w'})] in
/-- The multiplication of a commutative sheaf of graded algebras is symmetric. -/
lemma heq_mulSheafHom_comm (i j : ℤ)
    (hc : ∀ (X : Dᵒᵖ) (x : (A.piece i).val.obj X) (y : (A.piece j).val.obj X),
      HEq ((A.mul i j).app X x y) ((A.mul j i).app X y x)) :
    HEq (mulSheafHom A i j)
      ((prod.lift prod.snd prod.fst :
            pieceSheaf A i ⨯ pieceSheaf A j ⟶ pieceSheaf A j ⨯ pieceSheaf A i) ≫
        mulSheafHom A j i) := by
  refine heq_sheafHom_of_sections (congrArg (pieceSheaf A) (add_comm i j)) _ _ fun V s ↦ ?_
  obtain ⟨x, y, rfl⟩ : ∃ x y, s = Functor.prodObjMk x y :=
    ⟨_, _, (Functor.prodObjMk_map_fst_map_snd s).symm⟩
  rw [sections_mulSheafHom, map_swap_comp_apply, sections_mulSheafHom]
  exact hc V x y

end Operations

section Transport

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  (J : GrothendieckTopology C) {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w'})]
  [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [K.HasSheafCompose (forget AddCommGrpCat.{w'})]
  (Φ : Sheaf K (Type w') ⥤ Sheaf J (Type w)) [PreservesFiniteProducts Φ]
  {O : Sheaf K RingCat.{w'}} (A : SheafOfModules.GradedAlgebra.{w', w'} O)

omit [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w'})]
  [J.HasSheafCompose (forget AddCommGrpCat.{w})] in
/-- The transport of a commutative multiplication along a functor is commutative. -/
theorem heq_transportMulApp_comm (i j : ℤ)
    (hc : ∀ (X : Dᵒᵖ) (x : (A.piece i).val.obj X) (y : (A.piece j).val.obj X),
      HEq ((A.mul i j).app X x y) ((A.mul j i).app X y x))
    (X : Cᵒᵖ) (x : (transportSections J Φ X).obj (pieceSheaf A i))
    (y : (transportSections J Φ X).obj (pieceSheaf A j)) :
    HEq (transportMulApp J Φ A i j X x y) (transportMulApp J Φ A j i X y x) := by
  have key := heq_map_of_heq_hom (congrArg (pieceSheaf A) (add_comm i j))
    (heq_mulSheafHom_comm A i j hc) (transportSections J Φ X) (Functor.prodObjMk x y)
  exact key.trans (heq_of_eq ((map_swap_comp_apply _ _ _).trans rfl))

/-- The transport of a commutative sheaf of graded algebras is commutative. -/
theorem isCommutative_transportGradedAlgebra [hA : A.IsCommutative] :
    (transportGradedAlgebra J Φ A).IsCommutative :=
  ⟨fun i j X x y ↦ heq_transportMulApp_comm J Φ A i j
    (fun X' u v ↦ DCAG.GradedAlgebra.IsCommutative.mul_comm
      (A := A.toPresheafGradedAlgebra) i j X' u v) X x y⟩

end Transport

section InverseImage

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w'})]
  [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [K.HasSheafCompose (forget AddCommGrpCat.{w'})]
  (f : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w')))
  (O : Sheaf K RingCat.{w'}) (A : SheafOfModules.GradedAlgebra.{w', w'} O)

/-- The inverse image of a commutative sheaf of graded algebras is commutative. -/
theorem isCommutative_inverseImageGradedAlgebra [hA : A.IsCommutative] :
    (inverseImageGradedAlgebra f O A).IsCommutative := by
  have : PreservesFiniteLimits f.inverseImage := f.preservesFiniteLimits
  exact isCommutative_transportGradedAlgebra J f.inverseImage A

end InverseImage

end DCAG.Sheaves.GradedAlgebraInverseImage

namespace DCAG.Sheaves.GradedAlgebraExtendScalars

universe v u w

variable {C : Type u} [Category.{v} C] {O₁ O₂ : Cᵒᵖ ⥤ CommRingCat.{w}} (θ : O₁ ⟶ O₂)
  (J : GrothendieckTopology C)
  (h₁ : Presheaf.IsSheaf J (ringPresheaf O₁)) (h₂ : Presheaf.IsSheaf J (ringPresheaf O₂))
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The extension of scalars of a commutative sheaf of graded algebras is commutative. -/
theorem isCommutative_extendScalarsGradedAlgebra
    (B : SheafOfModules.GradedAlgebra.{w, w} (commRingSheaf J O₁ h₁)) [hB : B.IsCommutative] :
    (extendScalarsGradedAlgebra θ J h₁ h₂ B).IsCommutative :=
  ⟨fun i j U x y ↦ DCAG.GradedAlgebra.heq_sheafify_mul_comm
    (𝟙 (commRingSheaf J O₂ h₂).obj)
    (changeOfRingsGradedAlgebra θ (forgetSheaf J h₁ B))
    (fun i' j' X m n ↦ heq_cofApp_comm θ (forgetSheaf J h₁ B) i' j'
      (fun X' u v ↦ DCAG.GradedAlgebra.IsCommutative.mul_comm
        (A := B.toPresheafGradedAlgebra) i' j' X' u v) X m n)
    i j U.unop x y⟩

end DCAG.Sheaves.GradedAlgebraExtendScalars

namespace DCAG.Sheaves.GradedAlgebraPullback

universe w v u

variable {X Y : RingedTopos.{v, u, w}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (f : RingedToposHom X Y)

/-- The pullback of a commutative sheaf of graded algebras is commutative. -/
theorem isCommutative_toposPullbackGradedAlgebra
    (B : SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
    [hB : B.IsCommutative] :
    (toposPullbackGradedAlgebra f B).IsCommutative :=
  DCAG.Sheaves.GradedAlgebraExtendScalars.isCommutative_extendScalarsGradedAlgebra
    (fSharpCommRing f) X.J _ _
    (inverseImageGradedAlgebra f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) B)
    (hB := isCommutative_inverseImageGradedAlgebra f.toToposHom
      (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) B)

end DCAG.Sheaves.GradedAlgebraPullback
