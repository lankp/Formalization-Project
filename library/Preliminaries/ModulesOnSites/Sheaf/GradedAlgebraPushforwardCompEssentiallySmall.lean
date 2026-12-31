/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedAlgebraPushforwardCompEssentiallySmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraPullbackCompEssentiallySmall
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPushforwardComp

/-!
# Direct images of sheaves of graded algebras along a composition
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
open DCAG.Sites.SheafSection
open scoped DCAG.Sites.SheafSection.OfEssentiallySmall

namespace DCAG.Sheaves.GradedAlgebraEssentiallySmall

universe v v' u₁ u₁' w w'

/-! ### The multiplication of a direct image, through the binary product comparison -/

section ProductComparison

variable {X : AlgebraicGeometry.RingedTopos.{v, u₁, w}}
  {Y : AlgebraicGeometry.RingedTopos.{v', u₁', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [EssentiallySmall.{w'} Y.C]
  (f : AlgebraicGeometry.RingedToposHom X Y)
  (A : SheafOfModules.GradedAlgebra.{w, w} (SheafOfModules.Tensor.ringSheaf X.O))

/-- Morphisms of sheaves of sets that agree on sections are equal. -/
private theorem hom_ext_of_apply_eq {C : Type*} [Category C] {J : GrothendieckTopology C}
    {M N : Sheaf J (Type w)} {a b : M ⟶ N} (h : ∀ U z, a.hom.app U z = b.hom.app U z) :
    a = b := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  exact h U

/-- The multiplication of `f_* A` is the direct image of that of `A`, after `f_*(M × N) ≅ f_* M ×
f_* N`. -/
theorem exists_productComparison_multiplicationSheafMap (i j : ℤ) :
    ∃ R : f.toToposHom.pushforward.obj (underlyingPiece A i ⨯ underlyingPiece A j) ≅
        f.toToposHom.pushforward.obj (underlyingPiece A i) ⨯
          f.toToposHom.pushforward.obj (underlyingPiece A j),
      R.hom ≫ prod.fst = f.toToposHom.pushforward.map prod.fst ∧
      R.hom ≫ prod.snd = f.toToposHom.pushforward.map prod.snd ∧
      multiplicationSheafMap (pushforwardGradedAlgebra f A) i j =
        R.inv ≫ f.toToposHom.pushforward.map (multiplicationSheafMap A i j) := by
  obtain ⟨hpiece, hmul, -⟩ := isPushforwardGradedAlgebra_pushforwardGradedAlgebra f A
  obtain ⟨sourceMul, targetMul, R, hsource, htarget, hfst, hsnd, hfactor⟩ := hmul i j
  refine ⟨R, hfst, hsnd, ?_⟩
  have hsrc : sourceMul = multiplicationSheafMap A i j := hom_ext_of_apply_eq hsource
  have htgt : targetMul = multiplicationSheafMap (pushforwardGradedAlgebra f A) i j :=
    hom_ext_of_apply_eq htarget
  have hid : prod.lift
        (prod.fst ≫ (pieceComparison f A (pushforwardGradedAlgebra f A) hpiece i).hom)
        (prod.snd ≫ (pieceComparison f A (pushforwardGradedAlgebra f A) hpiece j).hom) =
      𝟙 (f.toToposHom.pushforward.obj (underlyingPiece A i) ⨯
        f.toToposHom.pushforward.obj (underlyingPiece A j)) := by
    have step : prod.lift
          (prod.fst ≫ 𝟙 (f.toToposHom.pushforward.obj (underlyingPiece A i)))
          (prod.snd ≫ 𝟙 (f.toToposHom.pushforward.obj (underlyingPiece A j))) =
        𝟙 (f.toToposHom.pushforward.obj (underlyingPiece A i) ⨯
          f.toToposHom.pushforward.obj (underlyingPiece A j)) := by
      simp
    exact step
  exact htgt ▸ ((Category.comp_id targetMul).symm.trans (hfactor.trans
    ((congrArg (fun t ↦ t ≫ (R.inv ≫ f.toToposHom.pushforward.map sourceMul)) hid).trans
      (Category.id_comp _)))).trans (congrArg
        (fun m ↦ R.inv ≫ f.toToposHom.pushforward.map m) hsrc)

end ProductComparison

/-! ### Transposition and binary products -/

section Transpose

variable {X : AlgebraicGeometry.RingedTopos.{v, u₁, w}}
  {Y : AlgebraicGeometry.RingedTopos.{v', u₁', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [EssentiallySmall.{w'} Y.C]
  (f : AlgebraicGeometry.RingedToposHom X Y)

omit [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [EssentiallySmall.{w'} Y.C] in
/-- The adjoint of a pair of morphisms is the pair of the adjoints. -/
theorem homEquiv_symm_prodLift {M N : Sheaf X.J (Type w)}
    (R : f.toToposHom.pushforward.obj (M ⨯ N) ≅
      f.toToposHom.pushforward.obj M ⨯ f.toToposHom.pushforward.obj N)
    (hfst : R.hom ≫ prod.fst = f.toToposHom.pushforward.map prod.fst)
    (hsnd : R.hom ≫ prod.snd = f.toToposHom.pushforward.map prod.snd)
    (W : Sheaf Y.J (Type w')) (P : W ⟶ f.toToposHom.pushforward.obj M)
    (Q : W ⟶ f.toToposHom.pushforward.obj N) :
    (f.toToposHom.adj.homEquiv W (M ⨯ N)).symm (prod.lift P Q ≫ R.inv) =
      prod.lift ((f.toToposHom.adj.homEquiv W M).symm P)
        ((f.toToposHom.adj.homEquiv W N).symm Q) := by
  have hleft : (prod.lift P Q ≫ R.inv) ≫ f.toToposHom.pushforward.map prod.fst = P :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun k ↦ prod.lift P Q ≫ k)
        ((congrArg (fun k ↦ R.inv ≫ k) hfst.symm).trans (R.inv_hom_id_assoc _))).trans
          (prod.lift_fst P Q))
  have hright : (prod.lift P Q ≫ R.inv) ≫ f.toToposHom.pushforward.map prod.snd = Q :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun k ↦ prod.lift P Q ≫ k)
        ((congrArg (fun k ↦ R.inv ≫ k) hsnd.symm).trans (R.inv_hom_id_assoc _))).trans
          (prod.lift_snd P Q))
  refine prod.hom_ext ?_ ?_
  · exact ((f.toToposHom.adj.homEquiv_naturality_right_symm
        (prod.lift P Q ≫ R.inv) prod.fst).symm.trans
      (congrArg (fun k ↦ (f.toToposHom.adj.homEquiv W M).symm k) hleft)).trans
        (prod.lift_fst _ _).symm
  · exact ((f.toToposHom.adj.homEquiv_naturality_right_symm
        (prod.lift P Q ≫ R.inv) prod.snd).symm.trans
      (congrArg (fun k ↦ (f.toToposHom.adj.homEquiv W N).symm k) hright)).trans
        (prod.lift_snd _ _).symm

variable (A : SheafOfModules.GradedAlgebra.{w, w} (SheafOfModules.Tensor.ringSheaf X.O))

/-- The adjoint of a product is the product of the adjoints. -/
theorem homEquiv_symm_prodLift_multiplicationSheafMap (i j : ℤ)
    (W : Sheaf Y.J (Type w'))
    (P : W ⟶ f.toToposHom.pushforward.obj (underlyingPiece A i))
    (Q : W ⟶ f.toToposHom.pushforward.obj (underlyingPiece A j)) :
    (f.toToposHom.adj.homEquiv W (underlyingPiece A (i + j))).symm
        (prod.lift P Q ≫ multiplicationSheafMap (pushforwardGradedAlgebra f A) i j) =
      prod.lift ((f.toToposHom.adj.homEquiv W (underlyingPiece A i)).symm P)
          ((f.toToposHom.adj.homEquiv W (underlyingPiece A j)).symm Q) ≫
        multiplicationSheafMap A i j := by
  obtain ⟨R, hfst, hsnd, hmul⟩ := exists_productComparison_multiplicationSheafMap f A i j
  refine Eq.trans (congrArg (fun k ↦
    (f.toToposHom.adj.homEquiv W (underlyingPiece A (i + j))).symm (prod.lift P Q ≫ k)) hmul) ?_
  refine Eq.trans (congrArg (fun k ↦
    (f.toToposHom.adj.homEquiv W (underlyingPiece A (i + j))).symm k)
      (Category.assoc (prod.lift P Q) R.inv
        (f.toToposHom.pushforward.map (multiplicationSheafMap A i j))).symm) ?_
  refine Eq.trans (f.toToposHom.adj.homEquiv_naturality_right_symm
    (prod.lift P Q ≫ R.inv) (multiplicationSheafMap A i j)) ?_
  exact congrArg (fun k ↦ k ≫ multiplicationSheafMap A i j)
    (homEquiv_symm_prodLift f R hfst hsnd W P Q)

end Transpose

/-! ### Transposition for a composite -/

section TransposeComp

variable {X Y Z : AlgebraicGeometry.RingedTopos.{v, u₁, w}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Z.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w})]
  [Z.J.HasSheafCompose (forget RingCat.{w})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [EssentiallySmall.{w} Y.C] [EssentiallySmall.{w} Z.C]
  (f : AlgebraicGeometry.RingedToposHom X Y) (g : AlgebraicGeometry.RingedToposHom Y Z)

omit [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [EssentiallySmall.{w} Y.C] in
/-- The adjoint of a section of `g_* f_* N` along `g ∘ f` is that along `f` of that along `g`. -/
theorem transposedSectionEquiv_comp_eq (U : Z.Cᵒᵖ) (N : Sheaf X.J (Type w))
    (s : (g.toToposHom.pushforward.obj (f.toToposHom.pushforward.obj N)).obj.obj U) :
    transposedSectionEquiv (g.comp f) U N s =
      (f.toToposHom.adj.homEquiv _ N).symm
        (transposedSectionEquiv g U (f.toToposHom.pushforward.obj N) s) := by
  have hsection : transposedSectionEquiv (g.comp f) U N s =
      f.toToposHom.inverseImage.map (g.toToposHom.inverseImage.map
          (sectionEquivSmall Z.J U
            (g.toToposHom.pushforward.obj (f.toToposHom.pushforward.obj N)) s)) ≫
        (g.comp f).toToposHom.adj.counit.app N :=
    Adjunction.homEquiv_counit (g.comp f).toToposHom.adj
      ((presheafToSheaf Z.J (Type w)).obj (shrinkYoneda.{w}.obj U.unop)) N
      (sectionEquivSmall Z.J U
        (g.toToposHom.pushforward.obj (f.toToposHom.pushforward.obj N)) s)
  have hcounit : (g.comp f).toToposHom.adj.counit.app N =
      f.toToposHom.inverseImage.map
          (g.toToposHom.adj.counit.app (f.toToposHom.pushforward.obj N)) ≫
        f.toToposHom.adj.counit.app N :=
    Adjunction.comp_counit_app g.toToposHom.adj f.toToposHom.adj N
  have houter : (f.toToposHom.adj.homEquiv
        (g.toToposHom.inverseImage.obj
          ((presheafToSheaf Z.J (Type w)).obj (shrinkYoneda.{w}.obj U.unop))) N).symm
        (transposedSectionEquiv g U (f.toToposHom.pushforward.obj N) s) =
      f.toToposHom.inverseImage.map
          (transposedSectionEquiv g U (f.toToposHom.pushforward.obj N) s) ≫
        f.toToposHom.adj.counit.app N :=
    Adjunction.homEquiv_counit f.toToposHom.adj _ N _
  have hinner : transposedSectionEquiv g U (f.toToposHom.pushforward.obj N) s =
      g.toToposHom.inverseImage.map
          (sectionEquivSmall Z.J U
            (g.toToposHom.pushforward.obj (f.toToposHom.pushforward.obj N)) s) ≫
        g.toToposHom.adj.counit.app (f.toToposHom.pushforward.obj N) :=
    Adjunction.homEquiv_counit g.toToposHom.adj
      ((presheafToSheaf Z.J (Type w)).obj (shrinkYoneda.{w}.obj U.unop))
      (f.toToposHom.pushforward.obj N)
      (sectionEquivSmall Z.J U
        (g.toToposHom.pushforward.obj (f.toToposHom.pushforward.obj N)) s)
  rw [hsection, hcounit, houter, hinner, Functor.map_comp, Category.assoc]

variable [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Z.J.HasSheafCompose (forget AddCommGrpCat.{w})]

omit [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [EssentiallySmall.{w} Y.C] in
/-- The adjoint of a section of `g_* f_* M` along `g ∘ f` is that along `f` of that along `g`, for
modules. -/
theorem pushedSectionEquiv_comp_eq
    (M : SheafOfModules.{w} (SheafOfModules.Tensor.ringSheaf X.O)) (U : Z.Cᵒᵖ)
    (s : (g.pushforwardModules.obj (f.pushforwardModules.obj M)).val.obj U) :
    pushedSectionEquiv (g.comp f) M U s =
      (f.toToposHom.adj.homEquiv _ (DCAG.underlyingModuleSheaf X.J M)).symm
        (pushedSectionEquiv g (f.pushforwardModules.obj M) U s) :=
  transposedSectionEquiv_comp_eq f g U (DCAG.underlyingModuleSheaf X.J M) s

end TransposeComp

/-! ### The comparison of the direct images of a sheaf of graded algebras -/

section CompIso

variable {X Y Z : AlgebraicGeometry.RingedTopos.{v, u₁, w}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Z.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w})]
  [Z.J.HasSheafCompose (forget RingCat.{w})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [EssentiallySmall.{w} Y.C] [EssentiallySmall.{w} Z.C]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Z.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  (f : AlgebraicGeometry.RingedToposHom X Y) (g : AlgebraicGeometry.RingedToposHom Y Z)
  (A : SheafOfModules.GradedAlgebra.{w, w} (SheafOfModules.Tensor.ringSheaf X.O))

omit [HasWeakSheafify Y.J AddCommGrpCat.{w}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The multiplications of `g_* f_* A` and `(g ∘ f)_* A` agree on sections. -/
theorem transposedMultiplicationAt_comp (i j : ℤ) (U : Z.Cᵒᵖ)
    (x : (g.pushforwardModules.obj
      (f.pushforwardModules.obj (A.piece i))).val.obj U)
    (y : (g.pushforwardModules.obj
      (f.pushforwardModules.obj (A.piece j))).val.obj U) :
    transposedMultiplicationAt g (pushforwardGradedAlgebra f A) i j U x y =
      transposedMultiplicationAt (g.comp f) A i j U x y := by
  apply (pushedSectionEquiv (g.comp f) (A.piece (i + j)) U).injective
  have hright : pushedSectionEquiv (g.comp f) (A.piece (i + j)) U
        (transposedMultiplicationAt (g.comp f) A i j U x y) =
      prod.lift (pushedSectionEquiv (g.comp f) (A.piece i) U x)
          (pushedSectionEquiv (g.comp f) (A.piece j) U y) ≫
        multiplicationSheafMap A i j :=
    (pushedSectionEquiv (g.comp f) (A.piece (i + j)) U).apply_symm_apply _
  have hleft : pushedSectionEquiv g ((pushforwardGradedAlgebra f A).piece (i + j)) U
        (transposedMultiplicationAt g (pushforwardGradedAlgebra f A) i j U x y) =
      prod.lift (pushedSectionEquiv g ((pushforwardGradedAlgebra f A).piece i) U x)
          (pushedSectionEquiv g ((pushforwardGradedAlgebra f A).piece j) U y) ≫
        multiplicationSheafMap (pushforwardGradedAlgebra f A) i j :=
    (pushedSectionEquiv g ((pushforwardGradedAlgebra f A).piece (i + j)) U).apply_symm_apply _
  refine Eq.trans (pushedSectionEquiv_comp_eq f g (A.piece (i + j)) U _) ?_
  refine Eq.trans (congrArg (fun k ↦
    (f.toToposHom.adj.homEquiv _ (underlyingPiece A (i + j))).symm k) hleft) ?_
  refine Eq.trans (homEquiv_symm_prodLift_multiplicationSheafMap f A i j _ _ _) ?_
  refine Eq.trans ?_ hright.symm
  exact congrArg₂ (fun a b ↦ prod.lift a b ≫ multiplicationSheafMap A i j)
    (pushedSectionEquiv_comp_eq f g (A.piece i) U x).symm
    (pushedSectionEquiv_comp_eq f g (A.piece j) U y).symm

/-- The homomorphism `g_* f_* A ⟶ (g ∘ f)_* A`. -/
noncomputable def pushforwardGradedAlgebraCompHom :
    pushforwardGradedAlgebra g (pushforwardGradedAlgebra f A) ⟶
      pushforwardGradedAlgebra (g.comp f) A where
  app n := (AlgebraicGeometry.RingedToposHom.pushforwardModulesCompIso f g).inv.app (A.piece n)
  map_mul i j U x y := transposedMultiplicationAt_comp f g A i j U x y

/-- The homomorphism `(g ∘ f)_* A ⟶ g_* f_* A`. -/
noncomputable def pushforwardGradedAlgebraCompInv :
    pushforwardGradedAlgebra (g.comp f) A ⟶
      pushforwardGradedAlgebra g (pushforwardGradedAlgebra f A) where
  app n := (AlgebraicGeometry.RingedToposHom.pushforwardModulesCompIso f g).hom.app (A.piece n)
  map_mul i j U x y := (transposedMultiplicationAt_comp f g A i j U x y).symm

/-- The isomorphism `g_* f_* A ≅ (g ∘ f)_* A` of sheaves of graded algebras. -/
noncomputable def pushforwardGradedAlgebraCompIsoApp :
    pushforwardGradedAlgebra g (pushforwardGradedAlgebra f A) ≅
      pushforwardGradedAlgebra (g.comp f) A where
  hom := pushforwardGradedAlgebraCompHom f g A
  inv := pushforwardGradedAlgebraCompInv f g A
  hom_inv_id := SheafOfModules.GradedAlgebra.Hom.ext fun n ↦
    (AlgebraicGeometry.RingedToposHom.pushforwardModulesCompIso f g).inv_hom_id_app (A.piece n)
  inv_hom_id := SheafOfModules.GradedAlgebra.Hom.ext fun n ↦
    (AlgebraicGeometry.RingedToposHom.pushforwardModulesCompIso f g).hom_inv_id_app (A.piece n)

variable {A}

/-- The isomorphism `g_* f_* ≅ (g ∘ f)_*` on sheaves of graded algebras. -/
noncomputable def pushforwardGradedAlgebraFunctorCompIso :
    pushforwardGradedAlgebraFunctor f ⋙ pushforwardGradedAlgebraFunctor g ≅
      pushforwardGradedAlgebraFunctor (g.comp f) :=
  NatIso.ofComponents (fun A ↦ pushforwardGradedAlgebraCompIsoApp f g A)
    (fun φ ↦ SheafOfModules.GradedAlgebra.Hom.ext fun n ↦
      (AlgebraicGeometry.RingedToposHom.pushforwardModulesCompIso f g).inv.naturality (φ.app n))

/-- `pushforwardGradedAlgebraFunctorCompIso` in degree `n` is the isomorphism on modules. -/
@[simp]
theorem pushforwardGradedAlgebraFunctorCompIso_hom_app_app
    (A : SheafOfModules.GradedAlgebra.{w, w} (SheafOfModules.Tensor.ringSheaf X.O)) (n : ℤ) :
    ((pushforwardGradedAlgebraFunctorCompIso f g).hom.app A).app n =
      (AlgebraicGeometry.RingedToposHom.pushforwardModulesCompIso f g).inv.app (A.piece n) :=
  rfl

/-- The inverse of `pushforwardGradedAlgebraFunctorCompIso` in degree `n` is that on modules. -/
@[simp]
theorem pushforwardGradedAlgebraFunctorCompIso_inv_app_app
    (A : SheafOfModules.GradedAlgebra.{w, w} (SheafOfModules.Tensor.ringSheaf X.O)) (n : ℤ) :
    ((pushforwardGradedAlgebraFunctorCompIso f g).inv.app A).app n =
      (AlgebraicGeometry.RingedToposHom.pushforwardModulesCompIso f g).hom.app (A.piece n) :=
  rfl

end CompIso

/-! ### The unconditional composition comparison for pullbacks -/

section Pullback

variable {X Y Z : AlgebraicGeometry.RingedTopos.{v, u₁, w}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Z.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w})]
  [Z.J.HasSheafCompose (forget RingCat.{w})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Z.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [EssentiallySmall.{w} Y.C] [EssentiallySmall.{w} Z.C]
  (f : AlgebraicGeometry.RingedToposHom X Y) (g : AlgebraicGeometry.RingedToposHom Y Z)

/-- The isomorphism `g_* f_* ≅ (g ∘ f)_*` for the functors `gradedPush`. -/
noncomputable def gradedPushCompIso :
    gradedPush f ⋙ gradedPush g ≅ gradedPush (g.comp f) :=
  pushforwardGradedAlgebraFunctorCompIso f g

end Pullback
end DCAG.Sheaves.GradedAlgebraEssentiallySmall
