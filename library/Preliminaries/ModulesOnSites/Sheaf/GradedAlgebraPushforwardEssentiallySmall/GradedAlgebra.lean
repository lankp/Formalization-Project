/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedAlgebraPushforwardEssentiallySmall/
GradedAlgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraPushforwardEssentiallySmall.SectionMultiplication

/-!
# The direct image of a sheaf of graded algebras
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

open AlgebraicGeometry DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward
open DCAG.Sites.SheafSection
open scoped DCAG.Sites.SheafSection.OfEssentiallySmall

namespace DCAG.Sheaves.GradedAlgebraEssentiallySmall

open DCAG.Sheaves.GradedAlgebraPushforward

universe u u' u₂ v v' v₂ w w' x x' u₁ u₁'

variable {X : RingedTopos.{v, u₁, w}} {Y : RingedTopos.{v', u₁', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  [EssentiallySmall.{w} X.C] [EssentiallySmall.{w'} Y.C]

private noncomputable def transportedMultiplicationMap
    (f : RingedToposHom X Y)
    (A : SheafOfModules.GradedAlgebra (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite X).O))
    (B : SheafOfModules.GradedAlgebra (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite Y).O))
    (h : ∀ n, B.piece n =
      f.pushforwardModules.obj
        (A.piece n)) (i j : ℤ) :
    underlyingPiece B i ⨯ underlyingPiece B j ⟶ underlyingPiece B (i + j) :=
  Limits.prod.map (pieceComparison f A B h i).hom (pieceComparison f A B h j).hom ≫
    pushforwardMultiplicationMap f A i j ≫
    (pieceComparison f A B h (i + j)).inv

omit [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
    [EssentiallySmall.{w} X.C] [EssentiallySmall.{w'} Y.C] in
private lemma transportedMultiplicationMap_comp_pieceComparison
    (f : RingedToposHom X Y)
    (A : SheafOfModules.GradedAlgebra (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite X).O))
    (B : SheafOfModules.GradedAlgebra (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite Y).O))
    (h : ∀ n, B.piece n =
      f.pushforwardModules.obj
        (A.piece n)) (i j : ℤ) :
    transportedMultiplicationMap f A B h i j ≫
        (pieceComparison f A B h (i + j)).hom =
      Limits.prod.lift
          (Limits.prod.fst ≫ (pieceComparison f A B h i).hom)
          (Limits.prod.snd ≫ (pieceComparison f A B h j).hom) ≫
        (pushforwardProductIso f (underlyingPiece A i) (underlyingPiece A j)).inv ≫
        f.toToposHom.pushforward.map (multiplicationSheafMap A i j) := by
  rw [transportedMultiplicationMap, pushforwardMultiplicationMap]
  simp [Category.assoc, Limits.prod.map]

attribute [local irreducible] transposedMultiplicationAt

/-- Sections of direct images in equal degrees with equal adjoints are equal. -/
private lemma heq_of_pushedSectionEquiv_hom_app_heq
    {X : RingedTopos.{v, u₁, w}} {Y : RingedTopos.{v', u₁', w'}}
    [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
    [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
    [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
    [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})] [EssentiallySmall.{w'} Y.C]
    (f : RingedToposHom X Y)
    (A : SheafOfModules.GradedAlgebra (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite X).O))
    (U : Y.Cᵒᵖ) {first second : ℤ} (index_eq : first = second)
    {left : (f.pushforwardModules.obj (A.piece first)).val.obj U}
    {right : (f.pushforwardModules.obj (A.piece second)).val.obj U}
    (value_eq : ∀ (V : X.Cᵒᵖ) (element : (f.toToposHom.inverseImage.obj
      ((presheafToSheaf Y.J (Type w')).obj (shrinkYoneda.{w'}.obj U.unop))).obj.obj V),
      HEq ((pushedSectionEquiv f (A.piece first) U left).hom.app V element)
        ((pushedSectionEquiv f (A.piece second) U right).hom.app V element)) :
    HEq left right := by
  apply heq_of_equiv_heq
    (Source := fun degree ↦
      (f.pushforwardModules.obj
        (A.piece degree)).val.obj U)
    (Target := fun degree ↦ f.toToposHom.inverseImage.obj
      ((presheafToSheaf Y.J (Type w')).obj (shrinkYoneda.{w'}.obj U.unop)) ⟶
        underlyingPiece A degree)
    (fun degree ↦ pushedSectionEquiv f (A.piece degree) U) index_eq
  exact sheaf_hom_heq_of_pointwise (C := X.C) (J := X.J)
    (congrArg (underlyingPiece A) index_eq) _ _ value_eq

omit [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
    [EssentiallySmall.{w} X.C] in
/-- The multiplication of `f_* A` is associative. -/
lemma transposedMultiplicationAt_assoc
    (f : RingedToposHom X Y)
    (A : SheafOfModules.GradedAlgebra (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite X).O))
    (i j k : ℤ) (U : Y.Cᵒᵖ)
    (left : (f.pushforwardModules.obj
      (A.piece i)).val.obj U)
    (middle : (f.pushforwardModules.obj
      (A.piece j)).val.obj U)
    (right : (f.pushforwardModules.obj
      (A.piece k)).val.obj U) :
    HEq (transposedMultiplicationAt f A (i + j) k U
      (transposedMultiplicationAt f A i j U left middle) right)
      (transposedMultiplicationAt f A i (j + k) U left
        (transposedMultiplicationAt f A j k U middle right)) := by
  refine heq_of_pushedSectionEquiv_hom_app_heq f A U (add_assoc i j k) fun V element ↦ ?_
  rw [transposedMultiplicationAt_apply f A (i + j) k U _ _ V element,
    transposedMultiplicationAt_apply f A i (j + k) U _ _ V element,
    transposedMultiplicationAt_apply f A i j U left middle V element,
    transposedMultiplicationAt_apply f A j k U middle right V element]
  exact A.mul_assoc i j k V _ _ _

omit [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}] in
omit [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [EssentiallySmall.{w} X.C] in
private lemma pushedUnitSection_apply
    (f : RingedToposHom X Y)
    (A : SheafOfModules.GradedAlgebra (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite X).O))
    (U : Y.Cᵒᵖ) (V : X.Cᵒᵖ)
    (element : (f.toToposHom.inverseImage.obj
      ((presheafToSheaf Y.J (Type w')).obj (shrinkYoneda.{w'}.obj U.unop))).obj.obj V) :
    (pushedSectionEquiv f (A.piece 0) U
      ((pushforwardUnitSection f A).eval U)).hom.app V element = A.one.eval V := by
  let terminalElement : (⊤_ (Sheaf Y.J (Type w'))).obj.obj U :=
    (terminalPUnitIso (X := Y)).hom.hom.app U PUnit.unit
  rw [pushforwardUnitSection_eval f A U terminalElement]
  change (transposedSectionEquiv f U _
    ((pushedPieceUnderlyingIso f (A.piece 0)).hom.hom.app U
      ((pushforwardUnitMap f A ≫
        (pushedPieceUnderlyingIso f (A.piece 0)).inv).hom.app U terminalElement))).hom.app
          V element = _
  rw [← sheaf_comp_apply]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change (transposedSectionEquiv f U _
    ((f.toToposHom.pushforward.map (unitSheafMap A)).hom.app U
      ((pushforwardTerminalIso f).inv.hom.app U terminalElement))).hom.app V element = _
  rw [transposedSectionEquiv_comp]
  exact sheaf_comp_apply ..

omit [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}] in
omit [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [EssentiallySmall.{w} X.C] in
/-- The unit of `f_* A` is a left unit. -/
lemma transposedMultiplicationAt_one_mul
    (f : RingedToposHom X Y)
    (A : SheafOfModules.GradedAlgebra (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite X).O))
    (i : ℤ) (U : Y.Cᵒᵖ)
    (value : (f.pushforwardModules.obj
      (A.piece i)).val.obj U) :
    HEq (transposedMultiplicationAt f A 0 i U
      ((pushforwardUnitSection f A).eval U) value) value := by
  refine heq_of_pushedSectionEquiv_hom_app_heq f A U (zero_add i) fun V element ↦ ?_
  rw [transposedMultiplicationAt_apply f A 0 i U _ value V element,
    pushedUnitSection_apply f A U V element]
  exact A.one_mul i V _

omit [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}] in
omit [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [EssentiallySmall.{w} X.C] in
/-- The unit of `f_* A` is a right unit. -/
lemma transposedMultiplicationAt_mul_one
    (f : RingedToposHom X Y)
    (A : SheafOfModules.GradedAlgebra (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite X).O))
    (i : ℤ) (U : Y.Cᵒᵖ)
    (value : (f.pushforwardModules.obj
      (A.piece i)).val.obj U) :
    HEq (transposedMultiplicationAt f A i 0 U value
      ((pushforwardUnitSection f A).eval U)) value := by
  refine heq_of_pushedSectionEquiv_hom_app_heq f A U (add_zero i) fun V element ↦ ?_
  rw [transposedMultiplicationAt_apply f A i 0 U value _ V element,
    pushedUnitSection_apply f A U V element]
  exact A.mul_one i V _

/-- The direct image `f_* A` of a sheaf of graded algebras. -/
noncomputable def pushforwardGradedAlgebra
    (f : RingedToposHom X Y)
    (A : SheafOfModules.GradedAlgebra (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite X).O)) :
    SheafOfModules.GradedAlgebra (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite Y).O) where
  piece degree := f.pushforwardModules.obj (A.piece degree)
  mul := pushforwardBilinearMap f A
  one := pushforwardUnitSection f A
  mul_assoc := transposedMultiplicationAt_assoc f A
  one_mul := transposedMultiplicationAt_one_mul f A
  mul_one := transposedMultiplicationAt_mul_one f A

omit [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
    [EssentiallySmall.{w} X.C] in
/-- The multiplication of `f_* A` on sections is `transposedMultiplicationAt`. -/
theorem pushforwardGradedAlgebra_mul_app
    (f : RingedToposHom X Y)
    (A : SheafOfModules.GradedAlgebra (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite X).O))
    (i j : ℤ) (U : Y.Cᵒᵖ)
    (left : (f.pushforwardModules.obj (A.piece i)).val.obj U)
    (right : (f.pushforwardModules.obj (A.piece j)).val.obj U) :
    ((pushforwardGradedAlgebra f A).mul i j).app U left right =
      transposedMultiplicationAt f A i j U left right :=
  rfl

omit [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
    [EssentiallySmall.{w} X.C] in
/-- The multiplication and unit of `f_* A` are the direct images of those of `A`. -/
theorem isPushforwardGradedAlgebra_pushforwardGradedAlgebra
    (f : RingedToposHom X Y)
    (A : SheafOfModules.GradedAlgebra (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite X).O)) :
    IsPushforwardGradedAlgebra f A (pushforwardGradedAlgebra f A) := by
  classical
  refine ⟨(fun _ ↦ rfl), ?_, ?_⟩
  · intro i j
    refine ⟨multiplicationSheafMap A i j, pushedMultiplicationSheafMap f A i j,
      pushforwardProductIso f (underlyingPiece A i) (underlyingPiece A j),
      (fun _ _ ↦ rfl), ?_, pushforwardProductIso_hom_fst f _ _,
      pushforwardProductIso_hom_snd f _ _, ?_⟩
    · intro U element
      exact pushedMultiplicationSheafMap_apply f A i j U element
    · exact transportedMultiplicationMap_comp_pieceComparison f A
        (pushforwardGradedAlgebra f A) (fun _ ↦ rfl) i j
  · refine ⟨unitSheafMap A,
      pushforwardUnitMap f A ≫ (pushedPieceUnderlyingIso f (A.piece 0)).inv,
      pushforwardTerminalIso f, (fun _ _ ↦ rfl), ?_, ?_⟩
    · intro U element
      exact (pushforwardUnitSection_eval f A U element).symm
    · change (pushforwardUnitMap f A ≫
        (pushedPieceUnderlyingIso f (A.piece 0)).inv) ≫
        (pushedPieceUnderlyingIso f (A.piece 0)).hom = _
      exact (Category.assoc _ _ _).trans
        ((congrArg _ (Iso.inv_hom_id _)).trans (Category.comp_id _))

/-! ### The direct image of graded algebras as a functor -/

omit [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
    [EssentiallySmall.{w} X.C] in
/-- The adjoint of a section of `f_* M` is that for the sheaf of sets. -/
theorem pushedSectionEquiv_eq_transposedSectionEquiv
    (f : RingedToposHom X Y)
    (M : SheafOfModules ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O)) (U : Y.Cᵒᵖ)
    (x : (f.pushforwardModules.obj M).val.obj U) :
    pushedSectionEquiv f M U x =
      transposedSectionEquiv f U (DCAG.underlyingModuleSheaf X.J M) x :=
  rfl

omit [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
    [EssentiallySmall.{w} X.C] in
/-- The adjoint of a section of `f_* M` is natural in `M`. -/
theorem pushedSectionEquiv_map
    (f : RingedToposHom X Y)
    {M N : SheafOfModules ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O)}
    (g : M ⟶ N) (U : Y.Cᵒᵖ)
    (x : (f.pushforwardModules.obj M).val.obj U) :
    pushedSectionEquiv f N U ((f.pushforwardModules.map g).val.app U x) =
      pushedSectionEquiv f M U x ≫
        (Sheaf.moduleSheafFunctor
          ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O)).map g :=
  transposedSectionEquiv_comp f U
    ((Sheaf.moduleSheafFunctor ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O)).map g) x

end DCAG.Sheaves.GradedAlgebraEssentiallySmall
