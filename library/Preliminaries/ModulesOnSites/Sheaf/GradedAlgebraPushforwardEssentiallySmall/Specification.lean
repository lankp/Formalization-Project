/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedAlgebraPushforwardEssentiallySmall/
Specification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.PullbackModuleFunctor
public import Mathlib.CategoryTheory.Subterminal
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraPushforward.TransportedAddition
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraPushforward.Specification
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraPushforward.BilinearMultiplication
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraPushforward.Construction
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedDegreeColimits
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.SitesAndSheaves.SheafSectionEssentiallySmall
public import Preliminaries.ModulesOnSites.ToposThickening.PushforwardComparison.Basic

/-!
# The direct image of a sheaf of graded algebras and its operations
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

/-- The ringed site of a ringed topos. -/
abbrev ringedSite (Z : RingedTopos.{v, u₁, w}) :
    RingedSite.{u₁, v, w} :=
  { C := Z.C, J := Z.J, O := Z.O }

/-- The sheaf of sets of a piece of `A`. -/
noncomputable abbrev underlyingPiece
    (A : SheafOfModules.GradedAlgebra (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite X).O))
    (n : ℤ) :
    Sheaf X.J (Type w) :=
  DCAG.underlyingModuleSheaf X.J (A.piece n)

/-- The sheaf of sets of a piece of `B` is the direct image of that of `A`. -/
noncomputable def pieceComparison
    (f : RingedToposHom X Y)
    (A : SheafOfModules.GradedAlgebra (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite X).O))
    (B : SheafOfModules.GradedAlgebra (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite Y).O))
    (h : ∀ n, B.piece n =
      f.pushforwardModules.obj
        (A.piece n)) (n : ℤ) :
    underlyingPiece B n ≅ f.toToposHom.pushforward.obj (underlyingPiece A n) :=
  (Sheaf.moduleSheafFunctor ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)).mapIso
      (eqToIso (h n)) ≪≫
    f.pushforwardModulesUnderlyingIso.app
      (A.piece n)

/-- The unit of `B` is the direct image of that of `A`, for pieces compared by `h`. -/
def IsPushforwardUnit
    (f : RingedToposHom X Y)
    (A : SheafOfModules.GradedAlgebra (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite X).O))
    (B : SheafOfModules.GradedAlgebra (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite Y).O))
    (h : ∀ n, B.piece n = f.pushforwardModules.obj (A.piece n)) : Prop :=
  ∃ (sourceUnit : (⊤_ (Sheaf X.J (Type w))) ⟶ underlyingPiece A 0)
    (targetUnit : (⊤_ (Sheaf Y.J (Type w'))) ⟶ underlyingPiece B 0)
    (terminalIso : f.toToposHom.pushforward.obj (⊤_ (Sheaf X.J (Type w))) ≅
      (⊤_ (Sheaf Y.J (Type w')))),
    (∀ (U : X.Cᵒᵖ) (z : (⊤_ (Sheaf X.J (Type w))).obj.obj U),
      sourceUnit.hom.app U z = A.one.eval U) ∧
    (∀ (U : Y.Cᵒᵖ) (z : (⊤_ (Sheaf Y.J (Type w'))).obj.obj U),
      targetUnit.hom.app U z = B.one.eval U) ∧
    (targetUnit ≫ (pieceComparison f A B h 0).hom =
      terminalIso.inv ≫ f.toToposHom.pushforward.map sourceUnit)

/-- The pieces of `B` are the direct images of those of `A`, and its multiplication and unit are the
direct images of those of `A`. -/
def IsPushforwardGradedAlgebra
    (f : RingedToposHom X Y)
    (A : SheafOfModules.GradedAlgebra (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite X).O))
    (B : SheafOfModules.GradedAlgebra (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite Y).O)) :
    Prop :=
  ∃ h : ∀ n, B.piece n = f.pushforwardModules.obj (A.piece n), (∀ i j : ℤ, ∃ (sourceMul :
        underlyingPiece A i ⨯ underlyingPiece A j ⟶ underlyingPiece A (i + j))
      (targetMul : underlyingPiece B i ⨯ underlyingPiece B j ⟶ underlyingPiece B (i + j))
      (productIso : f.toToposHom.pushforward.obj (underlyingPiece A i ⨯ underlyingPiece A j) ≅
          f.toToposHom.pushforward.obj (underlyingPiece A i) ⨯
            f.toToposHom.pushforward.obj (underlyingPiece A j)),
      (∀ (U : X.Cᵒᵖ) (z : (underlyingPiece A i ⨯ underlyingPiece A j).obj.obj U),
        sourceMul.hom.app U z = (A.mul i j).app U
            ((Limits.prod.fst : underlyingPiece A i ⨯ underlyingPiece A j ⟶
              underlyingPiece A i).hom.app U z)
            ((Limits.prod.snd : underlyingPiece A i ⨯ underlyingPiece A j ⟶
              underlyingPiece A j).hom.app U z)) ∧
      (∀ (U : Y.Cᵒᵖ) (z : (underlyingPiece B i ⨯ underlyingPiece B j).obj.obj U),
        targetMul.hom.app U z = (B.mul i j).app U
            ((Limits.prod.fst : underlyingPiece B i ⨯ underlyingPiece B j ⟶
              underlyingPiece B i).hom.app U z)
            ((Limits.prod.snd : underlyingPiece B i ⨯ underlyingPiece B j ⟶
              underlyingPiece B j).hom.app U z)) ∧
      (productIso.hom ≫ Limits.prod.fst = f.toToposHom.pushforward.map (Limits.prod.fst :
          underlyingPiece A i ⨯ underlyingPiece A j ⟶ underlyingPiece A i)) ∧
      (productIso.hom ≫ Limits.prod.snd = f.toToposHom.pushforward.map (Limits.prod.snd :
          underlyingPiece A i ⨯ underlyingPiece A j ⟶ underlyingPiece A j)) ∧
      (targetMul ≫ (pieceComparison f A B h (i + j)).hom = Limits.prod.lift
          (Limits.prod.fst ≫ (pieceComparison f A B h i).hom)
          (Limits.prod.snd ≫ (pieceComparison f A B h j).hom) ≫
          productIso.inv ≫ f.toToposHom.pushforward.map sourceMul)) ∧
    IsPushforwardUnit f A B h

/-- The multiplication of `A` as a morphism of sheaves of sets. -/
noncomputable def multiplicationSheafMap
    (A : SheafOfModules.GradedAlgebra (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite X).O))
    (i j : ℤ) :
    underlyingPiece A i ⨯ underlyingPiece A j ⟶ underlyingPiece A (i + j) := by
  refine ObjectProperty.homMk { app := fun U ↦ ?_, naturality := ?_ }
  · exact ↾fun z ↦ (A.mul i j).app U ((Limits.prod.fst : underlyingPiece A i ⨯ underlyingPiece A j ⟶
        underlyingPiece A i).hom.app U z)
      ((Limits.prod.snd : underlyingPiece A i ⨯ underlyingPiece A j ⟶
        underlyingPiece A j).hom.app U z)
  · intro U V g
    ext z
    have hf := congrArg (fun h ↦ (ConcreteCategory.hom h) z)
      ((Limits.prod.fst : underlyingPiece A i ⨯ underlyingPiece A j ⟶
        underlyingPiece A i).hom.naturality g)
    have hs := congrArg (fun h ↦ (ConcreteCategory.hom h) z)
      ((Limits.prod.snd : underlyingPiece A i ⨯ underlyingPiece A j ⟶
        underlyingPiece A j).hom.naturality g)
    simp only [CategoryTheory.comp_apply] at hf hs
    change (A.mul i j).app V ((Limits.prod.fst : underlyingPiece A i ⨯ underlyingPiece A j ⟶
        underlyingPiece A i).hom.app V
        ((underlyingPiece A i ⨯ underlyingPiece A j).obj.map g z))
      ((Limits.prod.snd : underlyingPiece A i ⨯ underlyingPiece A j ⟶ underlyingPiece A j).hom.app V
        ((underlyingPiece A i ⨯ underlyingPiece A j).obj.map g z)) =
      (underlyingPiece A (i + j)).obj.map g ((A.mul i j).app U
          ((Limits.prod.fst : underlyingPiece A i ⨯ underlyingPiece A j ⟶
            underlyingPiece A i).hom.app U z)
          ((Limits.prod.snd : underlyingPiece A i ⨯ underlyingPiece A j ⟶
            underlyingPiece A j).hom.app U z))
    rw [hf, hs]
    exact ((A.mul i j).naturality g
      ((Limits.prod.fst : underlyingPiece A i ⨯ underlyingPiece A j ⟶
        underlyingPiece A i).hom.app U z)
      ((Limits.prod.snd : underlyingPiece A i ⨯ underlyingPiece A j ⟶
        underlyingPiece A j).hom.app U z)).symm

/-- The unit of `A`, as a section of `A_0`. -/
noncomputable def unitSheafMap
    (A : SheafOfModules.GradedAlgebra (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite X).O)) :
    (⊤_ (Sheaf X.J (Type w))) ⟶ underlyingPiece A 0 :=
  moduleSectionSheafMap (A.piece 0) A.one

/-- The multiplication `f_* A_i × f_* A_j ≅ f_*(A_i × A_j) ⟶ f_* A_{i+j}` on sheaves of sets. -/
noncomputable def pushforwardMultiplicationMap
    (f : RingedToposHom X Y)
    (A : SheafOfModules.GradedAlgebra (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite X).O))
    (i j : ℤ) :
    f.toToposHom.pushforward.obj (underlyingPiece A i) ⨯
      f.toToposHom.pushforward.obj (underlyingPiece A j) ⟶
        f.toToposHom.pushforward.obj (underlyingPiece A (i + j)) :=
  (pushforwardProductIso f (underlyingPiece A i) (underlyingPiece A j)).inv ≫
    f.toToposHom.pushforward.map (multiplicationSheafMap A i j)

/-- The sheaf of sets of `f_* M` is the direct image of that of `M`. -/
noncomputable def pushedPieceUnderlyingIso
    (f : RingedToposHom X Y)
    (M : SheafOfModules ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O)) :
    DCAG.underlyingModuleSheaf Y.J
      (f.pushforwardModules.obj M) ≅
        f.toToposHom.pushforward.obj (DCAG.underlyingModuleSheaf X.J M) := by
  exact
    f.pushforwardModulesUnderlyingIso.app M

/-- The multiplication of the pieces of `f_* A` on sheaves of sets. -/
noncomputable def pushedMultiplicationSheafMap
    (f : RingedToposHom X Y)
    (A : SheafOfModules.GradedAlgebra (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite X).O))
    (i j : ℤ) :
    DCAG.underlyingModuleSheaf Y.J
        (f.pushforwardModules.obj
          (A.piece i)) ⨯
      DCAG.underlyingModuleSheaf Y.J
        (f.pushforwardModules.obj
          (A.piece j)) ⟶
      DCAG.underlyingModuleSheaf Y.J
        (f.pushforwardModules.obj
          (A.piece (i + j))) :=
  Limits.prod.map (pushedPieceUnderlyingIso f (A.piece i)).hom
      (pushedPieceUnderlyingIso f (A.piece j)).hom ≫
    pushforwardMultiplicationMap f A i j ≫
    (pushedPieceUnderlyingIso f (A.piece (i + j))).inv

/-- The unit of `f_* A` on sheaves of sets. -/
noncomputable def pushforwardUnitMap
    (f : RingedToposHom X Y)
    (A : SheafOfModules.GradedAlgebra (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite X).O)) :
    (⊤_ (Sheaf Y.J (Type w'))) ⟶
      f.toToposHom.pushforward.obj (underlyingPiece A 0) :=
  (pushforwardTerminalIso f).inv ≫
    f.toToposHom.pushforward.map (unitSheafMap A)

/-- The unit of `f_* A`. -/
@[no_expose] noncomputable def pushforwardUnitSection
    (f : RingedToposHom X Y)
    (A : SheafOfModules.GradedAlgebra (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite X).O)) :
    (f.pushforwardModules.obj
      (A.piece 0)).sections :=
  sectionOfUnderlyingMap _
    (pushforwardUnitMap f A ≫
      f.pushforwardModulesUnderlyingIso.inv.app
        (A.piece 0))

omit [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
    [EssentiallySmall.{w'} Y.C] in
omit [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [EssentiallySmall.{w} X.C] in
private lemma moduleSectionSheafMap_pushforwardUnitSection
    (f : RingedToposHom X Y)
    (A : SheafOfModules.GradedAlgebra (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite X).O)) :
    moduleSectionSheafMap
        (f.pushforwardModules.obj
          (A.piece 0))
        (pushforwardUnitSection f A) =
      pushforwardUnitMap f A ≫
        f.pushforwardModulesUnderlyingIso.inv.app
          (A.piece 0) :=
  moduleSectionSheafMap_sectionOfUnderlyingMap _ _

omit [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
    [EssentiallySmall.{w'} Y.C] in
omit [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [EssentiallySmall.{w} X.C] in
/-- The unit of `f_* A` on sections. -/
lemma pushforwardUnitSection_eval
    (f : RingedToposHom X Y)
    (A : SheafOfModules.GradedAlgebra (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite X).O))
    (U : Y.Cᵒᵖ) (z : (⊤_ (Sheaf Y.J (Type w'))).obj.obj U) :
    (pushforwardUnitSection f A).eval U =
      (pushforwardUnitMap f A ≫
        f.pushforwardModulesUnderlyingIso.inv.app
          (A.piece 0)).hom.app U z := by
  have h := congrArg (fun k ↦ k.hom.app U z)
    (moduleSectionSheafMap_pushforwardUnitSection f A)
  change (pushforwardUnitSection f A).eval U =
    (pushforwardUnitMap f A ≫
      f.pushforwardModulesUnderlyingIso.inv.app
        (A.piece 0)).hom.app U z
  change (pushforwardUnitSection f A).eval U =
    (pushforwardUnitMap f A ≫
      f.pushforwardModulesUnderlyingIso.inv.app
        (A.piece 0)).hom.app U z at h
  exact h

/-- The sections over `U` of the direct image of a sheaf of sets are the morphisms from the inverse
image of the sheaf of `U`. -/
noncomputable def transposedSectionEquiv
    (f : RingedToposHom X Y) (U : Y.Cᵒᵖ) (M : Sheaf X.J (Type w)) :
    (f.toToposHom.pushforward.obj M).obj.obj U ≃
      (f.toToposHom.inverseImage.obj
        ((presheafToSheaf Y.J (Type w')).obj (shrinkYoneda.{w'}.obj U.unop)) ⟶ M) :=
  (sectionEquivSmall Y.J U _).trans (f.toToposHom.adj.homEquiv _ _).symm

omit [X.J.HasSheafCompose (forget AddCommGrpCat.{w})] [Y.J.HasSheafCompose (forget
    AddCommGrpCat.{w'})] [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective
    AddCommGrpCat.{w}] [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective
    AddCommGrpCat.{w'}] [EssentiallySmall.{w} X.C] in
/-- `transposedSectionEquiv` is natural. -/
lemma transposedSectionEquiv_comp
    (f : RingedToposHom X Y) (U : Y.Cᵒᵖ)
    {M N : Sheaf X.J (Type w)} (morphism : M ⟶ N)
    (element : (f.toToposHom.pushforward.obj M).obj.obj U) :
    transposedSectionEquiv f U N
      ((f.toToposHom.pushforward.map morphism).hom.app U element) =
        transposedSectionEquiv f U M element ≫ morphism := by
  dsimp [transposedSectionEquiv]
  rw [sectionEquivSmall_comp, Adjunction.homEquiv_naturality_right_symm]

/-- The sections over `U` of `f_* M` are the morphisms from the inverse image of the sheaf of `U` to
`M`. -/
noncomputable def pushedSectionEquiv
    (f : RingedToposHom X Y)
    (M : SheafOfModules ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O)) (U : Y.Cᵒᵖ) :
    (f.pushforwardModules.obj M).val.obj U ≃
      (f.toToposHom.inverseImage.obj
        ((presheafToSheaf Y.J (Type w')).obj (shrinkYoneda.{w'}.obj U.unop)) ⟶
          DCAG.underlyingModuleSheaf X.J M) :=
  ((Functor.mapIso ((sheafToPresheaf Y.J (Type w')) ⋙
    (evaluation Y.Cᵒᵖ (Type w')).obj U) (pushedPieceUnderlyingIso f M)).toEquiv).trans
    (transposedSectionEquiv f U _)

omit [X.J.HasSheafCompose (forget AddCommGrpCat.{w})] [Y.J.HasSheafCompose (forget
    AddCommGrpCat.{w'})] [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective
    AddCommGrpCat.{w}] [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective
    AddCommGrpCat.{w'}] [EssentiallySmall.{w} X.C] in
private lemma transposedSectionEquiv_pair
    (f : RingedToposHom X Y) (U : Y.Cᵒᵖ)
    (M N : Sheaf X.J (Type w))
    (element : (f.toToposHom.pushforward.obj (M ⨯ N)).obj.obj U) :
    transposedSectionEquiv f U (M ⨯ N) element =
      prod.lift
        (transposedSectionEquiv f U M
          ((f.toToposHom.pushforward.map prod.fst).hom.app U element))
        (transposedSectionEquiv f U N
          ((f.toToposHom.pushforward.map prod.snd).hom.app U element)) := by
  apply prod.hom_ext <;> simp [← transposedSectionEquiv_comp]

omit [X.J.HasSheafCompose (forget AddCommGrpCat.{w})] [Y.J.HasSheafCompose (forget
    AddCommGrpCat.{w'})] [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective
    AddCommGrpCat.{w}] [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective
    AddCommGrpCat.{w'}] [EssentiallySmall.{w} X.C] in
/-- The section of `P` that corresponds to the value of an operation `M × N ⟶ P` on a pair. -/
lemma transposedSectionEquiv_binary
    (f : RingedToposHom X Y) (U : Y.Cᵒᵖ)
    (M N P : Sheaf X.J (Type w)) (operation : M ⨯ N ⟶ P)
    (element : (f.toToposHom.pushforward.obj M ⨯
      f.toToposHom.pushforward.obj N).obj.obj U) :
    transposedSectionEquiv f U P
      (((pushforwardProductIso f M N).inv ≫
        f.toToposHom.pushforward.map operation).hom.app U element) =
      prod.lift
        (transposedSectionEquiv f U M
          ((prod.fst : _ ⨯ _ ⟶ f.toToposHom.pushforward.obj M).hom.app U element))
        (transposedSectionEquiv f U N
          ((prod.snd : _ ⨯ _ ⟶ f.toToposHom.pushforward.obj N).hom.app U element)) ≫
        operation := by
  change transposedSectionEquiv f U P
    ((f.toToposHom.pushforward.map operation).hom.app U
      ((pushforwardProductIso f M N).inv.hom.app U element)) = _
  rw [transposedSectionEquiv_comp, transposedSectionEquiv_pair]
  congr 2
  · congr 1
    have equality : (pushforwardProductIso f M N).inv ≫
        f.toToposHom.pushforward.map prod.fst = prod.fst := by
      rw [← pushforwardProductIso_hom_fst, Iso.inv_hom_id_assoc]
    exact congrArg (fun morphism ↦ morphism.hom.app U element) equality
  · congr 1
    have equality : (pushforwardProductIso f M N).inv ≫
        f.toToposHom.pushforward.map prod.snd = prod.snd := by
      rw [← pushforwardProductIso_hom_snd, Iso.inv_hom_id_assoc]
    exact congrArg (fun morphism ↦ morphism.hom.app U element) equality

end DCAG.Sheaves.GradedAlgebraEssentiallySmall
