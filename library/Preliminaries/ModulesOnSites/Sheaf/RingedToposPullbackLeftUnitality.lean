/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposPullbackLeftUnitality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Preliminaries.CohomologyOnSites.DerivedPullback.PullbackTensorComplex
public import Preliminaries.ModulesOnSites.RingedToposModulesPullbackTopos
public import Preliminaries.ModulesOnSites.Sheaf.BilinearValueFormulas
public import Preliminaries.ModulesOnSites.Sheaf.ExtendScalarsTensorUnit
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorNaturality
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackMonoidal
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackUnitValue
public import Preliminaries.ModulesOnSites.Sheaf.TensorAssociatorSections
public import Preliminaries.ModulesOnSites.Sheaf.TensorProductRightExact
public import Preliminaries.ModulesOnSites.TensorUnit
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
import Preliminaries.ModulesOnSites.RingedToposSiteHomOfRingedSite
import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
import Preliminaries.ModulesOnSites.Sites.Localization.RingedSiteMorphismLocalization
import Preliminaries.ModulesOnSites.ToposThickening.PushforwardComparison.Basic

/-!
# Pullback along a morphism of ringed topoi respects the left unitors

## References

* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry CategoryTheory.Sheaf
open scoped TensorProduct
open AlgebraicGeometry.SheafOfModules DCAG.Sheaves.RingedToposModules
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

universe w w' v u v' u'

attribute [local instance] DCAG.SheafOfModules.Strict.monoidalUnderlyingRingSheaf

namespace DCAG.SheafOfModules.RingedToposPullback

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  (f : DCAG.Sheaves.RingedToposModules.RingedToposHom X Y)

/-- The left unitor `O ⊗ F ⟶ F`. -/
def leftUnitorHom (F : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor Y.O).obj (𝟙_ (_root_.SheafOfModules.{w'}
        (Tensor.ringSheaf Y.O)))).obj F ⟶ F :=
  (λ_ F).hom

/-- The adjunction of extension and restriction of scalars along `f♯`. -/
abbrev structureAdjunction :=
  f.extendRestrictScalarsFSharpAdjunction

/-- The scalar action `O × F ⟶ F`. -/
def unitSMulHom (F : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) :
    Sheaf.moduleSheaf (Tensor.ringSheaf Y.O)
          (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))) ⨯
        Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) F ⟶
      Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) F :=
  Sheaf.moduleSMulHom (Tensor.ringSheaf Y.O) F

/-- A morphism `h` from `f^*(F ⊗ G)` is `pullbackTensorComparison` followed by `k`, if both have the
same pairing. -/
theorem eq_comparison_comp {F G : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)}
    {N : _root_.SheafOfModules.{w} (Tensor.ringSheaf X.O)}
    (h : f.pullbackModules.obj (F ⊗ G) ⟶ N)
    (k : f.pullbackModules.obj F ⊗ f.pullbackModules.obj G ⟶ N)
    (hk : DCAG.SheafOfModules.pullbackTensorHomEquiv f F G N h = k) :
    h = pullbackTensorComparison f F G ≫ k :=
  ((Equiv.eq_symm_apply (DCAG.SheafOfModules.pullbackTensorHomEquiv f F G N)).2 hk).trans
    (DCAG.Sheaves.DerivedPullback.pullbackTensorComparisonHom_comp f F G k).symm

open DCAG.SheafOfModules in
/-- The bijection `pullbackTensorHomEquiv` as a composition of six bijections. -/
theorem chain_apply (F G : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))
    (N : _root_.SheafOfModules.{w} (Tensor.ringSheaf X.O))
    (h : f.pullbackModules.obj (F ⊗ G) ⟶ N) :
    pullbackTensorHomEquiv f F G N h =
      pullbackTensorStep6 f F G N (pullbackTensorStep5 f F G N (pullbackTensorStep4 f F G N
        (pullbackTensorStep3 f F G N (pullbackTensorStep2 f F G N
          (pullbackTensorStep1 f F G N h))))) :=
  rfl

open DCAG.SheafOfModules in
/-- The left unitality follows from an equality of pairings over `f⁻¹ O_D`. -/
theorem leftUnitality_of_pairing (F : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))
    (hP : pullbackTensorStep3 f (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))) F
          (f.pullbackModules.obj F)
          (pullbackTensorStep2 f (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))) F
            (f.pullbackModules.obj F)
            (pullbackTensorStep1 f (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))) F
              (f.pullbackModules.obj F) (f.pullbackModules.map (leftUnitorHom F)))) =
        (pullbackTensorStep4 f (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))) F
            (f.pullbackModules.obj F)).symm
          ((pullbackTensorStep5 f (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))) F
              (f.pullbackModules.obj F)).symm
            ((pullbackTensorStep6 f (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))) F
                (f.pullbackModules.obj F)).symm
              (((pullbackUnitComparison f).hom ▷ f.pullbackModules.obj F) ≫
                (λ_ (f.pullbackModules.obj F)).hom)))) :
    f.pullbackModules.map (λ_ F).hom =
      pullbackTensorComparison f (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))) F ≫
        ((pullbackUnitComparison f).hom ▷ f.pullbackModules.obj F) ≫
          (λ_ (f.pullbackModules.obj F)).hom :=
  eq_comparison_comp f _ _ ((chain_apply f _ F _ _).trans
    ((congrArg (pullbackTensorStep6 f _ F _)
      ((congrArg (pullbackTensorStep5 f _ F _)
        ((congrArg (pullbackTensorStep4 f _ F _) hP).trans
          (Equiv.apply_symm_apply _ _))).trans
        (Equiv.apply_symm_apply _ _))).trans (Equiv.apply_symm_apply _ _)))

open DCAG.SheafOfModules in
/-- The adjoint of `f^*(λ_F)` is `λ_F` followed by the unit. -/
theorem homEquiv_leftUnitor (F : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) :
    pullbackTensorStep1 f (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))) F
        (f.pullbackModules.obj F) (f.pullbackModules.map (leftUnitorHom F)) =
      leftUnitorHom F ≫ (pullbackAdjPushforwardModules f).unit.app F :=
  ((pullbackAdjPushforwardModules f).homEquiv_unit _ _ _).trans
    ((pullbackAdjPushforwardModules f).unit.naturality (leftUnitorHom F)).symm

omit [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
open DCAG.SheafOfModules in
/-- The pairing of a morphism from `F ⊗ G` on sections. -/
theorem pairingApp_tensorHom (F G : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))
    (N : _root_.SheafOfModules.{w} (Tensor.ringSheaf X.O))
    (t : ((DCAG.SheafOfModules.Tensor.sheafTensor Y.O).obj F).obj G ⟶
      (pushforwardModules f).obj N)
    (U : Y.Cᵒᵖ) (a : F.val.obj U) (b : G.val.obj U) :
    pairingApp (Tensor.ringSheaf Y.O) (pullbackTensorStep2 f F G N t).1 U a b =
      t.val.app U
        (((Tensor.sheafificationForgetAdjunction Y.O).unit.app (F.val ⊗ G.val)).app U
          (a ⊗ₜ[(Y.O.obj ⋙ forget₂ CommRingCat.{w'} RingCat.{w'}).obj U] b)) :=
  pairingApp_bilinearEquivTensorSheafHom_symm (hA := (Tensor.ringSheaf Y.O).property) t U a b

omit [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
open DCAG.SheafOfModules in
/-- The pairing of the left unitor is the scalar action. -/
theorem pairing_leftUnitor (F : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))
    (N : _root_.SheafOfModules.{w} (Tensor.ringSheaf X.O))
    (m : F ⟶ (pushforwardModules f).obj N) :
    (pullbackTensorStep2 f (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))) F N
        (leftUnitorHom F ≫ m)).1 =
      unitSMulHom F ≫ (Sheaf.moduleSheafFunctor (Tensor.ringSheaf Y.O)).map m :=
  pairing_ext (Tensor.ringSheaf Y.O) fun U r a ↦
    (pairingApp_tensorHom f _ F N (leftUnitorHom F ≫ m) U r a).trans
      ((congrArg (fun z ↦ m.val.app U z)
          (DCAG.SheafOfModules.leftUnitor_hom_val_app_tmul Y.O.obj _ F U r a)).trans
        (sectionsFunctor_map_moduleSMulHom_comp
          ((Sheaf.moduleSheafFunctor (Tensor.ringSheaf Y.O)).map m) U r a).symm)

omit [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The inverse image of the scalar action is that of the inverse image. -/
theorem invImage_moduleSMulHom (F : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) :
    (PreservesLimitPair.iso f.toToposHom.inverseImage
          (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O)
            (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))))
          (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) F)).inv ≫
        f.toToposHom.inverseImage.map (unitSMulHom F) =
      Sheaf.moduleSMulHom (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
        ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F) :=
  (congrArg (fun z ↦ (PreservesLimitPair.iso f.toToposHom.inverseImage
        (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O)
          (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))))
        (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) F)).inv ≫ z)
      (DCAG.Sheaves.ToposPullback.moduleSMul_map_aux' X.J f.toToposHom.inverseImage
        (Tensor.ringSheaf Y.O) F)).trans
    (Iso.inv_hom_id_assoc _ _)

omit [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}] in
/-- The unit of `f⁻¹ ⊣ f_*` for modules is that for sheaves of sets. -/
theorem moduleSheafFunctor_map_invImageUnit
    (F : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) :
    (Sheaf.moduleSheafFunctor (Tensor.ringSheaf Y.O)).map
        ((inverseImageAdjDirectImageModules f.toToposHom (Tensor.ringSheaf Y.O)).unit.app F) =
      f.toToposHom.adj.unit.app (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) F) :=
  (moduleSheafFunctor_map_toposModulesHomEquiv f.toToposHom (Tensor.ringSheaf Y.O)
      (𝟙 ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F))).trans
    ((congrArg (f.toToposHom.adj.homEquiv _ _)
        ((Sheaf.moduleSheafFunctor
          (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))).map_id _)).trans
      (f.toToposHom.adj.homEquiv_id _))

omit [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}] in
/-- The unit of `f^* ⊣ f_*` on the sheaves of sets. -/
theorem moduleSheafFunctor_map_pullbackUnit
    (F : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) :
    (Sheaf.moduleSheafFunctor (Tensor.ringSheaf Y.O)).map
        ((pullbackAdjPushforwardModules f).unit.app F) =
      f.toToposHom.adj.unit.app (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) F) ≫
        f.toToposHom.pushforward.map
          ((Sheaf.moduleSheafFunctor
              (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))).map
            ((structureAdjunction f).unit.app
              ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F))) :=
  (congrArg (Sheaf.moduleSheafFunctor (Tensor.ringSheaf Y.O)).map
        (Adjunction.comp_unit_app
          (inverseImageAdjDirectImageModules f.toToposHom (Tensor.ringSheaf Y.O))
          (structureAdjunction f) F)).trans
    (((Sheaf.moduleSheafFunctor (Tensor.ringSheaf Y.O)).map_comp _ _).trans
      (congrArg₂ (fun p q ↦ p ≫ q) (moduleSheafFunctor_map_invImageUnit f F)
        (moduleSheafFunctor_map_directImageModules_map f.toToposHom (Tensor.ringSheaf Y.O) _)))

/-- Another bracketing of a composition of four morphisms. -/
lemma reassoc₄ {E : Type*} [Category E] {A B D G H : E}
    (a : A ⟶ B) (b : B ⟶ D) (c : D ⟶ G) (d : G ⟶ H) :
    a ≫ (b ≫ c) ≫ d = (a ≫ b) ≫ c ≫ d :=
  (congrArg (fun z ↦ a ≫ z) (Category.assoc b c d)).trans (Category.assoc a b (c ≫ d)).symm

/-- The adjoint of the adjoint of `y` is `y`. -/
lemma adj_unit_counit_cancel {E : Type*} [Category E] {D : Type*} [Category D]
    {L : D ⥤ E} {R : E ⥤ D} (adj : L ⊣ R) {A : D} {B : E} (y : L.obj A ⟶ B) :
    L.map (adj.unit.app A ≫ R.map y) ≫ adj.counit.app B = y :=
  (congrArg (fun z ↦ L.map z ≫ adj.counit.app B) (adj.homEquiv_unit A B y).symm).trans
    ((adj.homEquiv_counit A B (adj.homEquiv A B y)).symm.trans
      ((adj.homEquiv A B).symm_apply_apply y))

omit [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}] in
/-- The inverse image of the unit of `f^* ⊣ f_*`, followed by the counit of topoi, is the unit of
extension of scalars. -/
theorem invImage_pullbackUnit_comp_counit
    (F : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) :
    f.toToposHom.inverseImage.map
          ((Sheaf.moduleSheafFunctor (Tensor.ringSheaf Y.O)).map
            ((pullbackAdjPushforwardModules f).unit.app F)) ≫
        f.toToposHom.adj.counit.app
          (Sheaf.moduleSheaf (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
            ((SheafOfModules.restrictScalars f.fSharpInverseImage).obj
              (f.pullbackModules.obj F))) =
      (Sheaf.moduleSheafFunctor
          (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))).map
        ((structureAdjunction f).unit.app
          ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F)) :=
  (congrArg (fun z ↦ f.toToposHom.inverseImage.map z ≫
        f.toToposHom.adj.counit.app
          (Sheaf.moduleSheaf (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
            ((SheafOfModules.restrictScalars f.fSharpInverseImage).obj
              (f.pullbackModules.obj F))))
      (moduleSheafFunctor_map_pullbackUnit f F)).trans
    (adj_unit_counit_cancel f.toToposHom.adj _)

open DCAG.SheafOfModules in
/-- The pairing of `f^*(λ_F)` is the scalar action of `f⁻¹ O_D`, followed by the unit of extension
of scalars. -/
theorem toPairing_leftUnitor (F : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) :
    (pullbackTensorStep3 f (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))) F
          (f.pullbackModules.obj F)
          (pullbackTensorStep2 f (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))) F
            (f.pullbackModules.obj F)
            (pullbackTensorStep1 f (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))) F
              (f.pullbackModules.obj F) (f.pullbackModules.map (leftUnitorHom F))))).1 =
      Sheaf.moduleSMulHom (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
          ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F) ≫
        (Sheaf.moduleSheafFunctor
            (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))).map
          ((structureAdjunction f).unit.app
            ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F)) := by
  refine Eq.trans (congrArg (fun z ↦ (pullbackTensorStep3 f
      (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))) F (f.pullbackModules.obj F)
      (pullbackTensorStep2 f (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))) F
        (f.pullbackModules.obj F) z)).1) (homEquiv_leftUnitor f F)) ?_
  refine Eq.trans (inverseImageBilinearEquiv_symm_apply_coe_eq_comp_counit f.toToposHom
    (Tensor.ringSheaf Y.O) (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))) F _ _) ?_
  refine Eq.trans (congrArg (fun m ↦ (PreservesLimitPair.iso f.toToposHom.inverseImage
        (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O)
          (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))))
        (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) F)).inv ≫
      f.toToposHom.inverseImage.map m ≫ f.toToposHom.adj.counit.app _)
    (pairing_leftUnitor f F (f.pullbackModules.obj F)
      ((pullbackAdjPushforwardModules f).unit.app F))) ?_
  refine Eq.trans (congrArg (fun z ↦ (PreservesLimitPair.iso f.toToposHom.inverseImage
        (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O)
          (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))))
        (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) F)).inv ≫ z ≫
      f.toToposHom.adj.counit.app
        (Sheaf.moduleSheaf (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
          ((SheafOfModules.restrictScalars f.fSharpInverseImage).obj
            (f.pullbackModules.obj F))))
    (f.toToposHom.inverseImage.map_comp (unitSMulHom F)
      ((Sheaf.moduleSheafFunctor (Tensor.ringSheaf Y.O)).map
        ((pullbackAdjPushforwardModules f).unit.app F)))) ?_
  exact (reassoc₄ _ _ _ _).trans
    (congrArg₂ (fun p q ↦ p ≫ q) (invImage_moduleSMulHom f F)
      (invImage_pullbackUnit_comp_counit f F))

open DCAG.SheafOfModules in
/-- The left unitality follows from one equality of morphisms of sheaves of sets. -/
theorem leftUnitality_of_residual (F : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))
    (h : Sheaf.moduleSMulHom (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
            ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F) ≫
          (Sheaf.moduleSheafFunctor
              (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))).map
            ((structureAdjunction f).unit.app
              ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F)) =
        ((pullbackTensorStep4 f (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))) F
              (f.pullbackModules.obj F)).symm
            ((pullbackTensorStep5 f (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))) F
                (f.pullbackModules.obj F)).symm
              ((pullbackTensorStep6 f (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))) F
                  (f.pullbackModules.obj F)).symm
                (((pullbackUnitComparison f).hom ▷ f.pullbackModules.obj F) ≫
                  (λ_ (f.pullbackModules.obj F)).hom)))).1) :
    f.pullbackModules.map (λ_ F).hom =
      pullbackTensorComparison f (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))) F ≫
        ((pullbackUnitComparison f).hom ▷ f.pullbackModules.obj F) ≫
          (λ_ (f.pullbackModules.obj F)).hom :=
  leftUnitality_of_pairing f F (Subtype.ext ((toPairing_leftUnitor f F).trans h))

/-! ### Step 6 of the chain on a local pure tensor -/

section BaseChange

open DCAG.PresheafOfModules.ChangeOfRings

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  {A₁ A₂ : Cᵒᵖ ⥤ CommRingCat.{w}} (θ : A₁ ⟶ A₂)
  (h₁ : Presheaf.IsSheaf J (ringPresheaf A₁)) (h₂ : Presheaf.IsSheaf J (ringPresheaf A₂))

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- The unit of sheafification is natural, on sections. -/
theorem sheafificationUnit_naturality_app
    {P Q : PresheafOfModules.{w} (ringPresheaf A₂)} (φ : P ⟶ Q) (U : Cᵒᵖ) (y : P.obj U) :
    ((PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _)).map φ).val.app U
        (((PresheafOfModules.sheafificationAdjunction
            (R := commRingSheaf J A₂ h₂) (𝟙 _)).unit.app P).app U y) =
      ((PresheafOfModules.sheafificationAdjunction
          (R := commRingSheaf J A₂ h₂) (𝟙 _)).unit.app Q).app U (φ.app U y) :=
  congrArg (fun m ↦ m.app U y)
    ((PresheafOfModules.sheafificationAdjunction
      (R := commRingSheaf J A₂ h₂) (𝟙 _)).unit.naturality φ).symm

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- `extendScalarsTensorIso` takes the image of `a ⊗ b` to the tensor product of the images. -/
theorem extendScalarsTensorIso_hom_val_app_unit_tmul
    (L₁ L₂ : _root_.SheafOfModules.{w} (commRingSheaf J A₁ h₁)) (U : Cᵒᵖ)
    (a : L₁.val.obj U) (b : L₂.val.obj U) :
    (extendScalarsTensorIso θ h₁ h₂ L₁ L₂).hom.val.app U
        (((extendRestrictScalarsAdjunction J θ h₁ h₂).unit.app
            ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨A₁, Presheaf.isSheaf_of_isSheaf_comp _ A₁
        (forget₂ CommRingCat RingCat) h₁⟩).obj L₁).obj L₂))).val.app U
          (((Tensor.sheafificationForgetAdjunction
              ⟨A₁, Presheaf.isSheaf_of_isSheaf_comp _ A₁ (forget₂ CommRingCat RingCat) h₁⟩).unit.app
                (L₁.val ⊗ L₂.val)).app U
            (a ⊗ₜ[(A₁ ⋙ forget₂ CommRingCat.{w} RingCat.{w}).obj U] b))) =
      ((Tensor.sheafificationForgetAdjunction
          ⟨A₂, Presheaf.isSheaf_of_isSheaf_comp _ A₂ (forget₂ CommRingCat RingCat) h₂⟩).unit.app
          (((extendScalars J θ h₁ h₂).obj L₁).val ⊗
            ((extendScalars J θ h₁ h₂).obj L₂).val)).app U
        (((extendRestrictScalarsAdjunction J θ h₁ h₂).unit.app L₁).val.app U a ⊗ₜ
          ((extendRestrictScalarsAdjunction J θ h₁ h₂).unit.app L₂).val.app U b) := by
  have := DCAG.hasSheafCompose_forget₂_commRingCat.{w, v, u} J
  exact DCAG.Sheaves.RingedToposModules.extendScalarsTensorIso_hom_val_app_unit_tmul
    θ h₁ h₂ L₁ L₂ U a b

end BaseChange

/-! ### The residual -/

section Residual

open DCAG.PresheafOfModules.ChangeOfRings

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  (f : DCAG.Sheaves.RingedToposModules.RingedToposHom X Y)

omit [X.J.HasSheafCompose (forget RingCat.{w})] [X.J.HasSheafCompose (forget AddCommGrpCat.{w})] in
/-- `a ⊗ B` takes `x ⊗ y` to `a(x) ⊗ y`. -/
theorem whiskerRight_val_app_toSheafify
    {A A' B : _root_.SheafOfModules.{w} (Tensor.ringSheaf X.O)} (a : A ⟶ A') (U : X.Cᵒᵖ)
    (x : A.val.obj U) (y : B.val.obj U) :
    (a ▷ B).val.app U
        (((Tensor.sheafificationForgetAdjunction X.O).unit.app (A.val ⊗ B.val)).app U (x ⊗ₜ y)) =
      ((Tensor.sheafificationForgetAdjunction X.O).unit.app (A'.val ⊗ B.val)).app U
        (a.val.app U x ⊗ₜ y) :=
  (congrArg (fun m : A ⊗ B ⟶ A' ⊗ B ↦ m.val.app U
        (((Tensor.sheafificationForgetAdjunction X.O).unit.app (A.val ⊗ B.val)).app U (x ⊗ₜ y)))
      (DCAG.SheafOfModules.whiskerRight_eq_sheafify_map X.O.obj
        (Tensor.ringSheaf X.O).property a B)).trans
    (PresheafOfModules.hom_congr_apply
      ((Tensor.sheafificationForgetAdjunction X.O).unit.naturality (a.val ▷ B.val)).symm U (x ⊗ₜ y))

/-- The isomorphism `f^* O_D ≅ O_C` is `f♯` on the images of sections. -/
theorem pullbackUnitComparison_val_app_unit (U : X.Cᵒᵖ)
    (a : ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj
      (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)))).val.obj U) :
    (pullbackUnitComparison f).hom.val.app U
        (((structureAdjunction f).unit.app
          ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj
            (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))))).val.app U a) =
      (Sheaf.sectionsFunctor X.J U).map
        ((sheafCompose X.J (forget RingCat.{w})).map f.fSharpInverseImage) a :=
  congrArg (fun m ↦ (Sheaf.sectionsFunctor X.J U).map m a)
    ((congrArg (Sheaf.moduleSheafFunctor
          (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))).map
        ((structureAdjunction f).homEquiv_unit _ _ (pullbackUnitComparison f).hom).symm).trans
      (moduleSheafFunctor_map_fSharpAdjunction_homEquiv_pullbackModulesObjUnitIso_inv f))

omit [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})] [HasWeakSheafify Y.J AddCommGrpCat.{w'}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}] in
/-- The unit of extension of scalars is semilinear over `f♯`. -/
theorem structureAdjunction_unit_sections_smul
    (L : _root_.SheafOfModules.{w}
      (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))) (U : X.Cᵒᵖ)
    (r : (Sheaf.sectionsFunctor X.J U).obj (Sheaf.ringSheaf
      (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))))
    (b : (Sheaf.sectionsFunctor X.J U).obj (Sheaf.moduleSheaf
      (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O)) L)) :
    (Sheaf.sectionsFunctor X.J U).map
        ((Sheaf.moduleSheafFunctor
          (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))).map
          ((structureAdjunction f).unit.app L)) (r • b) =
      Sheaf.moduleSMulObj (Tensor.ringSheaf X.O) ((extendScalarsFSharp f).obj L)
        (Sheaf.sectionsFunctor X.J U)
        ((Sheaf.sectionsFunctor X.J U).map
          ((sheafCompose X.J (forget RingCat.{w})).map f.fSharpInverseImage) r)
        ((Sheaf.sectionsFunctor X.J U).map
          ((Sheaf.moduleSheafFunctor
            (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))).map
            ((structureAdjunction f).unit.app L)) b) :=
  ((moduleSMulHom_comp_iff _).mp
        (moduleSMulHom_comp_moduleSheafFunctor_map ((structureAdjunction f).unit.app L))
        U r b).trans
    ((Sheaf.sectionsFunctor_map_moduleSMulHom _ _ U r _).symm.trans
      (moduleSMulObj_restrictScalars
        (commRingSheafMap X.J (fSharpCommRing f)
          (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O)).property
          (Tensor.ringSheaf X.O).property)
        ((extendScalarsFSharp f).obj L) (Sheaf.sectionsFunctor X.J U) r _))

/-- The pairing of the left unitor of `f^* F` takes `(a, b)` to `f♯(a) • (1 ⊗ b)`. -/
theorem ofPairing_leftUnitor_pairingApp (F : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))
    (U : X.Cᵒᵖ)
    (a : (Sheaf.sectionsFunctor X.J U).obj (Sheaf.moduleSheaf
      (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
      ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj
        (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))))))
    (b : (Sheaf.sectionsFunctor X.J U).obj (Sheaf.moduleSheaf
      (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
      ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F))) :
    pairingApp (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
        ((pullbackTensorStep4 f (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))) F
              (f.pullbackModules.obj F)).symm
            ((pullbackTensorStep5 f (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))) F
                (f.pullbackModules.obj F)).symm
              ((pullbackTensorStep6 f
                  (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))) F
                  (f.pullbackModules.obj F)).symm
                (((pullbackUnitComparison f).hom ▷ f.pullbackModules.obj F) ≫
                  (λ_ (f.pullbackModules.obj F)).hom)))).1 U a b =
      Sheaf.moduleSMulObj (Tensor.ringSheaf X.O) (f.pullbackModules.obj F)
        (Sheaf.sectionsFunctor X.J U)
        ((Sheaf.sectionsFunctor X.J U).map
          ((sheafCompose X.J (forget RingCat.{w})).map f.fSharpInverseImage) a)
        (((structureAdjunction f).unit.app
          ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F)).val.app U b) :=
  (pairingApp_bilinearEquivTensorSheafHom_symm
        (hA := isSheaf_inverseImageStructureCommRing f) _ U a b).trans
    ((congrArg (fun m : inverseImageTensorSheaf f
            ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj
              (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))))
            ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F) ⟶
          (_root_.SheafOfModules.restrictScalars f.fSharpInverseImage).obj
            (f.pullbackModules.obj F) ↦ m.val.app U _)
          ((structureAdjunction f).homEquiv_unit _ _ _)).trans
      ((congrArg (fun z ↦ (((pullbackUnitComparison f).hom ▷ f.pullbackModules.obj F) ≫
              (λ_ (f.pullbackModules.obj F)).hom).val.app U z)
          (extendScalarsTensorIso_hom_val_app_unit_tmul (fSharpCommRing f)
            (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O)).property
            (Tensor.ringSheaf X.O).property
            ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj
              (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))))
            ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F) U a b)).trans
        ((congrArg (fun z ↦ (λ_ (f.pullbackModules.obj F)).hom.val.app U z)
              (whiskerRight_val_app_toSheafify (pullbackUnitComparison f).hom U _ _)).trans
          ((DCAG.SheafOfModules.leftUnitor_hom_val_app_tmul X.O.obj _
                (f.pullbackModules.obj F) U _ _).trans
            ((Sheaf.sectionsFunctor_map_moduleSMulHom (Tensor.ringSheaf X.O)
                  (f.pullbackModules.obj F) U _ _).symm.trans
              (congrArg (fun ρ ↦ Sheaf.moduleSMulObj (Tensor.ringSheaf X.O)
                  (f.pullbackModules.obj F) (Sheaf.sectionsFunctor X.J U) ρ _)
                (pullbackUnitComparison_val_app_unit f U a)))))))

/-- The pairing of `f^*(λ_F)` takes `(a, b)` to `f♯(a) • (1 ⊗ b)`. -/
theorem toPairing_leftUnitor_pairingApp (F : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))
    (U : X.Cᵒᵖ)
    (a : (Sheaf.sectionsFunctor X.J U).obj (Sheaf.moduleSheaf
      (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
      ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj
        (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))))))
    (b : (Sheaf.sectionsFunctor X.J U).obj (Sheaf.moduleSheaf
      (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
      ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F))) :
    pairingApp (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
        (Sheaf.moduleSMulHom (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
            ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F) ≫
          (Sheaf.moduleSheafFunctor
              (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))).map
            ((structureAdjunction f).unit.app
              ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F))) U a b =
      Sheaf.moduleSMulObj (Tensor.ringSheaf X.O) (f.pullbackModules.obj F)
        (Sheaf.sectionsFunctor X.J U)
        ((Sheaf.sectionsFunctor X.J U).map
          ((sheafCompose X.J (forget RingCat.{w})).map f.fSharpInverseImage) a)
        (((structureAdjunction f).unit.app
          ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F)).val.app U b) :=
  ((Sheaf.sectionsFunctor X.J U).map_comp_apply
        (Sheaf.moduleSMulHom (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
          ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F))
        ((Sheaf.moduleSheafFunctor
            (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))).map
          ((structureAdjunction f).unit.app
            ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F))) _).trans
    ((congrArg (fun z ↦ (Sheaf.sectionsFunctor X.J U).map
          ((Sheaf.moduleSheafFunctor
              (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))).map
            ((structureAdjunction f).unit.app
              ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F))) z)
        (Sheaf.sectionsFunctor_map_moduleSMulHom
          (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
          ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F) U a b)).trans
      (structureAdjunction_unit_sections_smul f
        ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F) U a b))

/-- The two pairings agree. -/
theorem residual_leftUnitality (F : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) :
    Sheaf.moduleSMulHom (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
          ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F) ≫
        (Sheaf.moduleSheafFunctor
            (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))).map
          ((structureAdjunction f).unit.app
            ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F)) =
      ((pullbackTensorStep4 f (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))) F
            (f.pullbackModules.obj F)).symm
          ((pullbackTensorStep5 f (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))) F
              (f.pullbackModules.obj F)).symm
            ((pullbackTensorStep6 f (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))) F
                (f.pullbackModules.obj F)).symm
              (((pullbackUnitComparison f).hom ▷ f.pullbackModules.obj F) ≫
                (λ_ (f.pullbackModules.obj F)).hom)))).1 :=
  pairing_ext (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
    fun U a b ↦ (toPairing_leftUnitor_pairingApp f F U a b).trans
      (ofPairing_leftUnitor_pairingApp f F U a b).symm

/-- The isomorphism `f^*(F ⊗ G) ≅ f^* F ⊗ f^* G` respects the left unitors. -/
theorem leftUnitality (F : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) :
    f.pullbackModules.map (λ_ F).hom =
      pullbackTensorComparison f (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))) F ≫
        ((pullbackUnitComparison f).hom ▷ f.pullbackModules.obj F) ≫
          (λ_ (f.pullbackModules.obj F)).hom :=
  leftUnitality_of_residual f F (residual_leftUnitality f F)

end Residual

end DCAG.SheafOfModules.RingedToposPullback
