/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposPullbackRightUnitality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedPushforward.AdditivityOfDirectAndInverseImage
public import Preliminaries.ModulesOnSites.Sheaf.PowerPresentationSequences
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackLeftUnitality
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
import Preliminaries.ModulesOnSites.Sheaf.BilinearValueFormulas
import Preliminaries.ModulesOnSites.Sheaf.TensorAssociatorSections

/-!
# Pullback along a morphism of ringed topoi respects the right unitors

## References

* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry CategoryTheory.Sheaf
open scoped TensorProduct
open AlgebraicGeometry.SheafOfModules DCAG.Sheaves.RingedToposModules
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

universe w w' v u v' u' v₁ u₁

attribute [local instance] DCAG.SheafOfModules.Strict.monoidalUnderlyingRingSheaf

namespace DCAG.SheafOfModules.RingedToposPullback

section Abstract

variable {C₁ : Type*} [Category C₁] {C₂ : Type*} [Category C₂]
  [Limits.HasFiniteProducts C₁] [Limits.HasFiniteProducts C₂]

omit [Limits.HasFiniteProducts C₁] in
/-- A functor that preserves products respects the exchange of factors. -/
lemma prodComparison_comp_lift_swap (Φ : C₂ ⥤ C₁) [Limits.PreservesFiniteProducts Φ]
    (A B : C₂) :
    Limits.prodComparison Φ A B ≫ Limits.prod.lift Limits.prod.snd Limits.prod.fst =
      Φ.map (Limits.prod.lift Limits.prod.snd Limits.prod.fst) ≫
        Limits.prodComparison Φ B A := by
  refine Limits.prod.hom_ext ?_ ?_ <;> simp [← Functor.map_comp]

variable {C₃ : Type u₁} [Category.{v₁} C₃] {J₃ : GrothendieckTopology C₃}
  [J₃.HasSheafCompose (forget RingCat.{w})] [J₃.HasSheafCompose (forget AddCommGrpCat.{w})]

/-- The scalar action `G × R ⟶ G`, `(a, r) ↦ r • a`. -/
def flipSMul (R : Sheaf J₃ RingCat.{w}) (G : _root_.SheafOfModules.{w} R) :
    Sheaf.moduleSheaf R G ⨯ Sheaf.moduleSheaf R (_root_.SheafOfModules.unit R) ⟶
      Sheaf.moduleSheaf R G :=
  Limits.prod.lift Limits.prod.snd Limits.prod.fst ≫ Sheaf.moduleSMulHom R G

/-- `flipSMul` takes `(a, r)` to `r • a`. -/
lemma pairingApp_flipSMul (R : Sheaf J₃ RingCat.{w})
    (G : _root_.SheafOfModules.{w} R) (U : C₃ᵒᵖ)
    (a : (Sheaf.sectionsFunctor J₃ U).obj (Sheaf.moduleSheaf R G))
    (b : (Sheaf.sectionsFunctor J₃ U).obj R.ringSheaf) :
    DCAG.SheafOfModules.pairingApp R (flipSMul R G) U a b = b • a := by
  have hinner : (Sheaf.sectionsFunctor J₃ U).map
        (Limits.prod.lift (Limits.prod.snd (X := Sheaf.moduleSheaf R G) (Y := R.ringSheaf))
          Limits.prod.fst)
        (Functor.prodObjMk (P := Sheaf.sectionsFunctor J₃ U)
          (A := Sheaf.moduleSheaf R G) (B := R.ringSheaf) a b) =
      Functor.prodObjMk (P := Sheaf.sectionsFunctor J₃ U)
        (A := R.ringSheaf) (B := Sheaf.moduleSheaf R G) b a := by
    rw [Functor.map_lift_apply, Functor.map_fst_prodObjMk, Functor.map_snd_prodObjMk]
  exact (((Sheaf.sectionsFunctor J₃ U).map_comp_apply
      (Limits.prod.lift (Limits.prod.snd (X := Sheaf.moduleSheaf R G) (Y := R.ringSheaf))
        Limits.prod.fst) (Sheaf.moduleSMulHom R G)
      (Functor.prodObjMk (P := Sheaf.sectionsFunctor J₃ U)
        (A := Sheaf.moduleSheaf R G) (B := R.ringSheaf) a b)).trans
    ((congrArg (fun x ↦ (Sheaf.sectionsFunctor J₃ U).map (Sheaf.moduleSMulHom R G) x) hinner).trans
      (Sheaf.sectionsFunctor_map_moduleSMulHom R G U b a)))

end Abstract

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  (f : DCAG.Sheaves.RingedToposModules.RingedToposHom X Y)

/-- The right unitor `F ⊗ O ⟶ F`. -/
def rightUnitorHom (F : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor Y.O).obj F).obj (𝟙_ (_root_.SheafOfModules.{w'}
        (Tensor.ringSheaf Y.O))) ⟶ F :=
  (ρ_ F).hom

/-- The scalar action `F × O_D ⟶ F`. -/
def smulUnitHom (F : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) :
    Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) F ⨯
        Sheaf.moduleSheaf (Tensor.ringSheaf Y.O)
          (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))) ⟶
      Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) F :=
  flipSMul (Tensor.ringSheaf Y.O) F

/-- The scalar action `f⁻¹ F × f⁻¹ O_D ⟶ f⁻¹ F`. -/
def smulUnitHomInvImage (F : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) :
    Sheaf.moduleSheaf (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
          ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F) ⨯
        Sheaf.moduleSheaf (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
          ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj
            (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)))) ⟶
      Sheaf.moduleSheaf (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
        ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F) :=
  flipSMul (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
    ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F)

/-- `smulUnitHom` takes `(a, r)` to `r • a`. -/
theorem pairingApp_smulUnitHom (F : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))
    (U : Y.Cᵒᵖ)
    (a : (Sheaf.sectionsFunctor Y.J U).obj (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) F))
    (r : (Sheaf.sectionsFunctor Y.J U).obj (Tensor.ringSheaf Y.O).ringSheaf) :
    DCAG.SheafOfModules.pairingApp (Tensor.ringSheaf Y.O) (smulUnitHom F) U a r = r • a :=
  pairingApp_flipSMul (Tensor.ringSheaf Y.O) F U a r

open DCAG.SheafOfModules in
/-- The right unitality follows from an equality of pairings over `f⁻¹ O_D`. -/
theorem rightUnitality_of_pairing (F : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))
    (hP : pullbackTensorStep3 f F (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)))
          (f.pullbackModules.obj F)
          (pullbackTensorStep2 f F (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)))
            (f.pullbackModules.obj F)
            (pullbackTensorStep1 f F (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)))
              (f.pullbackModules.obj F) (f.pullbackModules.map (rightUnitorHom F)))) =
        (pullbackTensorStep4 f F (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)))
            (f.pullbackModules.obj F)).symm
          ((pullbackTensorStep5 f F (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)))
              (f.pullbackModules.obj F)).symm
            ((pullbackTensorStep6 f F (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)))
                (f.pullbackModules.obj F)).symm
              ((f.pullbackModules.obj F ◁ (pullbackUnitComparison f).hom) ≫
                (ρ_ (f.pullbackModules.obj F)).hom)))) :
    f.pullbackModules.map (ρ_ F).hom =
      pullbackTensorComparison f F (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))) ≫
        (f.pullbackModules.obj F ◁ (pullbackUnitComparison f).hom) ≫
          (ρ_ (f.pullbackModules.obj F)).hom :=
  eq_comparison_comp f _ _
    ((chain_apply f F (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)))
        (f.pullbackModules.obj F) (f.pullbackModules.map (rightUnitorHom F))).trans
      (by rw [hP]; simp only [Equiv.apply_symm_apply]))

open DCAG.SheafOfModules in
/-- The adjoint of `f^*(ρ_F)` is `ρ_F` followed by the unit. -/
theorem homEquiv_rightUnitor (F : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) :
    pullbackTensorStep1 f F (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)))
        (f.pullbackModules.obj F) (f.pullbackModules.map (rightUnitorHom F)) =
      rightUnitorHom F ≫ (pullbackAdjPushforwardModules f).unit.app F :=
  ((pullbackAdjPushforwardModules f).homEquiv_unit _ _ _).trans
    ((pullbackAdjPushforwardModules f).unit.naturality (rightUnitorHom F)).symm

omit [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
open DCAG.SheafOfModules in
/-- The pairing of the right unitor is the scalar action. -/
theorem pairing_rightUnitor (F : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))
    (N : _root_.SheafOfModules.{w} (Tensor.ringSheaf X.O))
    (m : F ⟶ (pushforwardModules f).obj N) :
    (pullbackTensorStep2 f F (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))) N
        (rightUnitorHom F ≫ m)).1 =
      smulUnitHom F ≫ (Sheaf.moduleSheafFunctor (Tensor.ringSheaf Y.O)).map m :=
  pairing_ext (Tensor.ringSheaf Y.O) fun U a r ↦
    (pairingApp_tensorHom f F _ N (rightUnitorHom F ≫ m) U a r).trans
      ((SheafOfModules.comp_val_app_apply _ _ _ _).trans
        ((congrArg (fun z ↦ m.val.app U z)
            (DCAG.SheafOfModules.rightUnitor_hom_val_app_tmul Y.O.obj _ F U a r)).trans
          ((congrArg (fun z ↦ (Sheaf.sectionsFunctor Y.J U).map
                ((Sheaf.moduleSheafFunctor (Tensor.ringSheaf Y.O)).map m) z)
              (pairingApp_smulUnitHom F U a r)).symm.trans
            (pairingApp_comp (smulUnitHom F) m U a r).symm)))

omit [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The inverse image of the scalar action is that of the inverse image. -/
theorem invImage_smulUnitHom (F : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) :
    (PreservesLimitPair.iso f.toToposHom.inverseImage
          (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) F)
          (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O)
            (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))))).inv ≫
        f.toToposHom.inverseImage.map (smulUnitHom F) =
      smulUnitHomInvImage f F := by
  have hswap : Limits.prodComparison f.toToposHom.inverseImage
          (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) F)
          (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O)
            (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)))) ≫
        smulUnitHomInvImage f F =
      f.toToposHom.inverseImage.map (smulUnitHom F) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun m ↦ m ≫ Sheaf.moduleSMulHom
            (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
            ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F))
          (prodComparison_comp_lift_swap f.toToposHom.inverseImage
            (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) F)
            (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O)
              (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)))))).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (fun m ↦ f.toToposHom.inverseImage.map
                (Limits.prod.lift (Limits.prod.snd
                  (X := Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) F)
                  (Y := Sheaf.moduleSheaf (Tensor.ringSheaf Y.O)
                    (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)))))
                  Limits.prod.fst) ≫ m)
              (DCAG.Sheaves.ToposPullback.moduleSMul_map_aux' X.J f.toToposHom.inverseImage
                (Tensor.ringSheaf Y.O) F).symm).trans
            (f.toToposHom.inverseImage.map_comp _ _).symm)))
  exact (Iso.inv_comp_eq _).2 (hswap.symm.trans
    (congrArg (· ≫ smulUnitHomInvImage f F) (PreservesLimitPair.iso_hom _ _ _).symm))

/-- Another bracketing of a composition of four morphisms. -/
private alias assoc_mid := reassoc₄

open DCAG.SheafOfModules in
/-- The pairing of `f^*(ρ_F)` is the scalar action of `f⁻¹ O_D`, followed by the unit of extension
of scalars. -/
theorem toPairing_rightUnitor (F : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) :
    (pullbackTensorStep3 f F (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)))
          (f.pullbackModules.obj F)
          (pullbackTensorStep2 f F (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)))
            (f.pullbackModules.obj F)
            (pullbackTensorStep1 f F (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)))
              (f.pullbackModules.obj F)
              (f.pullbackModules.map (rightUnitorHom F))))).1 =
      smulUnitHomInvImage f F ≫
        (Sheaf.moduleSheafFunctor
            (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))).map
          ((structureAdjunction f).unit.app
            ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F)) := by
  refine Eq.trans (congrArg (fun z ↦ (pullbackTensorStep3 f F
      (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)))
      (f.pullbackModules.obj F)
      (pullbackTensorStep2 f F (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)))
        (f.pullbackModules.obj F) z)).1)
    (homEquiv_rightUnitor f F)) ?_
  refine Eq.trans (inverseImageBilinearEquiv_symm_apply_coe_eq_comp_counit f.toToposHom
    (Tensor.ringSheaf Y.O) F (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))) _ _) ?_
  refine Eq.trans (congrArg (fun m ↦ (PreservesLimitPair.iso f.toToposHom.inverseImage
        (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) F)
        (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O)
          (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))))).inv ≫
      f.toToposHom.inverseImage.map m ≫ f.toToposHom.adj.counit.app _)
    (pairing_rightUnitor f F (f.pullbackModules.obj F)
      ((pullbackAdjPushforwardModules f).unit.app F))) ?_
  refine Eq.trans (congrArg (fun z ↦ (PreservesLimitPair.iso f.toToposHom.inverseImage
        (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O) F)
        (Sheaf.moduleSheaf (Tensor.ringSheaf Y.O)
          (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))))).inv ≫ z ≫
      f.toToposHom.adj.counit.app
        (Sheaf.moduleSheaf (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
          ((SheafOfModules.restrictScalars f.fSharpInverseImage).obj
            (f.pullbackModules.obj F))))
    (f.toToposHom.inverseImage.map_comp (smulUnitHom F)
      ((Sheaf.moduleSheafFunctor (Tensor.ringSheaf Y.O)).map
        ((pullbackAdjPushforwardModules f).unit.app F)))) ?_
  exact (assoc_mid _ _ _ _).trans
    (congrArg₂ (fun p q ↦ p ≫ q) (invImage_smulUnitHom f F)
      (invImage_pullbackUnit_comp_counit f F))

open DCAG.SheafOfModules in
/-- The right unitality follows from one equality of morphisms of sheaves of sets. -/
theorem rightUnitality_of_residual (F : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))
    (h : smulUnitHomInvImage f F ≫
          (Sheaf.moduleSheafFunctor
              (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))).map
            ((structureAdjunction f).unit.app
              ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F)) =
        ((pullbackTensorStep4 f F (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)))
              (f.pullbackModules.obj F)).symm
            ((pullbackTensorStep5 f F (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)))
                (f.pullbackModules.obj F)).symm
              ((pullbackTensorStep6 f F (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)))
                  (f.pullbackModules.obj F)).symm
                ((f.pullbackModules.obj F ◁ (pullbackUnitComparison f).hom) ≫
                  (ρ_ (f.pullbackModules.obj F)).hom)))).1) :
    f.pullbackModules.map (ρ_ F).hom =
      pullbackTensorComparison f F (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))) ≫
        (f.pullbackModules.obj F ◁ (pullbackUnitComparison f).hom) ≫
          (ρ_ (f.pullbackModules.obj F)).hom :=
  rightUnitality_of_pairing f F (Subtype.ext ((toPairing_rightUnitor f F).trans h))

/-! ### The residual, discharged -/

section Residual

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  (f : DCAG.Sheaves.RingedToposModules.RingedToposHom X Y)

omit [X.J.HasSheafCompose (forget RingCat.{w})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})] in
/-- `A ⊗ b` takes `x ⊗ y` to `x ⊗ b(y)`. -/
theorem whiskerLeft_val_app_toSheafify
    {A B B' : _root_.SheafOfModules.{w} (Tensor.ringSheaf X.O)} (b : B ⟶ B') (U : X.Cᵒᵖ)
    (x : A.val.obj U) (y : B.val.obj U) :
    (A ◁ b).val.app U
        (((Tensor.sheafificationForgetAdjunction X.O).unit.app (A.val ⊗ B.val)).app U (x ⊗ₜ y)) =
      ((Tensor.sheafificationForgetAdjunction X.O).unit.app (A.val ⊗ B'.val)).app U
        (x ⊗ₜ b.val.app U y) :=
  (congrArg (fun m : A ⊗ B ⟶ A ⊗ B' ↦ m.val.app U
        (((Tensor.sheafificationForgetAdjunction X.O).unit.app (A.val ⊗ B.val)).app U (x ⊗ₜ y)))
      (DCAG.SheafOfModules.whiskerLeft_eq_sheafify_map X.O.obj
        (Tensor.ringSheaf X.O).property A b)).trans
    (((congrArg (((Tensor.sheafification X.O).map (A.val ◁ b.val)).val.app U)
          (Tensor.sheafificationForgetAdjunction_unit_app_app_apply X.O _ U (x ⊗ₜ y))).trans
        (Tensor.unit_naturality_apply (A.val ◁ b.val) U (x ⊗ₜ y))).trans
      (Tensor.sheafificationForgetAdjunction_unit_app_app_apply X.O _ U _).symm)

open DCAG.SheafOfModules in
/-- The pairing of the right unitor of `f^* F` takes `(a, t)` to `f♯(t) • (1 ⊗ a)`. -/
theorem ofPairing_rightUnitor_pairingApp (F : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))
    (U : X.Cᵒᵖ)
    (a : (Sheaf.sectionsFunctor X.J U).obj (Sheaf.moduleSheaf
      (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
      ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F)))
    (t : (Sheaf.sectionsFunctor X.J U).obj (Sheaf.moduleSheaf
      (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
      ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj
        (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)))))) :
    pairingApp (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
        ((pullbackTensorStep4 f F (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)))
              (f.pullbackModules.obj F)).symm
            ((pullbackTensorStep5 f F (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)))
                (f.pullbackModules.obj F)).symm
              ((pullbackTensorStep6 f F
                  (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)))
                  (f.pullbackModules.obj F)).symm
                ((f.pullbackModules.obj F ◁ (pullbackUnitComparison f).hom) ≫
                  (ρ_ (f.pullbackModules.obj F)).hom)))).1 U a t =
      Sheaf.moduleSMulObj (Tensor.ringSheaf X.O) (f.pullbackModules.obj F)
        (Sheaf.sectionsFunctor X.J U)
        ((Sheaf.sectionsFunctor X.J U).map
          ((sheafCompose X.J (forget RingCat.{w})).map f.fSharpInverseImage) t)
        (((structureAdjunction f).unit.app
          ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F)).val.app U a) :=
  (pairingApp_bilinearEquivTensorSheafHom_symm
        (hA := isSheaf_inverseImageStructureCommRing f) _ U a t).trans
    ((congrArg (fun m : inverseImageTensorSheaf f
            ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F)
            ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj
              (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)))) ⟶
          (_root_.SheafOfModules.restrictScalars f.fSharpInverseImage).obj
            (f.pullbackModules.obj F) ↦ m.val.app U _)
          ((structureAdjunction f).homEquiv_unit _ _ _)).trans
      ((congrArg (fun z ↦ ((f.pullbackModules.obj F ◁ (pullbackUnitComparison f).hom) ≫
              (ρ_ (f.pullbackModules.obj F)).hom).val.app U z)
          (extendScalarsTensorIso_hom_val_app_unit_tmul (fSharpCommRing f)
            (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O)).property
            (Tensor.ringSheaf X.O).property
            ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F)
            ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj
              (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)))) U a t)).trans
        ((congrArg (fun z ↦ (ρ_ (f.pullbackModules.obj F)).hom.val.app U z)
              ((whiskerLeft_val_app_toSheafify (pullbackUnitComparison f).hom U _ _).trans
                (Tensor.sheafificationForgetAdjunction_unit_app_app_apply X.O _ U _))).trans
          ((DCAG.SheafOfModules.rightUnitor_hom_val_app_tmul X.O.obj _
                (f.pullbackModules.obj F) U _ _).trans
            ((Sheaf.sectionsFunctor_map_moduleSMulHom (Tensor.ringSheaf X.O)
                  (f.pullbackModules.obj F) U _ _).symm.trans
              (congrArg (fun r ↦ Sheaf.moduleSMulObj (Tensor.ringSheaf X.O)
                  (f.pullbackModules.obj F) (Sheaf.sectionsFunctor X.J U) r _)
                (pullbackUnitComparison_val_app_unit f U t)))))))

open DCAG.SheafOfModules in
/-- The pairing of `f^*(ρ_F)` takes `(a, t)` to `f♯(t) • (1 ⊗ a)`. -/
theorem toPairing_rightUnitor_pairingApp (F : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))
    (U : X.Cᵒᵖ)
    (a : (Sheaf.sectionsFunctor X.J U).obj (Sheaf.moduleSheaf
      (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
      ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F)))
    (t : (Sheaf.sectionsFunctor X.J U).obj (Sheaf.moduleSheaf
      (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
      ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj
        (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)))))) :
    pairingApp (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
        (smulUnitHomInvImage f F ≫
          (Sheaf.moduleSheafFunctor
              (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))).map
            ((structureAdjunction f).unit.app
              ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F))) U a t =
      Sheaf.moduleSMulObj (Tensor.ringSheaf X.O) (f.pullbackModules.obj F)
        (Sheaf.sectionsFunctor X.J U)
        ((Sheaf.sectionsFunctor X.J U).map
          ((sheafCompose X.J (forget RingCat.{w})).map f.fSharpInverseImage) t)
        (((structureAdjunction f).unit.app
          ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F)).val.app U a) :=
  (pairingApp_comp (smulUnitHomInvImage f F) _ U a t).trans
    ((congrArg (fun z ↦ (Sheaf.sectionsFunctor X.J U).map
          ((Sheaf.moduleSheafFunctor
              (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))).map
            ((structureAdjunction f).unit.app
              ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F))) z)
        (pairingApp_flipSMul (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
          ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F) U a t)).trans
      (structureAdjunction_unit_sections_smul f
        ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F) U t a))

open DCAG.SheafOfModules in
/-- The two pairings agree. -/
theorem residual_rightUnitality (F : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) :
    smulUnitHomInvImage f F ≫
          (Sheaf.moduleSheafFunctor
              (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))).map
            ((structureAdjunction f).unit.app
              ((inverseImageModules f.toToposHom (Tensor.ringSheaf Y.O)).obj F)) =
        ((pullbackTensorStep4 f F (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)))
              (f.pullbackModules.obj F)).symm
            ((pullbackTensorStep5 f F (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)))
                (f.pullbackModules.obj F)).symm
              ((pullbackTensorStep6 f F (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)))
                  (f.pullbackModules.obj F)).symm
                ((f.pullbackModules.obj F ◁ (pullbackUnitComparison f).hom) ≫
                  (ρ_ (f.pullbackModules.obj F)).hom)))).1 :=
  pairing_ext (inverseImageRingSheaf f.toToposHom (Tensor.ringSheaf Y.O))
    fun U a t ↦ (toPairing_rightUnitor_pairingApp f F U a t).trans
      (ofPairing_rightUnitor_pairingApp f F U a t).symm

/-- The isomorphism `f^*(F ⊗ G) ≅ f^* F ⊗ f^* G` respects the right unitors. -/
theorem rightUnitality (F : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) :
    f.pullbackModules.map (ρ_ F).hom =
      pullbackTensorComparison f F (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))) ≫
        (f.pullbackModules.obj F ◁ (pullbackUnitComparison f).hom) ≫
          (ρ_ (f.pullbackModules.obj F)).hom :=
  rightUnitality_of_residual f F (residual_rightUnitality f F)

end Residual

end DCAG.SheafOfModules.RingedToposPullback
