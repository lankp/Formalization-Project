/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SitePointStalkTensorSheafifyLocallySmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkTensor
public import Preliminaries.ModulesOnSites.Sites.Point.ModuleStalkSheafExact

/-!
# Stalks of tensor products of sheaves of modules

## References

* [Stacks Project, Tag 04EQ](https://stacks.math.columbia.edu/tag/04EQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

universe u v w

namespace DCAG.SheafOfModules.SitePointStalkSheafify.LocallySmall

/-! ### The stalk of the sheafification of a presheaf of modules -/

section Ring

variable {C : Type u} [Category.{v} C] [LocallySmall.{w} C] {J : GrothendieckTopology C}
  (Φ : J.Point.{w}) (R : Sheaf J RingCat.{w})
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The stalk of a presheaf of modules is that of its sheafification. -/
noncomputable def fiberSheafifyNatIso :
    DCAG.presheafModuleFiber Φ R.obj ≅
      PresheafOfModules.sheafification (R := R) (𝟙 R.obj) ⋙ DCAG.sheafModuleFiber Φ R :=
  have := DCAG.isIso_moduleFiberSheafificationComparison Φ R
  asIso (DCAG.moduleFiberSheafificationComparison Φ R)

end Ring

section CommRing

variable {C : Type u} [Category.{v} C] [LocallySmall.{w} C] {J : GrothendieckTopology C}
  (Φ : J.Point.{w}) (O : Sheaf J CommRingCat.{w})
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

/-- `fiberSheafifyNatIso` for a sheaf of commutative rings. -/
noncomputable def fiberSheafifyNatIsoP :
    DCAG.presheafModuleFiber Φ (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}) ≅
      PresheafOfModules.sheafification
          (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)
          (R := DCAG.SheafOfModules.Tensor.ringSheaf O)
          (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O).obj) ⋙ DCAG.sheafModuleFiber Φ
        (DCAG.SheafOfModules.Tensor.ringSheaf O) :=
  fiberSheafifyNatIso Φ (DCAG.SheafOfModules.Tensor.ringSheaf O)

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- `fiberSheafifyNatIsoP` is natural. -/
lemma fiberSheafifyNatIsoP_naturality
    {P Q : PresheafOfModules.{w} (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w})} (g : P ⟶ Q) :
    @Eq ((DCAG.presheafModuleFiber Φ (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w})).obj P ⟶
          (DCAG.presheafModuleFiber Φ (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w})).obj
            ((PresheafOfModules.sheafification
                (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)
                (R := DCAG.SheafOfModules.Tensor.ringSheaf O)
                (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)).obj Q).val)
      ((DCAG.presheafModuleFiber Φ (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w})).map g ≫
        (fiberSheafifyNatIsoP Φ O).hom.app Q)
      ((fiberSheafifyNatIsoP Φ O).hom.app P ≫
        (DCAG.presheafModuleFiber Φ (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w})).map
          ((PresheafOfModules.sheafification
              (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)
              (R := DCAG.SheafOfModules.Tensor.ringSheaf O)
              (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)).map g).val) :=
  (fiberSheafifyNatIsoP Φ O).hom.naturality g

/-- The stalk of a presheaf of modules is that of its sheafification, over the commutative stalk
ring. -/
noncomputable def sheafifyStalkIso
    (M : PresheafOfModules.{w} (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w})) :
    (DCAG.presheafModuleFiberOfCommRing Φ O.obj).obj M ≅
      (DCAG.presheafModuleFiberOfCommRing Φ O.obj).obj
        ((PresheafOfModules.sheafification
            (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)
            (R := DCAG.SheafOfModules.Tensor.ringSheaf O)
            (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)).obj M).val :=
  (ModuleCat.restrictScalars.{w} (DCAG.toRingFiber Φ O.obj)).mapIso
    ((fiberSheafifyNatIsoP Φ O).app M)

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- `sheafifyStalkIso` is natural. -/
lemma sheafifyStalkIso_naturality
    {P Q : PresheafOfModules.{w} (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w})} (g : P ⟶ Q) :
    @Eq ((DCAG.presheafModuleFiberOfCommRing Φ O.obj).obj P ⟶
          (DCAG.presheafModuleFiberOfCommRing Φ O.obj).obj
            ((PresheafOfModules.sheafification
                (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)
                (R := DCAG.SheafOfModules.Tensor.ringSheaf O)
                (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)).obj Q).val)
      ((DCAG.presheafModuleFiberOfCommRing Φ O.obj).map g ≫ (sheafifyStalkIso Φ O Q).hom)
      ((sheafifyStalkIso Φ O P).hom ≫ (DCAG.presheafModuleFiberOfCommRing Φ O.obj).map
        ((PresheafOfModules.sheafification
            (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)
            (R := DCAG.SheafOfModules.Tensor.ringSheaf O)
            (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)).map g).val) := by
  have hc := (ModuleCat.restrictScalars.{w} (DCAG.toRingFiber Φ O.obj)).map_comp
    ((DCAG.presheafModuleFiber Φ (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w})).map g)
    ((fiberSheafifyNatIsoP Φ O).hom.app Q)
  have hd := (ModuleCat.restrictScalars.{w} (DCAG.toRingFiber Φ O.obj)).map_comp
    ((fiberSheafifyNatIsoP Φ O).hom.app P)
    ((DCAG.presheafModuleFiber Φ (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w})).map
      ((PresheafOfModules.sheafification
          (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)
          (R := DCAG.SheafOfModules.Tensor.ringSheaf O)
          (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)).map g).val)
  have h := congrArg (ModuleCat.restrictScalars.{w} (DCAG.toRingFiber Φ O.obj)).map
    (fiberSheafifyNatIsoP_naturality Φ O g)
  have hfinal := hc.symm.trans (h.trans hd)
  exact hfinal

/-! ### The stalk of a tensor product of sheaves of modules -/

omit [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- The tensor product of two presheaves of `O`-modules. -/
noncomputable abbrev tensorObjP
    (M N : PresheafOfModules.{w} (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w})) :
    PresheafOfModules.{w} (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}) :=
  M ⊗ N

/-- The stalk of the sheafified tensor product is the tensor product of the stalks. -/
noncomputable def tensorSheafifyIso
    (M N : PresheafOfModules.{w} (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w})) :
    (DCAG.presheafModuleFiberOfCommRing Φ O.obj).obj
        ((PresheafOfModules.sheafification
            (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)
            (R := DCAG.SheafOfModules.Tensor.ringSheaf O)
            (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)).obj (tensorObjP O M N)).val ≅
      ((curriedTensor (ModuleCat.{w} (DCAG.ringFiber Φ O.obj))).obj
          ((DCAG.presheafModuleFiberOfCommRing Φ O.obj).obj M)).obj
        ((DCAG.presheafModuleFiberOfCommRing Φ O.obj).obj N) :=
  (sheafifyStalkIso Φ O (tensorObjP O M N)).symm ≪≫ DCAG.moduleFiberTensorIso Φ O.obj M N

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- `tensorSheafifyIso` in terms of `sheafifyStalkIso` and `moduleFiberTensorIso`. -/
lemma tensorSheafifyIso_hom
    (M N : PresheafOfModules.{w} (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w})) :
    @Eq ((DCAG.presheafModuleFiberOfCommRing Φ O.obj).obj
            ((PresheafOfModules.sheafification
                (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)
                (R := DCAG.SheafOfModules.Tensor.ringSheaf O)
                (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)).obj (tensorObjP O M N)).val ⟶
          ((curriedTensor (ModuleCat.{w} (DCAG.ringFiber Φ O.obj))).obj
              ((DCAG.presheafModuleFiberOfCommRing Φ O.obj).obj M)).obj
            ((DCAG.presheafModuleFiberOfCommRing Φ O.obj).obj N))
      (tensorSheafifyIso Φ O M N).hom
      ((sheafifyStalkIso Φ O (tensorObjP O M N)).inv ≫
        (DCAG.moduleFiberTensorIso Φ O.obj M N).hom) := rfl

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- `tensorSheafifyIso` is natural in the first variable. -/
lemma tensorSheafifyIso_naturality_left
    {M M' : PresheafOfModules.{w} (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w})} (φ : M ⟶ M')
    (N : PresheafOfModules.{w} (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w})) :
    @Eq ((DCAG.presheafModuleFiberOfCommRing Φ O.obj).obj
            ((PresheafOfModules.sheafification
                (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)
                (R := DCAG.SheafOfModules.Tensor.ringSheaf O)
                (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)).obj (tensorObjP O M N)).val ⟶
          ((curriedTensor (ModuleCat.{w} (DCAG.ringFiber Φ O.obj))).obj
              ((DCAG.presheafModuleFiberOfCommRing Φ O.obj).obj M')).obj
            ((DCAG.presheafModuleFiberOfCommRing Φ O.obj).obj N))
      ((DCAG.presheafModuleFiberOfCommRing Φ O.obj).map
          ((PresheafOfModules.sheafification
              (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)
              (R := DCAG.SheafOfModules.Tensor.ringSheaf O)
              (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)).map
            (((curriedTensor (PresheafOfModules.{w}
              (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}))).map φ).app N)).val ≫
        (tensorSheafifyIso Φ O M' N).hom)
      ((tensorSheafifyIso Φ O M N).hom ≫
        ((curriedTensor (ModuleCat.{w} (DCAG.ringFiber Φ O.obj))).map
          ((DCAG.presheafModuleFiberOfCommRing Φ O.obj).map φ)).app
            ((DCAG.presheafModuleFiberOfCommRing Φ O.obj).obj N)) := by
  have h1 := sheafifyStalkIso_naturality Φ O (P := tensorObjP O M N) (Q := tensorObjP O M' N)
    (((curriedTensor (PresheafOfModules.{w}
      (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}))).map φ).app N)
  have h2 := DCAG.moduleFiberTensorIso_naturality_left Φ O.obj M N φ
  have h3 : @Eq ((DCAG.presheafModuleFiberOfCommRing Φ O.obj).obj
          ((PresheafOfModules.sheafification
              (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)
              (R := DCAG.SheafOfModules.Tensor.ringSheaf O)
              (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)).obj (tensorObjP O M N)).val ⟶
        (DCAG.presheafModuleFiberOfCommRing Φ O.obj).obj
          ((PresheafOfModules.sheafification
              (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)
              (R := DCAG.SheafOfModules.Tensor.ringSheaf O)
              (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)).obj (tensorObjP O M' N)).val)
      ((DCAG.presheafModuleFiberOfCommRing Φ O.obj).map
        ((PresheafOfModules.sheafification
            (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)
            (R := DCAG.SheafOfModules.Tensor.ringSheaf O)
            (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)).map
          (((curriedTensor (PresheafOfModules.{w}
            (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}))).map φ).app N)).val)
      ((sheafifyStalkIso Φ O (tensorObjP O M N)).inv ≫
        (DCAG.presheafModuleFiberOfCommRing Φ O.obj).map
          (((curriedTensor (PresheafOfModules.{w}
            (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}))).map φ).app N) ≫
          (sheafifyStalkIso Φ O (tensorObjP O M' N)).hom) := by
    rw [h1, Iso.inv_hom_id_assoc]
  rw [tensorSheafifyIso_hom, tensorSheafifyIso_hom, h3]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [h2]

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- `tensorSheafifyIso` is natural in the second variable. -/
lemma tensorSheafifyIso_naturality_right
    (M : PresheafOfModules.{w} (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}))
    {N N' : PresheafOfModules.{w} (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w})} (ψ : N ⟶ N') :
    @Eq ((DCAG.presheafModuleFiberOfCommRing Φ O.obj).obj
            ((PresheafOfModules.sheafification
                (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)
                (R := DCAG.SheafOfModules.Tensor.ringSheaf O)
                (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)).obj (tensorObjP O M N)).val ⟶
          ((curriedTensor (ModuleCat.{w} (DCAG.ringFiber Φ O.obj))).obj
              ((DCAG.presheafModuleFiberOfCommRing Φ O.obj).obj M)).obj
            ((DCAG.presheafModuleFiberOfCommRing Φ O.obj).obj N'))
      ((DCAG.presheafModuleFiberOfCommRing Φ O.obj).map
          ((PresheafOfModules.sheafification
              (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)
              (R := DCAG.SheafOfModules.Tensor.ringSheaf O)
              (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)).map
            (((curriedTensor (PresheafOfModules.{w}
              (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}))).obj M).map ψ)).val ≫
        (tensorSheafifyIso Φ O M N').hom)
      ((tensorSheafifyIso Φ O M N).hom ≫
        ((curriedTensor (ModuleCat.{w} (DCAG.ringFiber Φ O.obj))).obj
          ((DCAG.presheafModuleFiberOfCommRing Φ O.obj).obj M)).map
            ((DCAG.presheafModuleFiberOfCommRing Φ O.obj).map ψ)) := by
  have h1 := sheafifyStalkIso_naturality Φ O (P := tensorObjP O M N) (Q := tensorObjP O M N')
    (((curriedTensor (PresheafOfModules.{w}
      (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}))).obj M).map ψ)
  have h2 := DCAG.moduleFiberTensorIso_naturality_right Φ O.obj M N ψ
  have h3 : @Eq ((DCAG.presheafModuleFiberOfCommRing Φ O.obj).obj
          ((PresheafOfModules.sheafification
              (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)
              (R := DCAG.SheafOfModules.Tensor.ringSheaf O)
              (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)).obj (tensorObjP O M N)).val ⟶
        (DCAG.presheafModuleFiberOfCommRing Φ O.obj).obj
          ((PresheafOfModules.sheafification
              (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)
              (R := DCAG.SheafOfModules.Tensor.ringSheaf O)
              (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)).obj (tensorObjP O M N')).val)
      ((DCAG.presheafModuleFiberOfCommRing Φ O.obj).map
        ((PresheafOfModules.sheafification
            (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)
            (R := DCAG.SheafOfModules.Tensor.ringSheaf O)
            (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)).map
          (((curriedTensor (PresheafOfModules.{w}
            (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}))).obj M).map ψ)).val)
      ((sheafifyStalkIso Φ O (tensorObjP O M N)).inv ≫
        (DCAG.presheafModuleFiberOfCommRing Φ O.obj).map
          (((curriedTensor (PresheafOfModules.{w}
            (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}))).obj M).map ψ) ≫
          (sheafifyStalkIso Φ O (tensorObjP O M N')).hom) := by
    rw [h1, Iso.inv_hom_id_assoc]
  rw [tensorSheafifyIso_hom, tensorSheafifyIso_hom, h3]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [h2]

/-- The stalk of `A ⊗ B` is the tensor product of the stalks. -/
noncomputable def stalkSheafTensorIso
    (A B : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    (DCAG.sheafModuleFiberOfCommRing Φ O).obj
        (((DCAG.SheafOfModules.Tensor.sheafTensor O).obj A).obj B) ≅
      ((curriedTensor (ModuleCat.{w} (DCAG.ringFiber Φ O.obj))).obj
          ((DCAG.sheafModuleFiberOfCommRing Φ O).obj A)).obj
        ((DCAG.sheafModuleFiberOfCommRing Φ O).obj B) :=
  (DCAG.sheafModuleFiberOfCommRing Φ O).mapIso
      ((eqToIso (DCAG.SheafOfModules.Tensor.sheafification_def O)).app
        (PresheafOfModules.tensorObj (O := O.obj) A.val B.val)) ≪≫
    tensorSheafifyIso Φ O A.val B.val

/-- `stalkSheafTensorIso` in terms of `tensorSheafifyIso`. -/
lemma stalkSheafTensorIso_hom
    (A B : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    (stalkSheafTensorIso Φ O A B).hom =
      (DCAG.sheafModuleFiberOfCommRing Φ O).map
          ((eqToHom (DCAG.SheafOfModules.Tensor.sheafification_def O)).app
            (PresheafOfModules.tensorObj (O := O.obj) A.val B.val)) ≫
        (tensorSheafifyIso Φ O A.val B.val).hom := rfl

/-- `stalkSheafTensorIso` is natural in `B`. -/
lemma stalkSheafTensorIso_naturality_right
    (A : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O))
    {B B' : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)} (g : B ⟶ B') :
    (DCAG.sheafModuleFiberOfCommRing Φ O).map
        (((DCAG.SheafOfModules.Tensor.sheafTensor O).obj A).map g) ≫
        (stalkSheafTensorIso Φ O A B').hom =
      (stalkSheafTensorIso Φ O A B).hom ≫
        ((curriedTensor (ModuleCat.{w} (DCAG.ringFiber Φ O.obj))).obj
          ((DCAG.sheafModuleFiberOfCommRing Φ O).obj A)).map
            ((DCAG.sheafModuleFiberOfCommRing Φ O).map g) := by
  have he := (Functor.whiskerRight (eqToHom (DCAG.SheafOfModules.Tensor.sheafification_def O))
    (SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf O) ⋙
      DCAG.presheafModuleFiberOfCommRing Φ O.obj)).naturality_assoc
      (((curriedTensor (PresheafOfModules.{w}
        (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}))).obj A.val).map g.val)
      (tensorSheafifyIso Φ O A.val B'.val).hom
  rw [stalkSheafTensorIso_hom, stalkSheafTensorIso_hom]
  apply he.trans ((congrArg (_ ≫ ·)
    (tensorSheafifyIso_naturality_right Φ O A.val (ψ := g.val))).trans (Category.assoc _ _ _).symm)

/-- The stalk of `A ⊗ B` is the tensor product of the stalks, naturally in `B`. -/
noncomputable def stalkSheafTensorNatIso
    (A : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    (DCAG.SheafOfModules.Tensor.sheafTensor O).obj A ⋙ DCAG.sheafModuleFiberOfCommRing Φ O ≅
      DCAG.sheafModuleFiberOfCommRing Φ O ⋙
        (curriedTensor (ModuleCat.{w} (DCAG.ringFiber Φ O.obj))).obj
          ((DCAG.sheafModuleFiberOfCommRing Φ O).obj A) :=
  NatIso.ofComponents (stalkSheafTensorIso Φ O A)
    (fun g ↦ stalkSheafTensorIso_naturality_right Φ O A g)

end CommRing

end DCAG.SheafOfModules.SitePointStalkSheafify.LocallySmall
