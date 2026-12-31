/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/Gate18/FlatTensorProduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Localization
public import Mathlib.Algebra.Colimit.TensorProduct
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Flat
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPreservesColimits
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.Tags.StacksAttribute

/-!
# The tensor product of two flat sheaves of modules is flat

## References

* [Stacks Project, Tag 0G6Q](https://stacks.math.columbia.edu/tag/0G6Q)
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry.SheafOfModules (ringPresheaf)

universe v u w z

namespace DCAG.SheafOfModules.FlatTensor

section AssociatorConstruction

variable {C : Type u} [Category.{v} C]
  {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{z}]
  [HasWeakSheafify J AddCommGrpCat.{z}]

attribute [local implicit_reducible] PresheafOfModules.tensorObj

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
/-- The sheafification of `g` is an isomorphism if and only if `g` is locally bijective. -/
private theorem isIso_sheafification_map_iff (O : Sheaf J CommRingCat.{w})
    {P Q : PresheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj} (g : P ⟶ Q) :
    IsIso ((DCAG.SheafOfModules.Tensor.sheafification O).map g) ↔
      J.W ((PresheafOfModules.toPresheaf
        (DCAG.SheafOfModules.Tensor.ringSheaf O).obj).map g) := by
  rw [← NatIso.isIso_map_iff (DCAG.SheafOfModules.Tensor.sheafificationIso O) g,
    ← MorphismProperty.isomorphisms.iff,
    ← MorphismProperty.inverseImage_iff (MorphismProperty.isomorphisms _)
      (PresheafOfModules.sheafification (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)) g,
    ← PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms
      (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O).obj),
    MorphismProperty.inverseImage_iff]

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
private theorem isIso_sheafify_map_whiskerRightZ (O : Sheaf J CommRingCat.{w})
    {A B : PresheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj} (f : A ⟶ B)
    (X : PresheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)
    (hf : IsIso ((DCAG.SheafOfModules.Tensor.sheafification O).map f)) :
    IsIso ((DCAG.SheafOfModules.Tensor.sheafification O).map
      (PresheafOfModules.tensorHom (O := O.obj) f (𝟙 X))) :=
  (isIso_sheafification_map_iff O (PresheafOfModules.tensorHom (O := O.obj) f (𝟙 X))).2
    (DCAG.SheafOfModules.TensorColimits.TensorLocalization.W_whiskerRight
      O.obj f X ((isIso_sheafification_map_iff O f).1 hf))

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
private theorem isIso_sheafify_map_whiskerLeftZ (O : Sheaf J CommRingCat.{w})
    (X : PresheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)
    {A B : PresheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj} (f : A ⟶ B)
    (hf : IsIso ((DCAG.SheafOfModules.Tensor.sheafification O).map f)) :
    IsIso ((DCAG.SheafOfModules.Tensor.sheafification O).map
      (PresheafOfModules.tensorHom (O := O.obj) (𝟙 X) f)) :=
  (NatIso.isIso_map_iff (DCAG.SheafOfModules.Tensor.sheafificationIso O) _).1
    (DCAG.SheafOfModules.TensorColimits.sheafification_inverts_tensorLeft J O X f
      ((NatIso.isIso_map_iff (DCAG.SheafOfModules.Tensor.sheafificationIso O) f).2 hf))

/-- The presheaf of the sheafification of `P`. -/
private noncomputable abbrev sheafifiedUnderlyingZ (O : Sheaf J CommRingCat.{w})
    (P : PresheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj) :=
  ((DCAG.SheafOfModules.Tensor.sheafification O).obj P).val

/-- The morphism from `P` to its sheafification. -/
private noncomputable def toSheafifyZ (O : Sheaf J CommRingCat.{w})
    (P : PresheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj) :
    P ⟶ sheafifiedUnderlyingZ O P :=
  (DCAG.SheafOfModules.Tensor.sheafificationAdjunction O).unit.app P

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
private theorem isIso_sheafify_map_toSheafifyZ (O : Sheaf J CommRingCat.{w})
    (P : PresheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj) :
    IsIso ((DCAG.SheafOfModules.Tensor.sheafification O).map (toSheafifyZ O P)) :=
  DCAG.SheafOfModules.Tensor.sheafification_map_unit_isIso O P

private theorem tensorHom_interchange
    (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
    {P P' : PresheafOfModules.{z} (ringPresheaf 𝒪)} (f : P ⟶ P')
    {Q Q' : PresheafOfModules.{z} (ringPresheaf 𝒪)} (g : Q ⟶ Q') :
    PresheafOfModules.tensorHom (O := 𝒪) f (𝟙 Q) ≫
        PresheafOfModules.tensorHom (O := 𝒪) (𝟙 P') g =
      PresheafOfModules.tensorHom (O := 𝒪) (𝟙 P) g ≫
        PresheafOfModules.tensorHom (O := 𝒪) f (𝟙 Q') := by
  rw [PresheafOfModules.tensorHom_comp]
  simp [PresheafOfModules.tensorHom_comp]

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] [J.WEqualsLocallyBijective AddCommGrpCat]
  [HasWeakSheafify J AddCommGrpCat] in
private theorem restrictScalars_id_map
    (O : Sheaf J CommRingCat.{w})
    {P Q : PresheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj} (f : P ⟶ Q) :
    (PresheafOfModules.restrictScalars
      (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O).obj)).map f = f := by
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  rfl

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
private theorem toSheafifyZ_naturality
    (O : Sheaf J CommRingCat.{w})
    {P Q : PresheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj} (f : P ⟶ Q) :
    f ≫ toSheafifyZ O Q =
      toSheafifyZ O P ≫ ((DCAG.SheafOfModules.Tensor.sheafification O).map f).val :=
  (DCAG.SheafOfModules.Tensor.unit_comp_map f).symm.trans
    (congrArg (fun g ↦ toSheafifyZ O P ≫ g)
      (restrictScalars_id_map O ((DCAG.SheafOfModules.Tensor.sheafification O).map f).val))

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
private theorem sheafify_unit_whiskerRight_natural
    (O : Sheaf J CommRingCat.{w})
    {P Q : PresheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj} (f : P ⟶ Q)
    (R : PresheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj) :
    (DCAG.SheafOfModules.Tensor.sheafification O).map
          (PresheafOfModules.tensorHom (O := O.obj) (toSheafifyZ O P) (𝟙 R)) ≫
        (DCAG.SheafOfModules.Tensor.sheafification O).map
          (PresheafOfModules.tensorHom (O := O.obj)
            ((DCAG.SheafOfModules.Tensor.sheafification O).map f).val (𝟙 R)) =
      (DCAG.SheafOfModules.Tensor.sheafification O).map
          (PresheafOfModules.tensorHom (O := O.obj) f (𝟙 R)) ≫
        (DCAG.SheafOfModules.Tensor.sheafification O).map
          (PresheafOfModules.tensorHom (O := O.obj) (toSheafifyZ O Q) (𝟙 R)) := by
  have right_comp : ∀ {P' Q' R' : PresheafOfModules.{z}
        (DCAG.SheafOfModules.Tensor.ringSheaf O).obj} (u : P' ⟶ Q') (v : Q' ⟶ R'),
      PresheafOfModules.tensorHom (O := O.obj) u (𝟙 R) ≫
          PresheafOfModules.tensorHom (O := O.obj) v (𝟙 R) =
        PresheafOfModules.tensorHom (O := O.obj) (u ≫ v) (𝟙 R) := by
    intro P' Q' R' u v
    refine Eq.trans (PresheafOfModules.tensorHom_comp (O := O.obj) u (𝟙 R) v (𝟙 R)) ?_
    exact congrArg (fun k ↦ PresheafOfModules.tensorHom (O := O.obj) (u ≫ v) k)
      (Category.id_comp (𝟙 R))
  refine Eq.trans ((DCAG.SheafOfModules.Tensor.sheafification O).map_comp _ _).symm
    (Eq.trans (congrArg (DCAG.SheafOfModules.Tensor.sheafification O).map ?_)
      ((DCAG.SheafOfModules.Tensor.sheafification O).map_comp _ _))
  exact (right_comp _ _).trans
    ((congrArg (fun k ↦ PresheafOfModules.tensorHom (O := O.obj) k (𝟙 R))
      (toSheafifyZ_naturality O f).symm).trans
      (right_comp _ _).symm)

private noncomputable def tensorAssocMap
    (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
    (P Q R : PresheafOfModules.{z} (ringPresheaf 𝒪)) :
    PresheafOfModules.tensorObj (O := 𝒪) (PresheafOfModules.tensorObj (O := 𝒪) P Q) R ⟶
      PresheafOfModules.tensorObj (O := 𝒪) P (PresheafOfModules.tensorObj (O := 𝒪) Q R) := by
  refine ⟨fun U ↦ ModuleCat.ofHom
    (TensorProduct.assoc ((ringPresheaf 𝒪).obj U)
      (P.obj U) (Q.obj U) (R.obj U)).toLinearMap, ?_⟩
  intro U V i
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  ext x r
  induction x using TensorProduct.inductionOn with
  | tmul p q =>
      change (TensorProduct.assoc ((ringPresheaf 𝒪).obj V)
          (P.obj V) (Q.obj V) (R.obj V))
          (((PresheafOfModules.tensorObj (O := 𝒪) P Q).map i).hom (p ⊗ₜ q) ⊗ₜ
            (R.map i).hom r) =
        ((PresheafOfModules.tensorObj (O := 𝒪) P
            (PresheafOfModules.tensorObj (O := 𝒪) Q R)).map i).hom
          ((TensorProduct.assoc ((ringPresheaf 𝒪).obj U)
              (P.obj U) (Q.obj U) (R.obj U)) (p ⊗ₜ q ⊗ₜ r))
      refine Eq.trans (TensorProduct.assoc_tmul (R := (ringPresheaf 𝒪).obj V)
        (M := P.obj V) (N := Q.obj V) (P := R.obj V) _ _ _) ?_
      exact congrArg
        (fun t ↦ (P.map i).hom p ⊗ₜ[(ringPresheaf 𝒪).obj V] t)
        (PresheafOfModules.tensorObj_restrictₛₗ_tmul (O := 𝒪) (F := Q) (G := R) i q r).symm
  | add x y hx hy =>
      simp only [LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply] at hx hy ⊢
      rw [TensorProduct.add_tmul]
      simp only [map_add]
      exact congrArg₂ (· + ·) hx hy

private noncomputable def tensorAssocMapInv
    (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
    (P Q R : PresheafOfModules.{z} (ringPresheaf 𝒪)) :
    PresheafOfModules.tensorObj (O := 𝒪) P (PresheafOfModules.tensorObj (O := 𝒪) Q R) ⟶
      PresheafOfModules.tensorObj (O := 𝒪) (PresheafOfModules.tensorObj (O := 𝒪) P Q) R := by
  refine ⟨fun U ↦ ModuleCat.ofHom
    (TensorProduct.assoc ((ringPresheaf 𝒪).obj U)
      (P.obj U) (Q.obj U) (R.obj U)).symm.toLinearMap, ?_⟩
  intro U V i
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  ext p x
  induction x using TensorProduct.inductionOn with
  | tmul q r =>
      change (TensorProduct.assoc ((ringPresheaf 𝒪).obj V)
          (P.obj V) (Q.obj V) (R.obj V)).symm
          ((P.map i).hom p ⊗ₜ
            (((PresheafOfModules.tensorObj (O := 𝒪) Q R).map i).hom (q ⊗ₜ r))) =
        ((PresheafOfModules.tensorObj (O := 𝒪)
            (PresheafOfModules.tensorObj (O := 𝒪) P Q) R).map i).hom
          ((TensorProduct.assoc ((ringPresheaf 𝒪).obj U)
              (P.obj U) (Q.obj U) (R.obj U)).symm (p ⊗ₜ (q ⊗ₜ r)))
      refine Eq.trans (TensorProduct.assoc_symm_tmul ((P.map i).hom p) ((Q.map i).hom q)
        ((R.map i).hom r)) ?_
      exact congrArg (fun t ↦ ((PresheafOfModules.tensorObj (O := 𝒪)
          (PresheafOfModules.tensorObj (O := 𝒪) P Q) R).map i).hom t)
        (TensorProduct.assoc_symm_tmul p q r).symm
  | add x y hx hy =>
      simp only [map_add, hx, hy]

private theorem tensorAssocMap_comp_inv
    (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
    (P Q R : PresheafOfModules.{z} (ringPresheaf 𝒪)) :
    tensorAssocMap 𝒪 P Q R ≫ tensorAssocMapInv 𝒪 P Q R = 𝟙 _ := by
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  ext x r
  induction x using TensorProduct.inductionOn with
  | tmul p q =>
      change (TensorProduct.assoc ((ringPresheaf 𝒪).obj U)
          (P.obj U) (Q.obj U) (R.obj U)).symm
          ((TensorProduct.assoc ((ringPresheaf 𝒪).obj U)
              (P.obj U) (Q.obj U) (R.obj U)) (p ⊗ₜ q ⊗ₜ r)) = p ⊗ₜ q ⊗ₜ r
      rw [TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul]
  | add x y hx hy =>
      simp only [LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply] at hx hy ⊢
      rw [TensorProduct.add_tmul]
      simp only [map_add]
      exact congrArg₂ (· + ·) hx hy

private theorem tensorAssocMapInv_comp
    (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
    (P Q R : PresheafOfModules.{z} (ringPresheaf 𝒪)) :
    tensorAssocMapInv 𝒪 P Q R ≫ tensorAssocMap 𝒪 P Q R = 𝟙 _ := by
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  ext p x
  induction x using TensorProduct.inductionOn with
  | tmul q r =>
      change (TensorProduct.assoc ((ringPresheaf 𝒪).obj U)
          (P.obj U) (Q.obj U) (R.obj U))
          ((TensorProduct.assoc ((ringPresheaf 𝒪).obj U)
              (P.obj U) (Q.obj U) (R.obj U)).symm (p ⊗ₜ (q ⊗ₜ r))) = p ⊗ₜ (q ⊗ₜ r)
      rw [TensorProduct.assoc_symm_tmul, TensorProduct.assoc_tmul]
  | add x y hx hy =>
      simp only [LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply] at hx hy ⊢
      rw [TensorProduct.tmul_add]
      simp only [map_add]
      exact congrArg₂ (· + ·) hx hy

private noncomputable def tensorAssocIso
    (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
    (P Q R : PresheafOfModules.{z} (ringPresheaf 𝒪)) :
    PresheafOfModules.tensorObj (O := 𝒪) (PresheafOfModules.tensorObj (O := 𝒪) P Q) R ≅
      PresheafOfModules.tensorObj (O := 𝒪) P
        (PresheafOfModules.tensorObj (O := 𝒪) Q R) where
  hom := tensorAssocMap 𝒪 P Q R
  inv := tensorAssocMapInv 𝒪 P Q R
  hom_inv_id := tensorAssocMap_comp_inv 𝒪 P Q R
  inv_hom_id := tensorAssocMapInv_comp 𝒪 P Q R

private theorem tensorAssocMap_naturality
    (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
    {P P' Q Q' R R' : PresheafOfModules.{z} (ringPresheaf 𝒪)}
    (f : P ⟶ P') (g : Q ⟶ Q') (h : R ⟶ R') :
    PresheafOfModules.tensorHom (O := 𝒪) (PresheafOfModules.tensorHom (O := 𝒪) f g) h ≫
        tensorAssocMap 𝒪 P' Q' R' =
      tensorAssocMap 𝒪 P Q R ≫
        PresheafOfModules.tensorHom (O := 𝒪) f (PresheafOfModules.tensorHom (O := 𝒪) g h) := by
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  ext x r
  induction x using TensorProduct.inductionOn with
  | tmul p q =>
      change TensorProduct.assoc _ _ _ _
          (((TensorProduct.map (f.app U).hom (g.app U).hom) (p ⊗ₜ q)) ⊗ₜ
            (h.app U).hom r) =
        TensorProduct.map (f.app U).hom
          (TensorProduct.map (g.app U).hom (h.app U).hom)
            (TensorProduct.assoc _ _ _ _ (p ⊗ₜ q ⊗ₜ r))
      rw [TensorProduct.map_tmul]
      simp [TensorProduct.assoc_tmul]
  | add x y hx hy =>
      simp only [LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply] at hx hy ⊢
      rw [TensorProduct.add_tmul]
      simp only [map_add]
      exact congrArg₂ (· + ·) hx hy

private noncomputable def sheafTensorAssocIsoZ
    (O : Sheaf J CommRingCat.{w})
    (P Q R : PresheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj) :
    (DCAG.SheafOfModules.Tensor.sheafification O).obj
        (PresheafOfModules.tensorObj (O := O.obj)
          (sheafifiedUnderlyingZ O (PresheafOfModules.tensorObj (O := O.obj) P Q)) R) ≅
      (DCAG.SheafOfModules.Tensor.sheafification O).obj
        (PresheafOfModules.tensorObj (O := O.obj) P
          (sheafifiedUnderlyingZ O (PresheafOfModules.tensorObj (O := O.obj) Q R))) := by
  let uL := (DCAG.SheafOfModules.Tensor.sheafification O).map
    (PresheafOfModules.tensorHom (O := O.obj)
      (toSheafifyZ O (PresheafOfModules.tensorObj (O := O.obj) P Q)) (𝟙 R))
  let uR := (DCAG.SheafOfModules.Tensor.sheafification O).map
    (PresheafOfModules.tensorHom (O := O.obj) (𝟙 P)
      (toSheafifyZ O (PresheafOfModules.tensorObj (O := O.obj) Q R)))
  have : IsIso uL := isIso_sheafify_map_whiskerRightZ O
    (toSheafifyZ O (PresheafOfModules.tensorObj (O := O.obj) P Q)) R
    (isIso_sheafify_map_toSheafifyZ O (PresheafOfModules.tensorObj (O := O.obj) P Q))
  have : IsIso uR := isIso_sheafify_map_whiskerLeftZ O P
    (toSheafifyZ O (PresheafOfModules.tensorObj (O := O.obj) Q R))
    (isIso_sheafify_map_toSheafifyZ O (PresheafOfModules.tensorObj (O := O.obj) Q R))
  exact (asIso uL).symm ≪≫
    (DCAG.SheafOfModules.Tensor.sheafification O).mapIso (tensorAssocIso O.obj P Q R) ≪≫
      asIso uR

/-- Three commutative squares, the first with invertible vertical sides, give one. -/
private theorem comp_inv_comp_eq_of_commSq {D : Type*} [Category D] {a a' b b' c c' d d' : D}
    {uX : b ⟶ a} {uY : b' ⟶ a'} [hX : IsIso uX] [hY : IsIso uY]
    {s : a ⟶ a'} {r : b ⟶ b'} {aX : b ⟶ c}
    {aY : b' ⟶ c'} {m : c ⟶ c'} {vX : c ⟶ d} {vY : c' ⟶ d'} {t : d ⟶ d'}
    (h₁ : uX ≫ s = r ≫ uY) (h₂ : r ≫ aY = aX ≫ m) (h₃ : m ≫ vY = vX ≫ t) :
    s ≫ inv uY ≫ aY ≫ vY = inv uX ≫ aX ≫ vX ≫ t := by
  rw [IsIso.eq_inv_comp, reassoc_of% h₁, IsIso.hom_inv_id_assoc, reassoc_of% h₂, h₃]

private noncomputable def sheafTensorAssocNatIsoZ
    (O : Sheaf J CommRingCat.{w})
    (G F : _root_.SheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    (DCAG.SheafOfModules.Tensor.sheafTensor O).flip.obj G ⋙
        (DCAG.SheafOfModules.Tensor.sheafTensor O).flip.obj F ≅
      (DCAG.SheafOfModules.Tensor.sheafTensor O).flip.obj
        (((DCAG.SheafOfModules.Tensor.sheafTensor O).flip.obj F).obj G) := by
  refine NatIso.ofComponents (fun X ↦ sheafTensorAssocIsoZ O X.val G.val F.val) ?_
  intro X Y f
  let S := DCAG.SheafOfModules.Tensor.sheafification O
  have hL := sheafify_unit_whiskerRight_natural O
    (PresheafOfModules.tensorHom (O := O.obj) f.val (𝟙 G.val)) F.val
  have hAssoc := ((CommSq.mk ((tensorAssocMap_naturality O.obj f.val (𝟙 G.val) (𝟙 F.val)).trans
    (congrArg (fun k ↦ tensorAssocMap O.obj X.val G.val F.val ≫
      PresheafOfModules.tensorHom (O := O.obj) f.val k)
        (PresheafOfModules.tensorHom_id (O := O.obj) G.val F.val)))).map S).w
  have hR := ((CommSq.mk (tensorHom_interchange O.obj f.val
    (toSheafifyZ O (PresheafOfModules.tensorObj (O := O.obj) G.val F.val)))).map S).w
  have hX := isIso_sheafify_map_whiskerRightZ O _ F.val (isIso_sheafify_map_toSheafifyZ O
    (PresheafOfModules.tensorObj (O := O.obj) X.val G.val))
  have hY := isIso_sheafify_map_whiskerRightZ O _ F.val (isIso_sheafify_map_toSheafifyZ O
    (PresheafOfModules.tensorObj (O := O.obj) Y.val G.val))
  exact comp_inv_comp_eq_of_commSq (hX := hX) (hY := hY) hL hAssoc hR

end AssociatorConstruction

variable {C : Type u} [Category.{v} C]
  {J : GrothendieckTopology C}
  [J.WEqualsLocallyBijective AddCommGrpCat.{z}]
  [HasWeakSheafify J AddCommGrpCat.{z}]

/-- The tensor product of two flat sheaves of modules is flat. -/
@[stacks 0G6Q]
lemma isFlat_tensor {O : Sheaf J CommRingCat.{w}}
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
    (G F : _root_.SheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf O))
    (hG : AlgebraicGeometry.SheafOfModules.IsFlat G)
    (hF : AlgebraicGeometry.SheafOfModules.IsFlat F) :
    AlgebraicGeometry.SheafOfModules.IsFlat
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, z, z} O).flip.obj F).obj G) := by
  let SG := (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, z, z} O).flip.obj G
  let SF := (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, z, z} O).flip.obj F
  change exactFunctor _ _ SG at hG
  change exactFunctor _ _ SF at hF
  rw [exactFunctor_iff] at hG hF
  obtain ⟨_, _⟩ := hG
  obtain ⟨_, _⟩ := hF
  have hComp : exactFunctor _ _ (SG ⋙ SF) := by
    rw [exactFunctor_iff]
    exact ⟨comp_preservesFiniteLimits SG SF,
      comp_preservesFiniteColimits SG SF⟩
  change exactFunctor _ _
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, z, z} O).flip.obj (SF.obj G))
  exact (exactFunctor _ _).prop_of_iso
    (sheafTensorAssocNatIsoZ O G F) hComp

end DCAG.SheafOfModules.FlatTensor
