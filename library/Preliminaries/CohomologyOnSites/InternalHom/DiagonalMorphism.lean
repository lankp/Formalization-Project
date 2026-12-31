/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DiagonalMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.EvaluationMorphism
import Preliminaries.Tags.StacksAttribute

/-!
# The diagonal morphism `K ⟶ SheafHom(L, Tot(K ⊗ L))`

Let `(C, O)` be a ringed site and let `K` and `L` be complexes of `O`-modules. The diagonal morphism
takes a section `k` to `l ↦ k ⊗ l`.

## Main definitions

* `AlgebraicGeometry.RingedSite.tensorTotalSectionAt`: the section `a ⊗ b` of `Tot(A ⊗ B)`, in a
  degree `c = t + r`.
* `AlgebraicGeometry.RingedSite.diagonalHomSection`: the section `l ↦ k ⊗ l`.
* `AlgebraicGeometry.RingedSite.diagonalMap`: the diagonal morphism.

## Main results

* `AlgebraicGeometry.RingedSite.tensorTotalSectionAt_d`: `d(a ⊗ b) = da ⊗ b + (-1)ᵗ a ⊗ db`.
* `AlgebraicGeometry.RingedSite.diagonalMap_applyHomSection`: the values of the diagonal morphism.

## References

* [Stacks Project, Tag 0A93](https://stacks.math.columbia.edu/tag/0A93)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Opposite CochainComplex.HomComplex
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u})

attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms

/-! ### Restriction of sections -/

/-- The restriction of sections is additive. -/
lemma restrictSection_add {A : SheafOfModules.{u} (ringSheaf X.O)}
    {W V : X.C} (i : V ⟶ W) (x y : A.val.obj (op W)) :
    restrictSection X i (x + y) = restrictSection X i x + restrictSection X i y :=
  map_add _ _ _

/-- The restriction of sections is semilinear. -/
lemma restrictSection_smul {A : SheafOfModules.{u} (ringSheaf X.O)}
    {W V : X.C} (i : V ⟶ W)
    (s : (ringSheaf X.O).obj.obj (op W)) (x : A.val.obj (op W)) :
    restrictSection X i (s • x) =
      (ringSheaf X.O).obj.map i.op s • restrictSection X i x :=
  PresheafOfModules.map_smul A.val i.op s x

/-- The restriction along the identity is the identity. -/
lemma restrictSection_id {A : SheafOfModules.{u} (ringSheaf X.O)}
    {W : X.C} (x : A.val.obj (op W)) : restrictSection X (𝟙 W) x = x := by
  simp [restrictSection]

/-- The restriction along a composition is the composition of the restrictions. -/
lemma restrictSection_comp {A : SheafOfModules.{u} (ringSheaf X.O)}
    {W V V' : X.C} (i : V ⟶ W) (j : V' ⟶ V) (x : A.val.obj (op W)) :
    restrictSection X (j ≫ i) x = restrictSection X j (restrictSection X i x) :=
  PresheafOfModules.map_comp_apply A.val i.op j.op x

/-- A morphism of sheaves of modules commutes with the restriction of sections. -/
lemma restrictSection_natural
    {A B : SheafOfModules.{u} (ringSheaf X.O)} (f : A ⟶ B)
    {W V : X.C} (i : V ⟶ W) (x : A.val.obj (op W)) :
    restrictSection X i (f.val.app (op W) x) = f.val.app (op V) (restrictSection X i x) :=
  (PresheafOfModules.naturality_apply f.val i.op x).symm

/-! ### The sections `a ⊗ b` of the tensor product -/

section PureTensors

variable (A B : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)

/-- The morphism `Aᵗ ⊗ Bʳ ⟶ Tot(A ⊗ B)ᶜ` from the presheaf tensor product, for `t + r = c`. -/
def tensorTotalTmulMap (t r c : ℤ) (h : t + r = c) :
    tensorTotalPresheafTerm X A B t r ⟶ ((tensorTotal X A B).X c).val :=
  ιTensorTotalPresheaf X A B t r c h ≫
    (PresheafOfModules.sheafificationAdjunction
        (𝟙 (ringSheaf X.O).obj)).unit.app
      ((tensorTotalPresheaf X A B).X c)

/-- The section `a ⊗ b` of `Tot(A ⊗ B)ᶜ`, for sections `a` of `Aᵗ` and `b` of `Bʳ` with `t + r = c`.
-/
abbrev tensorTotalSectionAt (U : X.C) (t r c : ℤ) (h : t + r = c)
    (a : (A.X t).val.obj (op U)) (b : (B.X r).val.obj (op U)) :
    ((tensorTotal X A B).X c).val.obj (op U) :=
  (tensorTotalTmulMap X A B t r c h).app (op U)
    (a ⊗ₜ[(ringSheaf X.O).obj.obj (op U)] b)

/-- In degree `t + r` the section `a ⊗ b` is `tensorTotalSection`. -/
lemma tensorTotalSectionAt_self (U : X.C) (t r : ℤ) (a : (A.X t).val.obj (op U))
    (b : (B.X r).val.obj (op U)) :
    tensorTotalSectionAt X A B U t r (t + r) rfl a b = tensorTotalSection X A B U t r a b := rfl

variable {A B}

/-- The section `a ⊗ b` is additive in `a`. -/
lemma tensorTotalSectionAt_add_left (U : X.C) (t r c : ℤ) (h : t + r = c)
    (a a' : (A.X t).val.obj (op U)) (b : (B.X r).val.obj (op U)) :
    tensorTotalSectionAt X A B U t r c h (a + a') b =
      tensorTotalSectionAt X A B U t r c h a b + tensorTotalSectionAt X A B U t r c h a' b :=
  (congrArg _ (TensorProduct.add_tmul a a' b)).trans (map_add _ _ _)

/-- The section `a ⊗ b` is additive in `b`. -/
lemma tensorTotalSectionAt_add_right (U : X.C) (t r c : ℤ) (h : t + r = c)
    (a : (A.X t).val.obj (op U)) (b b' : (B.X r).val.obj (op U)) :
    tensorTotalSectionAt X A B U t r c h a (b + b') =
      tensorTotalSectionAt X A B U t r c h a b + tensorTotalSectionAt X A B U t r c h a b' :=
  (congrArg _ (TensorProduct.tmul_add a b b')).trans (map_add _ _ _)

/-- The section `a ⊗ 0` is zero. -/
lemma tensorTotalSectionAt_zero_right (U : X.C) (t r c : ℤ) (h : t + r = c)
    (a : (A.X t).val.obj (op U)) :
    tensorTotalSectionAt X A B U t r c h a 0 = 0 :=
  (congrArg _ (TensorProduct.tmul_zero _ a)).trans (map_zero _)

/-- The section `a ⊗ b` is linear in `a`. -/
lemma tensorTotalSectionAt_smul_left (U : X.C) (t r c : ℤ) (h : t + r = c)
    (s : (ringSheaf X.O).obj.obj (op U)) (a : (A.X t).val.obj (op U))
    (b : (B.X r).val.obj (op U)) :
    tensorTotalSectionAt X A B U t r c h (s • a) b =
      s • tensorTotalSectionAt X A B U t r c h a b :=
  (congrArg _ (TensorProduct.smul_tmul'
      (R := (ringSheaf X.O).obj.obj (op U)) s a b).symm).trans
    (map_smul _ _ _)

/-- The section `a ⊗ b` is linear in `b`. -/
lemma tensorTotalSectionAt_smul_right (U : X.C) (t r c : ℤ) (h : t + r = c)
    (s : (ringSheaf X.O).obj.obj (op U)) (a : (A.X t).val.obj (op U))
    (b : (B.X r).val.obj (op U)) :
    tensorTotalSectionAt X A B U t r c h a (s • b) =
      s • tensorTotalSectionAt X A B U t r c h a b :=
  (congrArg _ (TensorProduct.tmul_smul
      (R := (ringSheaf X.O).obj.obj (op U)) s a b)).trans
    (map_smul _ _ _)

/-- The restriction of `a ⊗ b` is the tensor product of the restrictions. -/
lemma tensorTotalSectionAt_restrict {U V : X.C} (i : V ⟶ U) (t r c : ℤ) (h : t + r = c)
    (a : (A.X t).val.obj (op U)) (b : (B.X r).val.obj (op U)) :
    restrictSection X i (tensorTotalSectionAt X A B U t r c h a b) =
      tensorTotalSectionAt X A B V t r c h (restrictSection X i a) (restrictSection X i b) :=
  (PresheafOfModules.naturality_apply (tensorTotalTmulMap X A B t r c h) i.op
      (a ⊗ₜ[(ringSheaf X.O).obj.obj (op U)] b)).symm.trans
    (congrArg ((tensorTotalTmulMap X A B t r c h).app (op V))
      (PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul i.op a b))

/-- The section `a ⊗ b` is compatible with integer multiples of `b`. -/
lemma tensorTotalSectionAt_zsmul_right (U : X.C) (t r c : ℤ) (h : t + r = c) (n : ℤ)
    (a : (A.X t).val.obj (op U)) (b : (B.X r).val.obj (op U)) :
    tensorTotalSectionAt X A B U t r c h a (n • b) =
      n • tensorTotalSectionAt X A B U t r c h a b :=
  (congrArg _ (TensorProduct.tmul_smul
      (R := (ringSheaf X.O).obj.obj (op U)) n a b)).trans
    (map_zsmul _ _ _)

/-- The section `a ⊗ b` does not depend on the name of the degree of `b`. -/
lemma tensorTotalSectionAt_congr_right (U : X.C) (t r r' c : ℤ) (h : t + r = c) (e : r' = r)
    (h' : t + r' = c) (a : (A.X t).val.obj (op U)) (b : (B.X r').val.obj (op U)) :
    tensorTotalSectionAt X A B U t r c h a ((B.XIsoOfEq e).hom.val.app (op U) b) =
      tensorTotalSectionAt X A B U t r' c h' a b := by
  subst e
  simp

/-- The section `a ⊗ b` is compatible with signs in `b`. -/
lemma tensorTotalSectionAt_units_smul_right (U : X.C) (t r c : ℤ) (h : t + r = c) (u : ℤˣ)
    (a : (A.X t).val.obj (op U)) (b : (B.X r).val.obj (op U)) :
    tensorTotalSectionAt X A B U t r c h a (u • b) =
      u • tensorTotalSectionAt X A B U t r c h a b := by
  rw [Units.smul_def, Units.smul_def, tensorTotalSectionAt_zsmul_right]

/-- The section `a ⊗ b` does not depend on the name of its degree. -/
lemma tensorTotalSectionAt_XIsoOfEq_inv (U : X.C) (t r c c' : ℤ) (h : t + r = c') (e : c = c')
    (a : (A.X t).val.obj (op U)) (b : (B.X r).val.obj (op U)) :
    ((tensorTotal X A B).XIsoOfEq e).inv.val.app (op U)
        (tensorTotalSectionAt X A B U t r c' h a b) =
      tensorTotalSectionAt X A B U t r c (by lia) a b := by
  subst e
  simp

/-- The morphism `Tot(f ⊗ g)` takes `a ⊗ b` to `f(a) ⊗ g(b)`. -/
lemma tensorTotalMap_tensorTotalSectionAt
    {A' B' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (f : A ⟶ A') (g : B ⟶ B')
    (U : X.C) (t r c : ℤ) (h : t + r = c) (a : (A.X t).val.obj (op U))
    (b : (B.X r).val.obj (op U)) :
    ((tensorTotalMap X f g).f c).val.app (op U) (tensorTotalSectionAt X A B U t r c h a b) =
      tensorTotalSectionAt X A' B' U t r c h ((f.f t).val.app (op U) a)
        ((g.f r).val.app (op U) b) := by
  subst h
  exact tensorTotalMap_tensorTotalSection X f g U t r a b

/-- The multiple of a morphism of presheaves of modules by a sign, over an object. -/
private lemma presheaf_units_zsmul_app
    {P Q : PresheafOfModules.{u} (ringSheaf X.O).obj}
    (f : P ⟶ Q) (n : ℤˣ) (U : X.Cᵒᵖ) : (n • f).app U = (n : ℤ) • f.app U := by
  rw [Units.smul_def]
  exact PresheafOfModules.zsmul_app (n : ℤ) f U

/-- The differential of the presheaf tensor product on `Aᵗ ⊗ Bʳ` is `d ⊗ 1 + (-1)ᵗ (1 ⊗ d)`. -/
lemma ιTensorTotalPresheaf_comp_d (t r c c' : ℤ) (h : t + r = c) (hc : c + 1 = c') :
    ιTensorTotalPresheaf X A B t r c h ≫ (tensorTotalPresheaf X A B).d c c' =
      ((curriedTensor (PresheafOfModules.{u} (ringSheaf X.O).obj)).map
            ((underlyingPresheafComplex X A).d t (t + 1))).app
            ((underlyingPresheafComplex X B).X r) ≫
          ιTensorTotalPresheaf X A B (t + 1) r c' (by lia) +
        t.negOnePow •
          (((curriedTensor
                (PresheafOfModules.{u} (ringSheaf X.O).obj)).obj
                ((underlyingPresheafComplex X A).X t)).map
              ((underlyingPresheafComplex X B).d r (r + 1)) ≫
            ιTensorTotalPresheaf X A B t (r + 1) c' (by lia)) := by
  subst h
  subst hc
  rw [HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
    HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂,
    HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _ (ComplexShape.up_mk t (t + 1) rfl) r
      (t + r + 1) (by simp; lia),
    HomologicalComplex.mapBifunctor.d₂_eq _ _ _ _ t (ComplexShape.up_mk r (r + 1) rfl)
      (t + r + 1) (by simp; lia)]
  have hε₁ : ComplexShape.ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (t, r) = 1 := rfl
  have hε₂ : ComplexShape.ε₂ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (t, r) = t.negOnePow := rfl
  rw [hε₁, hε₂, one_smul]

/-- The differential of `Tot(A ⊗ B)` on `Aᵗ ⊗ Bʳ` is `d ⊗ 1 + (-1)ᵗ (1 ⊗ d)`. -/
lemma tensorTotalTmulMap_comp_d (t r c c' : ℤ) (h : t + r = c) (hc : c + 1 = c') :
    tensorTotalTmulMap X A B t r c h ≫ ((tensorTotal X A B).d c c').val =
      ((curriedTensor (PresheafOfModules.{u} (ringSheaf X.O).obj)).map
            ((underlyingPresheafComplex X A).d t (t + 1))).app
            ((underlyingPresheafComplex X B).X r) ≫
          tensorTotalTmulMap X A B (t + 1) r c' (by lia) +
        t.negOnePow •
          (((curriedTensor
                (PresheafOfModules.{u} (ringSheaf X.O).obj)).obj
                ((underlyingPresheafComplex X A).X t)).map
              ((underlyingPresheafComplex X B).d r (r + 1)) ≫
            tensorTotalTmulMap X A B t (r + 1) c' (by lia)) := by
  have hunit : (PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringSheaf X.O).obj)).unit.app
        ((tensorTotalPresheaf X A B).X c) ≫ ((tensorTotal X A B).d c c').val =
      (tensorTotalPresheaf X A B).d c c' ≫
        (PresheafOfModules.sheafificationAdjunction
            (𝟙 (ringSheaf X.O).obj)).unit.app
          ((tensorTotalPresheaf X A B).X c') :=
    ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (ringSheaf X.O).obj)).unit.naturality
      ((tensorTotalPresheaf X A B).d c c')).symm
  refine Eq.trans (Category.assoc (ιTensorTotalPresheaf X A B t r c h)
    ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (ringSheaf X.O).obj)).unit.app
      ((tensorTotalPresheaf X A B).X c)) ((tensorTotal X A B).d c c').val) ?_
  rw [hunit]
  refine Eq.trans (Category.assoc (ιTensorTotalPresheaf X A B t r c h)
    ((tensorTotalPresheaf X A B).d c c')
    ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (ringSheaf X.O).obj)).unit.app
      ((tensorTotalPresheaf X A B).X c'))).symm ?_
  rw [ιTensorTotalPresheaf_comp_d X t r c c' h hc, Preadditive.add_comp,
    Linear.units_smul_comp, Category.assoc, Category.assoc]
  rfl

/-- The Leibniz rule `d(a ⊗ b) = da ⊗ b + (-1)ᵗ a ⊗ db`. -/
lemma tensorTotalSectionAt_d (U : X.C) (t r c c' : ℤ) (h : t + r = c) (hc : c + 1 = c')
    (a : (A.X t).val.obj (op U)) (b : (B.X r).val.obj (op U)) :
    ((tensorTotal X A B).d c c').val.app (op U) (tensorTotalSectionAt X A B U t r c h a b) =
      tensorTotalSectionAt X A B U (t + 1) r c' (by lia)
          ((A.d t (t + 1)).val.app (op U) a) b +
        t.negOnePow • tensorTotalSectionAt X A B U t (r + 1) c' (by lia) a
          ((B.d r (r + 1)).val.app (op U) b) := by
  have key := congrArg (fun φ : tensorTotalPresheafTerm X A B t r ⟶
      ((tensorTotal X A B).X c').val ↦ φ.app (op U))
    (tensorTotalTmulMap_comp_d X t r c c' h hc)
  rw [PresheafOfModules.add_app, presheaf_units_zsmul_app] at key
  refine Eq.trans (congrArg
    (fun g ↦ (ConcreteCategory.hom g)
      (a ⊗ₜ[(ringSheaf X.O).obj.obj (op U)] b)) key) ?_
  exact LinearMap.add_apply _ _ _

end PureTensors

/-! ### The sections `l ↦ k ⊗ l` -/

section Diagonal

variable {K L : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}

/-- The morphism `l ↦ k ⊗ l` of presheaves of abelian groups over `U`, for a section `k` of `Kⁿ`
over `U`. -/
def diagonalSlicePresheafMap (U : X.C) (n p q : ℤ) (hnpq : n + p = q)
    (k : (K.X n).val.obj (op U)) :
    ((SheafOfModules.overFunctor (ringSheaf X.O) U).obj
        (L.X p)).val.presheaf ⟶
      ((SheafOfModules.overFunctor (ringSheaf X.O) U).obj
        ((tensorTotal X K L).X q)).val.presheaf where
  app W := AddCommGrpCat.ofHom
    { toFun := fun l ↦ tensorTotalSectionAt X K L W.unop.left n p q hnpq
        (restrictSection X W.unop.hom k) l
      map_zero' := tensorTotalSectionAt_zero_right X W.unop.left n p q hnpq _
      map_add' := fun l l' ↦ tensorTotalSectionAt_add_right X W.unop.left n p q hnpq _ l l' }
  naturality := by
    intro W Z g
    ext l
    have hk : restrictSection X Z.unop.hom k =
        restrictSection X g.unop.left (restrictSection X W.unop.hom k) := by
      rw [← restrictSection_comp, Over.w g.unop]
    change tensorTotalSectionAt X K L Z.unop.left n p q hnpq
        (restrictSection X Z.unop.hom k) ((L.X p).val.map g.unop.left.op l) =
      ((tensorTotal X K L).X q).val.map g.unop.left.op
        (tensorTotalSectionAt X K L W.unop.left n p q hnpq
          (restrictSection X W.unop.hom k) l)
    exact (congrArg (fun z ↦ tensorTotalSectionAt X K L Z.unop.left n p q hnpq z
          ((L.X p).val.map g.unop.left.op l)) hk).trans
      (tensorTotalSectionAt_restrict X g.unop.left n p q hnpq
        (restrictSection X W.unop.hom k) l).symm

/-- The morphism `l ↦ k ⊗ l` from `Lᵖ|_U` to `Tot(K ⊗ L)^q|_U`, for a section `k` of `Kⁿ` over `U`.
-/
def diagonalSliceMap (U : X.C) (n p q : ℤ) (hnpq : n + p = q)
    (k : (K.X n).val.obj (op U)) :
    (restrictComplex X L U).X p ⟶ (restrictComplex X (tensorTotal X K L) U).X q :=
  ⟨PresheafOfModules.homMk (diagonalSlicePresheafMap X U n p q hnpq k) (fun W s l ↦
    tensorTotalSectionAt_smul_right X W.unop.left n p q hnpq s _ l)⟩

/-- The cochain `L|_U ⟶ Tot(K ⊗ L)|_U` of degree `n` with `l ↦ k ⊗ l`, for a section `k` of `Kⁿ`
over `U`. -/
def diagonalCochain (U : X.C) (n : ℤ) (k : (K.X n).val.obj (op U)) :
    Cochain (restrictComplex X L U) (restrictComplex X (tensorTotal X K L) U) n :=
  Cochain.mk fun p q hpq ↦ diagonalSliceMap X U n p q (by lia) k

/-- The cochain of `k` takes `l` to `k ⊗ l`. -/
lemma diagonalCochain_app (U : X.C) (n p q : ℤ) (hpq : p + n = q)
    (k : (K.X n).val.obj (op U)) (W : (Over U)ᵒᵖ)
    (l : ((restrictComplex X L U).X p).val.obj W) :
    ((diagonalCochain X U n (L := L) k).v p q hpq).val.app W l =
      tensorTotalSectionAt X K L W.unop.left n p q (by lia)
        (restrictSection X W.unop.hom k) l := rfl

/-- The section `l ↦ k ⊗ l` over `U` of `SheafHom(L, Tot(K ⊗ L))` in degree `n`. -/
def diagonalHomSection (U : X.C) (n : ℤ) (k : (K.X n).val.obj (op U)) :
    ((sheafHomComplex X L (tensorTotal X K L)).obj.X n).val.obj (op U) :=
  ((sheafHomComplex X L (tensorTotal X K L)).sectionsEquiv U n).symm (diagonalCochain X U n k)

/-- The cochain of the section `l ↦ k ⊗ l`. -/
lemma diagonalHomSection_cochain (U : X.C) (n : ℤ) (k : (K.X n).val.obj (op U)) :
    (sheafHomComplex X L (tensorTotal X K L)).sectionsEquiv U n
        (diagonalHomSection X U n k) = diagonalCochain X U n k :=
  ((sheafHomComplex X L (tensorTotal X K L)).sectionsEquiv U n).apply_symm_apply _

/-- The section of `k` takes a section `l` over `V ⟶ U` to `k|_V ⊗ l`. -/
lemma diagonalHomSection_applyOver (U V : X.C) (i : V ⟶ U) (n p q : ℤ) (hpq : p + n = q)
    (k : (K.X n).val.obj (op U)) (l : (L.X p).val.obj (op V)) :
    applyHomSectionOver X (sheafHomComplex X L (tensorTotal X K L)) U V i n p q hpq
        (diagonalHomSection X U n k) l =
      tensorTotalSectionAt X K L V n p q (by lia) (restrictSection X i k) l :=
  (congrArg (fun z : Cochain _ _ n ↦ ((z.v p q hpq).val.app (op (Over.mk i))) l)
      (diagonalHomSection_cochain X U n k)).trans
    (diagonalCochain_app X U n p q hpq k (op (Over.mk i)) l)

/-- The section of `k` takes `l` to `k ⊗ l`. -/
lemma diagonalHomSection_apply (U : X.C) (n p q : ℤ) (hpq : p + n = q)
    (k : (K.X n).val.obj (op U)) (l : (L.X p).val.obj (op U)) :
    applyHomSection X (sheafHomComplex X L (tensorTotal X K L)) U n p q hpq
        (diagonalHomSection X U n k) l =
      tensorTotalSectionAt X K L U n p q (by lia) k l := by
  rw [applyHomSection, diagonalHomSection_applyOver, restrictSection_id]

/-- The section `l ↦ k ⊗ l` is additive in `k`. -/
lemma diagonalHomSection_add (U : X.C) (n : ℤ) (k k' : (K.X n).val.obj (op U)) :
    diagonalHomSection X U n (L := L) (k + k') =
      diagonalHomSection X U n (L := L) k + diagonalHomSection X U n (L := L) k' := by
  refine homSection_ext X (sheafHomComplex X L (tensorTotal X K L)) U n
    fun p q hpq V i l ↦ ?_
  rw [applyHomSectionOver_add_left, diagonalHomSection_applyOver,
    diagonalHomSection_applyOver, diagonalHomSection_applyOver, restrictSection_add,
    tensorTotalSectionAt_add_left]

/-- The section `l ↦ k ⊗ l` is linear in `k`. -/
lemma diagonalHomSection_smul (U : X.C) (n : ℤ)
    (s : (ringSheaf X.O).obj.obj (op U))
    (k : (K.X n).val.obj (op U)) :
    diagonalHomSection X U n (L := L) (s • k) = s • diagonalHomSection X U n (L := L) k := by
  refine homSection_ext X (sheafHomComplex X L (tensorTotal X K L)) U n
    fun p q hpq V i l ↦ ?_
  rw [applyHomSectionOver_smul_left, diagonalHomSection_applyOver,
    diagonalHomSection_applyOver, restrictSection_smul, tensorTotalSectionAt_smul_left]

/-- The section `l ↦ k ⊗ l` is compatible with the restriction of `k`. -/
lemma diagonalHomSection_restrict (U V : X.C) (i : V ⟶ U) (n : ℤ)
    (k : (K.X n).val.obj (op U)) :
    restrictSection X i (diagonalHomSection X U n (L := L) k) =
      diagonalHomSection X V n (restrictSection X i k) := by
  refine homSection_ext X (sheafHomComplex X L (tensorTotal X K L)) V n
    fun p q hpq W g l ↦ ?_
  rw [← applyHomSectionOver_restrict_comp X (sheafHomComplex X L (tensorTotal X K L)) U V W i g
      n p q hpq (diagonalHomSection X U n k) l,
    diagonalHomSection_applyOver, diagonalHomSection_applyOver, restrictSection_comp]

/-- The differential of the section of `k` is the section of `dk`. -/
lemma diagonalHomSection_d (U : X.C) (n : ℤ) (k : (K.X n).val.obj (op U)) :
    ((sheafHomComplex X L (tensorTotal X K L)).obj.d n (n + 1)).val.app (op U)
        (diagonalHomSection X U n k) =
      diagonalHomSection X U (n + 1) ((K.d n (n + 1)).val.app (op U) k) := by
  refine homSection_ext X (sheafHomComplex X L (tensorTotal X K L)) U (n + 1)
    fun p q hpq V i l ↦ ?_
  rw [applyHomSectionOver_differential X (sheafHomComplex X L (tensorTotal X K L)) U V i n p
      (p + n) q rfl (by lia) (diagonalHomSection X U n k) l,
    diagonalHomSection_applyOver, diagonalHomSection_applyOver,
    diagonalHomSection_applyOver,
    tensorTotalSectionAt_d X V n p (p + n) q (by lia) (by lia),
    restrictSection_natural X (K.d n (n + 1)) i k, Int.negOnePow_succ, Units.neg_smul]
  exact add_neg_cancel_right _ _

end Diagonal

/-! ### The diagonal morphism -/

section Morphism

variable (K L : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)

/-- The diagonal morphism in degree `n`. -/
def diagonalHom (n : ℤ) :
    K.X n ⟶ (sheafHomComplex X L (tensorTotal X K L)).obj.X n :=
  ⟨{ app := fun U ↦ ModuleCat.ofHom
      { toFun := fun k ↦ diagonalHomSection X U.unop n k
        map_add' := fun k k' ↦ diagonalHomSection_add X U.unop n k k'
        map_smul' := fun s k ↦ diagonalHomSection_smul X U.unop n s k }
     naturality := by
       rintro ⟨U⟩ ⟨V⟩ ⟨i : V ⟶ U⟩
       exact ModuleCat.hom_ext <| LinearMap.ext fun k ↦
         (diagonalHomSection_restrict X U V i n (L := L) k).symm }⟩

/-- The diagonal morphism `K ⟶ SheafHom(L, Tot(K ⊗ L))`, with `k ↦ (l ↦ k ⊗ l)`. -/
def diagonalMap : K ⟶ (sheafHomComplex X L (tensorTotal X K L)).obj where
  f n := diagonalHom X K L n
  comm' n n' hnn := by
    obtain rfl : n + 1 = n' := hnn
    exact SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun U ↦
      ModuleCat.hom_ext <| LinearMap.ext fun k ↦ diagonalHomSection_d X U.unop n (L := L) k

/-- The diagonal morphism takes `k` to its section `l ↦ k ⊗ l`. -/
lemma diagonalMap_apply (U : X.C) (n : ℤ) (k : (K.X n).val.obj (op U)) :
    ((diagonalMap X K L).f n).val.app (op U) k = diagonalHomSection X U n k := rfl

/-- The value of the image of `k` under the diagonal morphism on `l` is `k ⊗ l`. -/
lemma diagonalMap_applyHomSection (U : X.C) (n p q : ℤ) (hpq : p + n = q)
    (k : (K.X n).val.obj (op U)) (l : (L.X p).val.obj (op U)) :
    applyHomSection X (sheafHomComplex X L (tensorTotal X K L)) U n p q hpq
        (((diagonalMap X K L).f n).val.app (op U) k) l =
      tensorTotalSectionAt X K L U n p q (by lia) k l :=
  diagonalHomSection_apply X U n p q hpq k l

end Morphism

end AlgebraicGeometry.RingedSite

end
