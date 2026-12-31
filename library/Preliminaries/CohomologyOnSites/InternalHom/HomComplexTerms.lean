/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/StrictlyPerfectInternalHomGeneral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexFunctoriality

/-!
# The terms of the internal Hom complex

Let `(C, O)` be a ringed site and let `E` and `F` be complexes of `O`-modules. The term of degree
`n` of `SheafHom(E, F)` is the product over `q : ℤ` of the sheaves `SheafHom(E^{-q}, F^{n-q})`.

## Main definitions

* `AlgebraicGeometry.RingedSite.homDegreeProjection`: the projection of `SheafHom(E, F)^n` to
  `SheafHom(E^{-q}, F^{n-q})`.
* `AlgebraicGeometry.RingedSite.homDegreeIsLimit`: these projections form a product.
* `AlgebraicGeometry.RingedSite.unitOverHomEquiv`: the morphisms `O|_U ⟶ B|_U` are the sections of
  `B` over `U`.

## References

* [Stacks Project, Tag 0A8Z](https://stacks.math.columbia.edu/tag/0A8Z)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex DCAG.SheafOfModules.Tensor
  Opposite

universe m u v w

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, v, w})

/-! ### The product description of the terms -/

/-- The projection of `SheafHom(E, F)^n` to `SheafHom(E^{-q}, F^{n-q})`. -/
def homDegreeProjection (E F : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ) (n q : ℤ) :
    (sheafHomComplex X E F).obj.X n ⟶ internalHomSheaf X (E.X (-q)) (F.X (n - q)) where
  val.app U := ModuleCat.homAddEquiv.symm
    { toFun := fun s ↦
        (((sheafHomComplex X E F).sectionsEquiv U.unop n s).v (-q) (n - q) (by lia)).val
      map_add' := fun a b ↦ congrArg
        (fun c : Cochain (restrictComplex X E U.unop) (restrictComplex X F U.unop) n ↦
          (c.v (-q) (n - q) (by lia)).val)
        (map_add ((sheafHomComplex X E F).sectionsEquiv U.unop n) a b)
      map_smul' := fun r s ↦ PresheafOfModules.hom_ext fun V ↦ ModuleCat.hom_ext <|
        LinearMap.ext fun x ↦ (sheafHomComplex X E F).sectionsEquiv_smul U.unop r n (-q) (n - q)
          (by lia) s V.unop.hom x }
  val.naturality {U V} f := by
    refine ModuleCat.hom_ext <| LinearMap.ext fun s ↦ PresheafOfModules.hom_ext fun W ↦ ?_
    ext x
    exact ((sheafHomComplex X E F).restrict_natural f.unop n (-q) (n - q) (by lia) s W.unop.hom
      x).symm

/-- `homDegreeProjection` on sections is the component of bidegree `(-q, n - q)` of a cochain. -/
lemma homDegreeProjection_val_app_apply
    (E F : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ) (n q : ℤ) (U : X.C)
    (s : ((sheafHomComplex X E F).obj.X n).val.obj (op U)) :
    (homDegreeProjection X E F n q).val.app (op U) s =
      ((AddCommGrpCat.Hom.hom (((sheafHomComplex X E F).sectionsIso U).hom.f n) s).v
        (-q) (n - q) (by lia)).val := rfl

/-- The sections of `SheafHom(A, B)` over `U` are the morphisms `A|_U ⟶ B|_U`. -/
private def internalHomSectionAddEquiv (A B : SheafOfModules.{m} (ringSheaf X.O)) (U : X.C) :
    (internalHomSheaf X A B).val.obj (op U) ≃+ (A.over U ⟶ B.over U) where
  toFun s := ⟨s⟩
  invFun s := s.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Cochains of degree `n` are families of morphisms `E^{-q} ⟶ F^{n-q}`. -/
private def cochainFamilyEquiv {C : Type*} [Category* C] [Preadditive C] (E F : CochainComplex C ℤ)
    (n : ℤ) : Cochain E F n ≃+ (∀ q : ℤ, E.X (-q) ⟶ F.X (n - q)) where
  toFun c q := c.v (-q) (n - q) (by lia)
  invFun f := Cochain.mk fun p q hpq ↦
    (E.XIsoOfEq (neg_neg p)).inv ≫ f (-p) ≫ (F.XIsoOfEq (show n - -p = q by lia)).hom
  left_inv c := by
    ext p q rfl
    have (p' q' : ℤ) (hp : p' = p) (hq : q' = p + n) (h : p' + n = q') :
        (E.XIsoOfEq hp).inv ≫ c.v p' q' h ≫ (F.XIsoOfEq hq).hom = c.v p (p + n) rfl := by
      subst hp hq
      simp
    exact this _ _ _ _ _
  right_inv f := by
    funext q
    have (q' : ℤ) (h : q' = q) (hE : -q' = -q) (hF : n - q' = n - q) :
        (E.XIsoOfEq hE).inv ≫ f q' ≫ (F.XIsoOfEq hF).hom = f q := by
      subst h
      simp
    exact this _ (neg_neg q) _ _
  map_add' _ _ := rfl

/-- The sections of `SheafHom(E, F)^n` over `U` are the families of sections of the sheaves
`SheafHom(E^{-q}, F^{n-q})`. -/
private def homDegreeSectionEquiv (E F : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ)
    (n : ℤ) (U : X.C) :
    ((sheafHomComplex X E F).obj.X n).val.obj (op U) ≃+
      (∀ q : ℤ, (internalHomSheaf X (E.X (-q)) (F.X (n - q))).val.obj (op U)) :=
  ((sheafHomComplex X E F).sectionsEquiv U n).trans <| (cochainFamilyEquiv _ _ n).trans <|
    AddEquiv.piCongrRight fun q ↦ (internalHomSectionAddEquiv X (E.X (-q)) (F.X (n - q)) U).symm

/-- The projections `homDegreeProjection` form a product. -/
@[no_expose]
def homDegreeIsLimit (E F : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ) (n : ℤ) :
    IsLimit (Fan.mk ((sheafHomComplex X E F).obj.X n) (homDegreeProjection X E F n)) := by
  have := (SheafOfModules.fullyFaithfulForget.{max u v m} (ringSheaf X.O)).full
  have := (SheafOfModules.fullyFaithfulForget.{max u v m} (ringSheaf X.O)).faithful
  apply isLimitOfReflects (SheafOfModules.forget (ringSheaf X.O))
  refine PresheafOfModules.evaluationJointlyReflectsLimits _ _ fun U ↦ ?_
  let e : ((sheafHomComplex X E F).obj.X n).val.obj U ≃ₗ[(ringSheaf X.O).obj.obj U]
      ∀ q : ℤ, (internalHomSheaf X (E.X (-q)) (F.X (n - q))).val.obj U :=
    { __ := homDegreeSectionEquiv X E F n U.unop
      map_smul' := fun r s ↦ funext fun q ↦
        ((homDegreeProjection X E F n q).val.app U).hom.map_smul r s }
  refine (isLimitMapConeFanMkEquiv (SheafOfModules.forget (ringSheaf X.O) ⋙
    PresheafOfModules.evaluation (ringSheaf X.O).obj U) _ (homDegreeProjection X E F n)).symm ?_
  exact (ModuleCat.productConeIsLimit _).ofIsoLimit (Cone.ext e.toModuleIso fun q ↦ rfl).symm

/-- Morphisms into `SheafHom(E, B)^n` with the same composites with all projections are equal. -/
lemma homDegree_hom_ext {T : SheafOfModules.{max u v m} (ringSheaf X.O)}
    {E B : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ} (n : ℤ)
    (f g : T ⟶ (sheafHomComplex X E B).obj.X n)
    (h : ∀ q, f ≫ homDegreeProjection X E B n q = g ≫ homDegreeProjection X E B n q) :
    f = g :=
  Fan.IsLimit.hom_ext (homDegreeIsLimit X E B n) f g h

/-- `SheafHom(A, B) = 0` if `A = 0`. -/
theorem internalHomSheaf_isZero_of_isZero {A B : SheafOfModules.{m} (ringSheaf X.O)}
    (hA : IsZero A) : IsZero (internalHomSheaf X A B) := by
  apply (IsZero.iff_id_eq_zero _).2
  ext U s
  have hz := (SheafOfModules.overFunctor (ringSheaf X.O) U.unop).map_isZero hA
  exact congrArg SheafOfModules.Hom.val (hz.eq_of_src (⟨s⟩ : A.over U.unop ⟶ B.over U.unop)
    ⟨(0 : (internalHomSheaf X A B).val.obj U)⟩)

/-- `SheafHom(E, L) = 0` if `E = 0`. -/
theorem sheafHomComplex_isZero_of_isZero
    {E : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ} (hE : IsZero E)
    (L : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ) :
    IsZero (sheafHomComplex X E L).obj := by
  rw [IsZero.iff_id_eq_zero, ← homMap_id, hE.eq_of_src (𝟙 E) 0]
  exact HomologicalComplex.hom_ext _ _ fun n ↦ homDegreeMap_zero_left X _ n

/-! ### Precomposition on internal Hom sheaves -/

section Pre

variable {A B C D : SheafOfModules.{m} (ringSheaf X.O)}

/-- Precomposition with the identity is the identity. -/
lemma internalHomPre_id : internalHomPre X (C := C) (𝟙 A) = 𝟙 (internalHomSheaf X A C) := by
  ext U a
  rfl

/-- `homDegreeProjection` carries `homDegreeMap` to precomposition with the components. -/
@[reassoc]
lemma homDegreeMap_homDegreeProjection
    {E E' B : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ} (k : ∀ p, E'.X p ⟶ E.X p)
    (n q : ℤ) :
    homDegreeMap X k (fun p ↦ 𝟙 (B.X p)) n ≫ homDegreeProjection X E' B n q =
      homDegreeProjection X E B n q ≫ internalHomPre X (k (-q)) := by
  ext U s
  rw [comp_val_app_apply, comp_val_app_apply]
  exact congrArg (fun c : Cochain (restrictComplex X E' U.unop) (restrictComplex X B U.unop) n ↦
      (c.v (-q) (n - q) (by lia)).val)
    (sectionsEquiv_homDegreeMap X k (fun p ↦ 𝟙 (B.X p)) n U.unop s)

/-- `homDegreeProjection` carries `homMap k (𝟙 B)` to precomposition with the components of `k`. -/
@[reassoc]
lemma homDegreeProjection_homMap {E E' : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ}
    (k : E' ⟶ E) (B : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ) (n q : ℤ) :
    (homMap X k (𝟙 B)).f n ≫ homDegreeProjection X E' B n q =
      homDegreeProjection X E B n q ≫ internalHomPre X (k.f (-q)) :=
  homDegreeMap_homDegreeProjection X k.f n q

end Pre

/-! ### Morphisms out of the structure sheaf -/

/-- The morphisms `O|_U ⟶ B|_U` are the sections of `B` over `U`, by the image of `1`. -/
def unitOverHomEquiv (B : SheafOfModules.{w} (ringSheaf X.O)) (U : X.C) :
    ((SheafOfModules.unit (ringSheaf X.O)).over U ⟶ B.over U) ≃ B.val.obj (op U) where
  toFun φ := (φ.val.app (op (Over.mk (𝟙 U)))) (1 : (ringSheaf X.O).obj.obj (op U))
  invFun b := (B.over U).unitHomEquiv.symm <|
    (B.over U).val.sectionsMk (fun V ↦ B.val.map V.unop.hom.op b) fun V W g ↦ by
      refine (PresheafOfModules.map_comp_apply B.val V.unop.hom.op g.unop.left.op b).symm.trans ?_
      rw [← op_comp, Over.w g.unop]
  left_inv φ := by
    apply (B.over U).unitHomEquiv.injective
    rw [Equiv.apply_symm_apply]
    refine PresheafOfModules.sections_ext _ _ fun V ↦ ?_
    refine (PresheafOfModules.naturality_apply φ.val
      (show V.unop ⟶ Over.mk (𝟙 U) from Over.homMk V.unop.hom (by simp)).op
      (1 : (ringSheaf X.O).obj.obj (op U))).symm.trans ?_
    exact congrArg (φ.val.app V) (map_one ((ringSheaf X.O).obj.map V.unop.hom.op).hom)
  right_inv b := (congrArg (fun s : (B.over U).sections ↦ s.val (op (Over.mk (𝟙 U))))
    ((B.over U).unitHomEquiv.apply_symm_apply _)).trans (by
      refine (congrArg (fun g ↦ B.val.map g b) op_id).trans ?_
      rw [B.val.map_id]
      rfl)

end AlgebraicGeometry.RingedSite

end
