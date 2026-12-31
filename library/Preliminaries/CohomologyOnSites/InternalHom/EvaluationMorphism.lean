/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/EvaluationMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.Bifunctor
public import Preliminaries.CohomologyOnSites.InternalHom.EvaluationCochain
public import Preliminaries.CohomologyOnSites.TensorComplex.TotalComplex
import Preliminaries.Tags.StacksAttribute

/-!
# The evaluation morphism of internal Hom complexes on a ringed site

For complexes `K`, `L`, `M` of modules on a ringed site, evaluation of homogeneous local sections
gives the morphism of complexes `Tot(SheafHom(L, M) ⊗ K) ⟶ SheafHom(SheafHom(K, L), M)`. It is
functorial in the three complexes.

## Main definitions

* `AlgebraicGeometry.RingedSite.evaluationMap`: the evaluation morphism.

## Main results

* `AlgebraicGeometry.RingedSite.evaluationSection_d`: the Leibniz rule for evaluation.
* `AlgebraicGeometry.RingedSite.evaluationMap_tensorTotalSection`: the values of `evaluationMap` on
  pure tensors.
* `AlgebraicGeometry.RingedSite.evaluationMap_natural`: `evaluationMap` is functorial.

## References

* [Stacks Project, Tag 0A92](https://stacks.math.columbia.edu/tag/0A92)
* [Stacks Project, Tag 0A8Z](https://stacks.math.columbia.edu/tag/0A8Z)
* [Stacks Project, Tag 0A60](https://stacks.math.columbia.edu/tag/0A60)
-/

@[expose] public noncomputable section

open CategoryTheory CochainComplex.HomComplex DCAG.SheafOfModules.Tensor MonoidalCategory Opposite

universe u

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u})

attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms

section Sections

variable {K L M :
  CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}

/-- The values of a section of `SheafHom(K, L)` multiplied by a unit of `ℤ`. -/
lemma applyHomSectionOver_units_zsmul_left (H : SheafHomComplex X K L) (U V : X.C) (i : V ⟶ U)
    (n p q : ℤ) (hpq : p + n = q) (c : ℤˣ) (f : (H.obj.X n).val.obj (op U))
    (x : (K.X p).val.obj (op V)) :
    applyHomSectionOver X H U V i n p q hpq (c • f) x =
      c • applyHomSectionOver X H U V i n p q hpq f x := by
  refine (congrArg (fun z : Cochain _ _ n ↦ ((z.v p q hpq).val.app (op (Over.mk i))) x)
    (map_zsmul_unit (H.sectionsEquiv U n) c f)).trans ?_
  rw [Cochain.units_smul_v]
  exact units_zsmul_val_app_apply ((H.sectionsEquiv U n f).v p q hpq) c
    (op (Over.mk i)) x

/-- The Leibniz rule for the values of a section of `SheafHom(K, L)`. -/
lemma applyHomSection_differential (H : SheafHomComplex X K L) (U : X.C) (n p q q' : ℤ)
    (hpq : p + n = q) (hqq' : q + 1 = q') (f : (H.obj.X n).val.obj (op U))
    (x : (K.X p).val.obj (op U)) :
    applyHomSection X H U (n + 1) p q' (by lia)
        ((H.obj.d n (n + 1)).val.app (op U) f) x =
      (L.d q q').val.app (op U) (applyHomSection X H U n p q hpq f x) +
        (n + 1).negOnePow • applyHomSection X H U n (p + 1) q' (by lia) f
          ((K.d p (p + 1)).val.app (op U) x) :=
  applyHomSectionOver_differential X H U U (𝟙 U) n p q q' hpq hqq' f x

/-- The sign of `evaluationSection_d` for the differential of `φ`. -/
private lemma negOnePow_evaluation_left {t r n : ℤ} (h : t + r = n) (s : ℤ) :
    (n + 1).negOnePow * (r + -(r + s + 1) * r).negOnePow =
      (r + -(r + s) * r).negOnePow * (t + 1).negOnePow := by
  rw [← Int.negOnePow_add, ← Int.negOnePow_add, ← h]
  ring_nf

/-- The sign of `evaluationSection_d` for the differential of `k`. -/
private lemma negOnePow_evaluation_right {t r n : ℤ} (h : t + r = n) (s : ℤ) :
    (n + 1).negOnePow * ((r + -(r + s + 1) * r).negOnePow * (s + 1).negOnePow) =
      t.negOnePow * (r + 1 + -(r + s + 1) * (r + 1)).negOnePow := by
  rw [← Int.negOnePow_add, ← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_eq_iff, ← h]
  exact ⟨r + s + 1, by ring⟩

/-- The Leibniz rule for evaluation. -/
lemma evaluationSection_d (U : X.C) (t r n n' : ℤ) (h : t + r = n) (hn' : n + 1 = n')
    (φ : ((sheafHomComplex X L M).obj.X t).val.obj (op U)) (k : (K.X r).val.obj (op U)) :
    ((sheafHomComplex X (sheafHomComplex X K L).obj M).obj.d n n').val.app (op U)
        (evaluationSection X U t r n h φ k) =
      evaluationSection X U (t + 1) r n' (by lia)
          (((sheafHomComplex X L M).obj.d t (t + 1)).val.app (op U) φ) k +
        t.negOnePow • evaluationSection X U t (r + 1) n' (by lia) φ
          ((K.d r (r + 1)).val.app (op U) k) := by
  subst hn'
  refine homSection_ext X (sheafHomComplex X (sheafHomComplex X K L).obj M) U (n + 1)
    fun s p hsp V i ψ ↦ ?_
  rw [applyHomSectionOver_differential X (sheafHomComplex X (sheafHomComplex X K L).obj M)
      U V i n s (s + n) p rfl (by lia) (evaluationSection X U t r n h φ k) ψ,
    evaluationSection_applyOver X U V i t r n s (r + s) (s + n) h rfl (by lia) φ k ψ,
    evaluationSection_applyOver X U V i t r n (s + 1) (r + s + 1) p h (by lia) (by lia)
      φ k _,
    applyHomSectionOver_add_left, applyHomSectionOver_units_zsmul_left,
    evaluationSection_applyOver X U V i (t + 1) r (n + 1) s (r + s) p (by lia) rfl
      (by lia) _ k ψ,
    evaluationSection_applyOver X U V i t (r + 1) (n + 1) s (r + s + 1) p (by lia)
      (by lia) (by lia) φ _ ψ,
    map_zsmul_unit,
    applyHomSectionOver_differential X (sheafHomComplex X L M) U V i t (r + s) (s + n) p
      (by lia) (by lia) φ _,
    applyHomSection_differential X (sheafHomComplex X K L) V s r (r + s) (r + s + 1) rfl rfl
      ψ ((K.X r).val.map i.op k),
    applyHomSectionOver_add_right, applyHomSectionOver_units_zsmul_right,
    ← PresheafOfModules.naturality_apply (K.d r (r + 1)).val i.op k]
  simp only [smul_add, smul_smul, negOnePow_evaluation_left h, negOnePow_evaluation_right h]
  abel

/-- Evaluation of homogeneous local sections as a morphism from the tensor product of presheaves of
modules. -/
def evaluationTensorMap (t r n : ℤ) (hn : t + r = n) :
    (underlyingPresheafComplex X (sheafHomComplex X L M).obj).X t ⊗
        (underlyingPresheafComplex X K).X r ⟶
      (underlyingPresheafComplex X
        (sheafHomComplex X (sheafHomComplex X K L).obj M).obj).X n where
  app U := ModuleCat.MonoidalCategory.tensorLift
    (fun φ k ↦ evaluationSection X U.unop t r n hn φ k)
    (fun φ φ' k ↦ evaluationSection_add_left X U.unop t r n hn φ φ' k)
    (fun c φ k ↦ evaluationSection_smul_left X U.unop t r n hn c φ k)
    (fun φ k k' ↦ evaluationSection_add_right X U.unop t r n hn φ k k')
    (fun c φ k ↦ evaluationSection_smul_right X U.unop t r n hn c φ k)
  naturality {U V} f := by
    refine ModuleCat.MonoidalCategory.tensor_ext fun φ k ↦ ?_
    change evaluationSection X V.unop t r n hn
        (((sheafHomComplex X L M).obj.X t).val.map f φ) ((K.X r).val.map f k) =
      ((sheafHomComplex X (sheafHomComplex X K L).obj M).obj.X n).val.map f
        (evaluationSection X U.unop t r n hn φ k)
    exact (evaluationSection_restrict X U.unop V.unop f.unop t r n hn φ k).symm

/-- The values of `evaluationTensorMap` on pure tensors. -/
lemma evaluationTensorMap_tmul (t r n : ℤ) (hn : t + r = n) (U : X.Cᵒᵖ)
    (φ : ((underlyingPresheafComplex X (sheafHomComplex X L M).obj).X t).obj U)
    (k : ((underlyingPresheafComplex X K).X r).obj U) :
    (evaluationTensorMap X t r n hn).app U
        (φ ⊗ₜ[(ringSheaf X.O).obj.obj U] k) =
      evaluationSection X U.unop t r n hn φ k := rfl

end Sections

section Morphism

variable (K L M :
  CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)

/-- The total complex of the tensor products of presheaves `SheafHom(L, M) ⊗ K`. -/
abbrev evaluationPresheafSource :
    CochainComplex (PresheafOfModules.{u} (ringSheaf X.O).obj) ℤ :=
  tensorTotalPresheaf X (sheafHomComplex X L M).obj K

/-- The component of degree `n` of the evaluation morphism of presheaves. -/
def evaluationPresheafDegree (n : ℤ) :
    (evaluationPresheafSource X K L M).X n ⟶
      (underlyingPresheafComplex X
        (sheafHomComplex X (sheafHomComplex X K L).obj M).obj).X n :=
  HomologicalComplex.mapBifunctorDesc fun t r h ↦ evaluationTensorMap X t r n (by simpa using h)

/-- `evaluationPresheafDegree` on the summands. -/
lemma ι_evaluationPresheafDegree (t r n : ℤ)
    (h : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (t, r) = n) :
    HomologicalComplex.ιMapBifunctor
          (underlyingPresheafComplex X (sheafHomComplex X L M).obj)
          (underlyingPresheafComplex X K)
          (curriedTensor (PresheafOfModules.{u} (ringSheaf X.O).obj))
          (ComplexShape.up ℤ) t r n h ≫
        evaluationPresheafDegree X K L M n =
      evaluationTensorMap X t r n (by simpa using h) :=
  HomologicalComplex.ι_mapBifunctorDesc _ t r h

/-- The evaluation morphism of complexes of presheaves. -/
def evaluationPresheafMap :
    evaluationPresheafSource X K L M ⟶
      underlyingPresheafComplex X
        (sheafHomComplex X (sheafHomComplex X K L).obj M).obj where
  f n := evaluationPresheafDegree X K L M n
  comm' n n' hnn := by
    obtain rfl : n + 1 = n' := hnn
    refine HomologicalComplex.mapBifunctor.hom_ext fun t r htr ↦ ?_
    have htr' : t + r = n := by simpa using htr
    rw [← Category.assoc, ι_evaluationPresheafDegree, ← Category.assoc,
      HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
      HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂,
      HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _ (ComplexShape.up_mk t (t + 1) rfl) r (n + 1)
        (show t + 1 + r = n + 1 by lia),
      HomologicalComplex.mapBifunctor.d₂_eq _ _ _ _ t (ComplexShape.up_mk r (r + 1) rfl) (n + 1)
        (show t + (r + 1) = n + 1 by lia),
      Preadditive.add_comp, Linear.units_smul_comp, Linear.units_smul_comp, Category.assoc,
      Category.assoc, ι_evaluationPresheafDegree, ι_evaluationPresheafDegree]
    have hε₁ : ComplexShape.ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (t, r) = 1 := rfl
    have hε₂ : ComplexShape.ε₂ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (t, r) = t.negOnePow := rfl
    rw [hε₁, hε₂, one_smul]
    refine PresheafOfModules.hom_ext fun U ↦ ?_
    refine ModuleCat.MonoidalCategory.tensor_ext fun φ k ↦ ?_
    simp only [PresheafOfModules.comp_app, PresheafOfModules.add_app, Units.smul_def,
      PresheafOfModules.zsmul_app]
    exact evaluationSection_d X U.unop t r n (n + 1) htr' rfl φ k

/-- The values of `evaluationPresheafMap` on pure tensors. -/
lemma evaluationPresheafMap_tmul (t r n : ℤ) (hn : t + r = n) (U : X.C)
    (φ : ((sheafHomComplex X L M).obj.X t).val.obj (op U))
    (k : (K.X r).val.obj (op U)) :
    ModuleCat.Hom.hom (((evaluationPresheafMap X K L M).f n).app (op U))
        ((HomologicalComplex.ιMapBifunctor
          (underlyingPresheafComplex X (sheafHomComplex X L M).obj)
          (underlyingPresheafComplex X K)
          (curriedTensor (PresheafOfModules.{u} (ringSheaf X.O).obj))
          (ComplexShape.up ℤ)
          t r n (by simpa using hn)).app (op U)
          (φ ⊗ₜ[(ringSheaf X.O).obj.obj (op U)] k)) =
      evaluationSection X U t r n hn φ k :=
  (congrArg (fun f ↦ ModuleCat.Hom.hom (f.app (op U))
      (φ ⊗ₜ[(ringSheaf X.O).obj.obj (op U)] k))
    (ι_evaluationPresheafDegree X K L M t r n (by simpa using hn))).trans
      (evaluationTensorMap_tmul X t r n hn (op U) φ k)

/-- The evaluation morphism `Tot(SheafHom(L, M) ⊗ K) ⟶ SheafHom(SheafHom(K, L), M)`. -/
def evaluationMap :
    tensorTotal X (sheafHomComplex X L M).obj K ⟶
      (sheafHomComplex X (sheafHomComplex X K L).obj M).obj :=
  sheafifyLift X (evaluationPresheafMap X K L M)

/-- The values of `evaluationMap` on pure tensors. -/
lemma evaluationMap_tensorTotalSection (U : X.C) (t r : ℤ)
    (φ : ((sheafHomComplex X L M).obj.X t).val.obj (op U))
    (k : (K.X r).val.obj (op U)) :
    ((evaluationMap X K L M).f (t + r)).val.app (op U)
        (tensorTotalSection X (sheafHomComplex X L M).obj K U t r φ k) =
      evaluationSection X U t r (t + r) rfl φ k :=
  (sheafifyLift_unit_apply X (evaluationPresheafMap X K L M) (t + r) (op U) _).trans
    (evaluationPresheafMap_tmul X K L M t r (t + r) rfl U φ k)

end Morphism

section Functoriality

/-- The unit of the sheafification of presheaves of modules is natural, on sections. -/
lemma sheafification_map_unit_apply
    {P Q : PresheafOfModules.{u} (ringSheaf X.O).obj} (h : P ⟶ Q)
    (U : X.Cᵒᵖ) (x : P.obj U) :
    ((PresheafOfModules.sheafification
      (𝟙 (ringSheaf X.O).obj)).map h).val.app U
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringSheaf X.O).obj)).unit.app P).app U x) =
      ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (ringSheaf X.O).obj)).unit.app Q).app U
        (h.app U x) :=
  (congrArg (fun z ↦ z.app U x)
    ((PresheafOfModules.sheafificationAdjunction
      (𝟙 (ringSheaf X.O).obj)).unit.naturality h)).symm

variable {A A' B B' :
  CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}

/-- Morphisms from the total tensor complex that agree on pure tensors are equal. -/
lemma tensorTotal_hom_ext
    {Z : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    {α β : tensorTotal X A B ⟶ Z}
    (hab : ∀ (U : X.C) (t r : ℤ) (a : (A.X t).val.obj (op U)) (b : (B.X r).val.obj (op U)),
      (α.f (t + r)).val.app (op U) (tensorTotalSection X A B U t r a b) =
        (β.f (t + r)).val.app (op U) (tensorTotalSection X A B U t r a b)) :
    α = β := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  refine ((PresheafOfModules.sheafificationAdjunction
    (𝟙 (ringSheaf X.O).obj)).homEquiv _ _).injective ?_
  refine HomologicalComplex.mapBifunctor.hom_ext fun t r htr ↦ ?_
  obtain rfl : t + r = n := by simpa using htr
  exact PresheafOfModules.hom_ext fun U ↦
    ModuleCat.MonoidalCategory.tensor_ext fun a b ↦ hab U.unop t r a b

/-- The values of `tensorTotalMap` on pure tensors. -/
lemma tensorTotalMap_tensorTotalSection (f : A ⟶ A') (g : B ⟶ B') (U : X.C) (t r : ℤ)
    (a : (A.X t).val.obj (op U)) (b : (B.X r).val.obj (op U)) :
    ((tensorTotalMap X f g).f (t + r)).val.app (op U) (tensorTotalSection X A B U t r a b) =
      tensorTotalSection X A' B' U t r ((f.f t).val.app (op U) a)
        ((g.f r).val.app (op U) b) := by
  let F := (SheafOfModules.forget.{u} (ringSheaf X.O)).mapHomologicalComplex (ComplexShape.up ℤ)
  let T := curriedTensor (PresheafOfModules.{u} (ringSheaf X.O).obj)
  refine (sheafification_map_unit_apply X ((HomologicalComplex.mapBifunctorMap (F.map f) (F.map g) T
    (ComplexShape.up ℤ)).f (t + r)) (op U) _).trans (congrArg _ ?_)
  exact congrArg (fun h : tensorTotalPresheafTerm X A B t r ⟶
      (tensorTotalPresheaf X A' B').X (t + r) ↦ h.app (op U)
        (a ⊗ₜ[(ringSheaf X.O).obj.obj (op U)] b))
    (HomologicalComplex.ι_mapBifunctorMap (F.map f) (F.map g) T (ComplexShape.up ℤ) t r (t + r) rfl)

section Natural

variable {K K' L L' M M' :
  CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}

/-- `evaluationSection` is natural in `K`, `L` and `M`. -/
lemma evaluationSection_homMap (k : K ⟶ K') (l : L' ⟶ L) (m : M ⟶ M') (U : X.C) (t r : ℤ)
    (φ : ((sheafHomComplex X L M).obj.X t).val.obj (op U)) (x : (K.X r).val.obj (op U)) :
    ((homMap X (homMap X k l) m).f (t + r)).val.app (op U)
        (evaluationSection X U t r (t + r) rfl φ x) =
      evaluationSection X U t r (t + r) rfl (((homMap X l m).f t).val.app (op U) φ)
        ((k.f r).val.app (op U) x) := by
  refine homSection_ext X (sheafHomComplex X (sheafHomComplex X K' L').obj M') U (t + r)
    fun s p hsp V i ψ ↦ ?_
  rw [applyHomSectionOver_homMap X (homMap X k l) m U V i (t + r) s p hsp
      (evaluationSection X U t r (t + r) rfl φ x) ψ,
    evaluationSection_applyOver X U V i t r (t + r) s (r + s) p rfl rfl (by lia) φ x _,
    map_zsmul_unit,
    applyHomSection_homMap X k l V s r (r + s) rfl ψ ((K.X r).val.map i.op x),
    PresheafOfModules.naturality_apply (k.f r).val i.op x,
    evaluationSection_applyOver X U V i t r (t + r) s (r + s) p rfl rfl (by lia) _ _ ψ,
    applyHomSectionOver_homMap X l m U V i t (r + s) p (by lia) φ _]

/-- The evaluation morphism is natural in `K`, contravariant in `L` and natural in `M`. -/
@[stacks 0A92 "functoriality in all three complexes"]
theorem evaluationMap_natural (k : K ⟶ K') (l : L' ⟶ L) (m : M ⟶ M') :
    tensorTotalMap X (homMap X l m) k ≫ evaluationMap X K' L' M' =
      evaluationMap X K L M ≫ homMap X (homMap X k l) m := by
  refine tensorTotal_hom_ext X fun U t r φ x ↦ ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, comp_val_app_apply,
    comp_val_app_apply, tensorTotalMap_tensorTotalSection, evaluationMap_tensorTotalSection,
    evaluationMap_tensorTotalSection, evaluationSection_homMap]

end Natural

end Functoriality

end AlgebraicGeometry.RingedSite

end
