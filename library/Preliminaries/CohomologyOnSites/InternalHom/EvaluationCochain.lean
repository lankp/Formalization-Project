/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/EvaluationCochain.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.EvaluatingSections

/-!
# Evaluation of sections of internal Hom complexes on a ringed site

Let `K`, `L`, `M` be complexes of modules on a ringed site. A local section `φ` of `SheafHom(L, M)`
of degree `t` and a local section `k` of `K` of degree `r` define a section of
`SheafHom(SheafHom(K, L), M)` of degree `t + r`. It sends a section `ψ` of `SheafHom(K, L)` of
degree `s` to `(-1) ^ (r - (r + s) r) φ(ψ(k))`.

## Main definitions

* `AlgebraicGeometry.RingedSite.evaluationCochain`: the cochain defined by `φ` and `k`.
* `AlgebraicGeometry.RingedSite.evaluationSection`: the section of `SheafHom(SheafHom(K, L), M)`.

## Main results

* `AlgebraicGeometry.RingedSite.evaluationSection_applyOver`: the values of the section.
* `AlgebraicGeometry.RingedSite.evaluationSection_restrict`: compatibility with restriction.

## References

* [Stacks Project, Tag 0A92](https://stacks.math.columbia.edu/tag/0A92)
* [Stacks Project, Tag 0A60](https://stacks.math.columbia.edu/tag/0A60)
-/

@[expose] public noncomputable section

open CategoryTheory CochainComplex.HomComplex DCAG.SheafOfModules.Tensor Opposite

universe u

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u})
  {K L M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}

/-- The cochain from `SheafHom(K, L)|_U` to `M|_U` defined by a section `φ` of `SheafHom(L, M)` of
degree `t` and a section `k` of `K` of degree `r`: evaluation at `k` followed by `φ`, with the
Koszul sign. -/
def evaluationCochain (U : X.C) (t r n : ℤ) (h : t + r = n)
    (φ : ((sheafHomComplex X L M).obj.X t).val.obj (op U)) (k : (K.X r).val.obj (op U)) :
    Cochain (restrictComplex X (sheafHomComplex X K L).obj U) (restrictComplex X M U) n :=
  Cochain.mk fun s p hsp ↦
    (r + (-(r + s)) * r).negOnePow •
      (evaluateHomSectionMap X (sheafHomComplex X K L) U s r (r + s) rfl k ≫
        ((sheafHomComplex X L M).sectionsEquiv U t φ).v (r + s) p (by lia))

/-- The values of `evaluationCochain`. -/
lemma evaluationCochain_app (U : X.C) (W : (Over U)ᵒᵖ) (t r n s a p : ℤ) (h : t + r = n)
    (hra : r + s = a) (hap : a + t = p)
    (φ : ((sheafHomComplex X L M).obj.X t).val.obj (op U)) (k : (K.X r).val.obj (op U))
    (ψ : ((sheafHomComplex X K L).obj.X s).val.obj (op W.unop.left)) :
    ((evaluationCochain X U t r n h φ k).v s p (by lia)).val.app W ψ =
      (r + (-a) * r).negOnePow •
        applyHomSectionOver X (sheafHomComplex X L M) U W.unop.left W.unop.hom t a p hap φ
          (applyHomSection X (sheafHomComplex X K L) W.unop.left s r a hra ψ
            ((K.X r).val.map W.unop.hom.op k)) := by
  subst hra
  let ψ' : ((restrictComplex X (sheafHomComplex X K L).obj U).X s).val.obj W := ψ
  refine (units_zsmul_val_app_apply _ _ W ψ').trans (congrArg _ ?_)
  refine (comp_val_app_apply _ _ W ψ').trans ?_
  exact congrArg _ (evaluateHomSectionMap_app X (sheafHomComplex X K L) U W s r (r + s) rfl k ψ)

/-- The section of `SheafHom(SheafHom(K, L), M)` of degree `n = t + r` whose cochain is
`evaluationCochain`. -/
def evaluationSection (U : X.C) (t r n : ℤ) (h : t + r = n)
    (φ : ((sheafHomComplex X L M).obj.X t).val.obj (op U)) (k : (K.X r).val.obj (op U)) :
    ((sheafHomComplex X (sheafHomComplex X K L).obj M).obj.X n).val.obj (op U) :=
  ((sheafHomComplex X (sheafHomComplex X K L).obj M).sectionsEquiv U n).symm
    (evaluationCochain X U t r n h φ k)

/-- The cochain of `evaluationSection` is `evaluationCochain`. -/
lemma evaluationSection_cochain (U : X.C) (t r n : ℤ) (h : t + r = n)
    (φ : ((sheafHomComplex X L M).obj.X t).val.obj (op U)) (k : (K.X r).val.obj (op U)) :
    (sheafHomComplex X (sheafHomComplex X K L).obj M).sectionsEquiv U n
        (evaluationSection X U t r n h φ k) = evaluationCochain X U t r n h φ k :=
  ((sheafHomComplex X (sheafHomComplex X K L).obj M).sectionsEquiv U n).apply_symm_apply _

/-- The values of `evaluationSection` on sections of `SheafHom(K, L)`. -/
lemma evaluationSection_applyOver (U V : X.C) (i : V ⟶ U) (t r n s a p : ℤ) (h : t + r = n)
    (hra : r + s = a) (hap : a + t = p)
    (φ : ((sheafHomComplex X L M).obj.X t).val.obj (op U)) (k : (K.X r).val.obj (op U))
    (ψ : ((sheafHomComplex X K L).obj.X s).val.obj (op V)) :
    applyHomSectionOver X (sheafHomComplex X (sheafHomComplex X K L).obj M) U V i n s p
        (by lia) (evaluationSection X U t r n h φ k) ψ =
      (r + (-a) * r).negOnePow •
        applyHomSectionOver X (sheafHomComplex X L M) U V i t a p hap φ
          (applyHomSection X (sheafHomComplex X K L) V s r a hra ψ ((K.X r).val.map i.op k)) :=
  (congrArg (fun z : Cochain _ _ n ↦ ((z.v s p (by lia)).val.app (op (Over.mk i))) ψ)
      (evaluationSection_cochain X U t r n h φ k)).trans
    (evaluationCochain_app X U (op (Over.mk i)) t r n s a p h hra hap φ k ψ)

/-- `evaluationSection` is additive in the section of `SheafHom(L, M)`. -/
lemma evaluationSection_add_left (U : X.C) (t r n : ℤ) (h : t + r = n)
    (φ φ' : ((sheafHomComplex X L M).obj.X t).val.obj (op U)) (k : (K.X r).val.obj (op U)) :
    evaluationSection X U t r n h (φ + φ') k =
      evaluationSection X U t r n h φ k + evaluationSection X U t r n h φ' k := by
  refine homSection_ext X _ U n fun s p hsp V i ψ ↦ ?_
  rw [applyHomSectionOver_add_left,
    evaluationSection_applyOver X U V i t r n s (r + s) p h rfl (by lia) (φ + φ') k ψ,
    evaluationSection_applyOver X U V i t r n s (r + s) p h rfl (by lia) φ k ψ,
    evaluationSection_applyOver X U V i t r n s (r + s) p h rfl (by lia) φ' k ψ,
    applyHomSectionOver_add_left, smul_add]

/-- `evaluationSection` is additive in the section of `K`. -/
lemma evaluationSection_add_right (U : X.C) (t r n : ℤ) (h : t + r = n)
    (φ : ((sheafHomComplex X L M).obj.X t).val.obj (op U)) (k k' : (K.X r).val.obj (op U)) :
    evaluationSection X U t r n h φ (k + k') =
      evaluationSection X U t r n h φ k + evaluationSection X U t r n h φ k' := by
  refine homSection_ext X _ U n fun s p hsp V i ψ ↦ ?_
  have hk : applyHomSection X (sheafHomComplex X K L) V s r (r + s) rfl ψ
      ((K.X r).val.map i.op (k + k')) =
        applyHomSection X (sheafHomComplex X K L) V s r (r + s) rfl ψ ((K.X r).val.map i.op k) +
          applyHomSection X (sheafHomComplex X K L) V s r (r + s) rfl ψ ((K.X r).val.map i.op k') :=
    (congrArg _ (map_add ((K.X r).val.map i.op).hom k k')).trans
      (applyHomSection_add_right X _ V s r (r + s) rfl ψ _ _)
  rw [applyHomSectionOver_add_left,
    evaluationSection_applyOver X U V i t r n s (r + s) p h rfl (by lia) φ (k + k') ψ,
    evaluationSection_applyOver X U V i t r n s (r + s) p h rfl (by lia) φ k ψ,
    evaluationSection_applyOver X U V i t r n s (r + s) p h rfl (by lia) φ k' ψ,
    hk, applyHomSectionOver_add_right, smul_add]

/-- `evaluationSection` is `O(U)`-linear in the section of `SheafHom(L, M)`. -/
lemma evaluationSection_smul_left (U : X.C) (t r n : ℤ) (h : t + r = n)
    (c : (ringSheaf X.O).obj.obj (op U))
    (φ : ((sheafHomComplex X L M).obj.X t).val.obj (op U)) (k : (K.X r).val.obj (op U)) :
    evaluationSection X U t r n h (c • φ) k = c • evaluationSection X U t r n h φ k := by
  refine homSection_ext X _ U n fun s p hsp V i ψ ↦ ?_
  rw [applyHomSectionOver_smul_left,
    evaluationSection_applyOver X U V i t r n s (r + s) p h rfl (by lia) (c • φ) k ψ,
    evaluationSection_applyOver X U V i t r n s (r + s) p h rfl (by lia) φ k ψ,
    applyHomSectionOver_smul_left, smul_comm]

/-- `evaluationSection` is `O(U)`-linear in the section of `K`. -/
lemma evaluationSection_smul_right (U : X.C) (t r n : ℤ) (h : t + r = n)
    (c : (ringSheaf X.O).obj.obj (op U))
    (φ : ((sheafHomComplex X L M).obj.X t).val.obj (op U)) (k : (K.X r).val.obj (op U)) :
    evaluationSection X U t r n h φ (c • k) = c • evaluationSection X U t r n h φ k := by
  refine homSection_ext X _ U n fun s p hsp V i ψ ↦ ?_
  have hk : applyHomSection X (sheafHomComplex X K L) V s r (r + s) rfl ψ
      ((K.X r).val.map i.op (c • k)) = (ringSheaf X.O).obj.map i.op c •
        applyHomSection X (sheafHomComplex X K L) V s r (r + s) rfl ψ ((K.X r).val.map i.op k) :=
    (congrArg _ ((K.X r).val.map_smul i.op c k)).trans
      (applyHomSection_smul_right X _ V s r (r + s) rfl ψ _ _)
  rw [applyHomSectionOver_smul_left,
    evaluationSection_applyOver X U V i t r n s (r + s) p h rfl (by lia) φ (c • k) ψ,
    evaluationSection_applyOver X U V i t r n s (r + s) p h rfl (by lia) φ k ψ,
    hk, applyHomSectionOver_smul_right, smul_comm]

/-- `evaluationSection` is compatible with restriction. -/
lemma evaluationSection_restrict (U V : X.C) (i : V ⟶ U) (t r n : ℤ) (h : t + r = n)
    (φ : ((sheafHomComplex X L M).obj.X t).val.obj (op U)) (k : (K.X r).val.obj (op U)) :
    ((sheafHomComplex X (sheafHomComplex X K L).obj M).obj.X n).val.map i.op
        (evaluationSection X U t r n h φ k) =
      evaluationSection X V t r n h (((sheafHomComplex X L M).obj.X t).val.map i.op φ)
        ((K.X r).val.map i.op k) := by
  refine homSection_ext X _ V n fun s p hsp W g ψ ↦ ?_
  have hk : (K.X r).val.map g.op ((K.X r).val.map i.op k) = (K.X r).val.map (g ≫ i).op k := by
    rw [← PresheafOfModules.map_comp_apply, ← op_comp]
  rw [← applyHomSectionOver_restrict_comp X _ U V W i g n s p hsp,
    evaluationSection_applyOver X U W (g ≫ i) t r n s (r + s) p h rfl (by lia) φ k ψ,
    evaluationSection_applyOver X V W g t r n s (r + s) p h rfl (by lia)
      (((sheafHomComplex X L M).obj.X t).val.map i.op φ) ((K.X r).val.map i.op k) ψ, hk]
  exact congrArg _
    (applyHomSectionOver_restrict_comp X (sheafHomComplex X L M) U V W i g t (r + s) p _ φ _)

end AlgebraicGeometry.RingedSite

end
