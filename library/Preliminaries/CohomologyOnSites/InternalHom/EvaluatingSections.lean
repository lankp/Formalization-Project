/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/EvaluatingSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexFunctoriality

/-!
# Evaluation of sections of the internal Hom complex

Let `(C, O)` be a ringed site and `K`, `L` complexes of `O`-modules. A section `f` of
`SheafHom(K, L)ⁿ` over an object `U` is a cochain of degree `n` from `K|_U` to `L|_U`. For a
morphism `V ⟶ U` it carries a section of `Kᵖ` over `V` to a section of `L^{p+n}` over `V`.

## Main definitions

* `AlgebraicGeometry.RingedSite.applyHomSectionOver`: the value of `f` at a section over `V`.
* `AlgebraicGeometry.RingedSite.applyHomSection`: the value of `f` at a section over `U`.
* `AlgebraicGeometry.RingedSite.evaluateHomSectionMap`: the evaluation at a fixed section of `Kᵖ`
  over `U`, as a morphism of modules over the site over `U`.

## Main results

* `AlgebraicGeometry.RingedSite.homSection_ext`: a section is determined by its values.
* `AlgebraicGeometry.RingedSite.applyHomSectionOver_differential`: the Leibniz rule.
* `AlgebraicGeometry.RingedSite.applyHomSectionOver_homMap`: the values of the image of a section
  under `homMap`.

## References

* [Stacks Project, Tag 0A8Z](https://stacks.math.columbia.edu/tag/0A8Z)
* [Stacks Project, Tag 0A92](https://stacks.math.columbia.edu/tag/0A92)
-/

@[expose] public noncomputable section

open CategoryTheory CochainComplex.HomComplex DCAG.SheafOfModules.Tensor Opposite

universe m u v w

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, v, w})
  {K L : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ}

/-- The value of a section `f` of degree `n` over `U` at a section `x` of degree `p` over `V`, for
`i : V ⟶ U`. -/
abbrev applyHomSectionOver (H : SheafHomComplex X K L) (U V : X.C) (i : V ⟶ U) (n p q : ℤ)
    (hpq : p + n = q) (f : (H.obj.X n).val.obj (op U)) (x : (K.X p).val.obj (op V)) :
    (L.X q).val.obj (op V) :=
  ((H.sectionsEquiv U n f).v p q hpq).val.app (op (Over.mk i)) x

/-- The value of a section `f` of degree `n` over `U` at a section `x` of degree `p` over `U`. -/
abbrev applyHomSection (H : SheafHomComplex X K L) (U : X.C) (n p q : ℤ) (hpq : p + n = q)
    (f : (H.obj.X n).val.obj (op U)) (x : (K.X p).val.obj (op U)) : (L.X q).val.obj (op U) :=
  applyHomSectionOver X H U U (𝟙 U) n p q hpq f x

variable (H : SheafHomComplex X K L)

/-- The value of `f` at a section over `W` is the value of the restriction `f|_V`, for
`W ⟶ V ⟶ U`. -/
lemma applyHomSectionOver_restrict_comp (U V W : X.C) (i : V ⟶ U) (g : W ⟶ V) (n p q : ℤ)
    (hpq : p + n = q) (f : (H.obj.X n).val.obj (op U)) (x : (K.X p).val.obj (op W)) :
    applyHomSectionOver X H U W (g ≫ i) n p q hpq f x =
      applyHomSectionOver X H V W g n p q hpq ((H.obj.X n).val.map i.op f) x :=
  H.restrict_natural i n p q hpq f g x

/-- The value of `f` at a section over `V` is the value of the restriction `f|_V`. -/
lemma applyHomSectionOver_restrict (U V : X.C) (i : V ⟶ U) (n p q : ℤ) (hpq : p + n = q)
    (f : (H.obj.X n).val.obj (op U)) (x : (K.X p).val.obj (op V)) :
    applyHomSectionOver X H U V i n p q hpq f x =
      applyHomSection X H V n p q hpq ((H.obj.X n).val.map i.op f) x := by
  simpa using applyHomSectionOver_restrict_comp X H U V V i (𝟙 V) n p q hpq f x

/-- The value of `f` at a restriction `x|_V` is the restriction of its value at `x`. -/
lemma applyHomSectionOver_map (U V : X.C) (i : V ⟶ U) (n p q : ℤ) (hpq : p + n = q)
    (f : (H.obj.X n).val.obj (op U)) (x : (K.X p).val.obj (op U)) :
    applyHomSectionOver X H U V i n p q hpq f ((K.X p).val.map i.op x) =
      (L.X q).val.map i.op (applyHomSection X H U n p q hpq f x) :=
  PresheafOfModules.naturality_apply ((H.sectionsEquiv U n f).v p q hpq).val
    (Over.homMk i (by simp) : Over.mk i ⟶ Over.mk (𝟙 U)).op x

/-- The value is additive in `f`. -/
lemma applyHomSectionOver_add_left (U V : X.C) (i : V ⟶ U) (n p q : ℤ) (hpq : p + n = q)
    (f f' : (H.obj.X n).val.obj (op U)) (x : (K.X p).val.obj (op V)) :
    applyHomSectionOver X H U V i n p q hpq (f + f') x =
      applyHomSectionOver X H U V i n p q hpq f x +
        applyHomSectionOver X H U V i n p q hpq f' x :=
  congrArg (fun z : Cochain _ _ n ↦ ((z.v p q hpq).val.app (op (Over.mk i))) x)
    (map_add (H.sectionsEquiv U n) f f')

/-- The value is additive in `f`. -/
lemma applyHomSection_add_left (U : X.C) (n p q : ℤ) (hpq : p + n = q)
    (f f' : (H.obj.X n).val.obj (op U)) (x : (K.X p).val.obj (op U)) :
    applyHomSection X H U n p q hpq (f + f') x =
      applyHomSection X H U n p q hpq f x + applyHomSection X H U n p q hpq f' x :=
  applyHomSectionOver_add_left X H U U (𝟙 U) n p q hpq f f' x

/-- The value is semilinear in `f`. -/
lemma applyHomSectionOver_smul_left (U V : X.C) (i : V ⟶ U)
    (r : (ringSheaf X.O).obj.obj (op U)) (n p q : ℤ) (hpq : p + n = q)
    (f : (H.obj.X n).val.obj (op U)) (x : (K.X p).val.obj (op V)) :
    applyHomSectionOver X H U V i n p q hpq (r • f) x =
      (ringSheaf X.O).obj.map i.op r •
        applyHomSectionOver X H U V i n p q hpq f x :=
  H.smul_natural U r n p q hpq f i x

/-- The value is `O(U)`-linear in `f`. -/
lemma applyHomSection_smul_left (U : X.C)
    (r : (ringSheaf X.O).obj.obj (op U)) (n p q : ℤ)
    (hpq : p + n = q) (f : (H.obj.X n).val.obj (op U)) (x : (K.X p).val.obj (op U)) :
    applyHomSection X H U n p q hpq (r • f) x =
      r • applyHomSection X H U n p q hpq f x := by
  rw [applyHomSection, applyHomSectionOver_smul_left]
  congr 1
  simp

/-- The value is additive in `x`. -/
lemma applyHomSectionOver_add_right (U V : X.C) (i : V ⟶ U) (n p q : ℤ) (hpq : p + n = q)
    (f : (H.obj.X n).val.obj (op U)) (x x' : (K.X p).val.obj (op V)) :
    applyHomSectionOver X H U V i n p q hpq f (x + x') =
      applyHomSectionOver X H U V i n p q hpq f x +
        applyHomSectionOver X H U V i n p q hpq f x' :=
  map_add _ x x'

/-- The value is linear in `x`. -/
lemma applyHomSectionOver_smul_right (U V : X.C) (i : V ⟶ U) (n p q : ℤ) (hpq : p + n = q)
    (f : (H.obj.X n).val.obj (op U))
    (r : (ringSheaf X.O).obj.obj (op V))
    (x : (K.X p).val.obj (op V)) :
    applyHomSectionOver X H U V i n p q hpq f (r • x) =
      r • applyHomSectionOver X H U V i n p q hpq f x :=
  map_smul _ r x

/-- The value is compatible with signs in `x`. -/
lemma applyHomSectionOver_units_zsmul_right (U V : X.C) (i : V ⟶ U) (n p q : ℤ)
    (hpq : p + n = q) (f : (H.obj.X n).val.obj (op U)) (c : ℤˣ)
    (x : (K.X p).val.obj (op V)) :
    applyHomSectionOver X H U V i n p q hpq f (c • x) =
      c • applyHomSectionOver X H U V i n p q hpq f x :=
  map_zsmul _ (c : ℤ) x

/-- The value is linear in `x`. -/
lemma applyHomSection_smul_right (U : X.C) (n p q : ℤ) (hpq : p + n = q)
    (f : (H.obj.X n).val.obj (op U))
    (r : (ringSheaf X.O).obj.obj (op U))
    (x : (K.X p).val.obj (op U)) :
    applyHomSection X H U n p q hpq f (r • x) = r • applyHomSection X H U n p q hpq f x :=
  map_smul _ r x

/-- The value is additive in `x`. -/
lemma applyHomSection_add_right (U : X.C) (n p q : ℤ) (hpq : p + n = q)
    (f : (H.obj.X n).val.obj (op U)) (x x' : (K.X p).val.obj (op U)) :
    applyHomSection X H U n p q hpq f (x + x') =
      applyHomSection X H U n p q hpq f x + applyHomSection X H U n p q hpq f x' :=
  map_add _ _ _

/-- A section of the internal Hom complex is determined by its values. -/
lemma homSection_ext (U : X.C) (n : ℤ) {f g : (H.obj.X n).val.obj (op U)}
    (h : ∀ (p q : ℤ) (hpq : p + n = q) (V : X.C) (i : V ⟶ U) (x : (K.X p).val.obj (op V)),
      applyHomSectionOver X H U V i n p q hpq f x =
        applyHomSectionOver X H U V i n p q hpq g x) : f = g := by
  refine (H.sectionsEquiv U n).injective (Cochain.ext _ _ fun p q hpq ↦ ?_)
  exact SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W ↦ ModuleCat.hom_ext
    (LinearMap.ext fun x ↦ h p q hpq W.unop.left W.unop.hom x))

/-- `applyHomSectionOver_differential` for `q' = q + 1`, on the restricted complexes. -/
private lemma applyHomSectionOver_differential_aux (U V : X.C) (i : V ⟶ U) (n p q : ℤ)
    (hpq : p + n = q) (f : (H.obj.X n).val.obj (op U))
    (x : ((restrictComplex X K U).X p).val.obj (op (Over.mk i))) :
    ((H.sectionsEquiv U (n + 1) ((H.obj.d n (n + 1)).val.app (op U) f)).v p (q + 1)
          (by lia)).val.app (op (Over.mk i)) x =
      ((restrictComplex X L U).d q (q + 1)).val.app (op (Over.mk i))
          (((H.sectionsEquiv U n f).v p q hpq).val.app (op (Over.mk i)) x) +
        (n + 1).negOnePow •
          ((H.sectionsEquiv U n f).v (p + 1) (q + 1) (by lia)).val.app (op (Over.mk i))
            (((restrictComplex X K U).d p (p + 1)).val.app (op (Over.mk i)) x) := by
  have h := congrArg (fun z : Cochain _ _ (n + 1) ↦
    ((z.v p (q + 1) (by lia)).val.app (op (Over.mk i))) x) (H.sectionsEquiv_d U n (n + 1) f)
  rw [δ_v n (n + 1) rfl _ p (q + 1) (by lia) q (p + 1) (by lia) rfl] at h
  simp only [add_val_app_apply, units_zsmul_val_app_apply, comp_val_app_apply] at h
  exact h

/-- The Leibniz rule: `(df)(x) = d(f(x)) + (-1)^{n+1} f(dx)` for a section `f` of degree `n`. -/
lemma applyHomSectionOver_differential (U V : X.C) (i : V ⟶ U) (n p q q' : ℤ) (hpq : p + n = q)
    (hqq' : q + 1 = q') (f : (H.obj.X n).val.obj (op U)) (x : (K.X p).val.obj (op V)) :
    applyHomSectionOver X H U V i (n + 1) p q' (by lia)
        ((H.obj.d n (n + 1)).val.app (op U) f) x =
      (L.d q q').val.app (op V) (applyHomSectionOver X H U V i n p q hpq f x) +
        (n + 1).negOnePow •
          applyHomSectionOver X H U V i n (p + 1) q' (by lia) f
            ((K.d p (p + 1)).val.app (op V) x) := by
  subst hqq'
  exact applyHomSectionOver_differential_aux X H U V i n p q hpq f x

/-- The value of the image of `s` under `homMap g f` at `x` is `f(s(g(x)))`. -/
lemma applyHomSectionOver_homMap
    {K' L' : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ}
    (g : K' ⟶ K) (f : L ⟶ L') (U V : X.C) (i : V ⟶ U) (n p q : ℤ) (hpq : p + n = q)
    (s : ((sheafHomComplex X K L).obj.X n).val.obj (op U)) (x : (K'.X p).val.obj (op V)) :
    applyHomSectionOver X (sheafHomComplex X K' L') U V i n p q hpq
        (((homMap X g f).f n).val.app (op U) s) x =
      (f.f q).val.app (op V)
        (applyHomSectionOver X (sheafHomComplex X K L) U V i n p q hpq s
          ((g.f p).val.app (op V) x)) :=
  congrArg (fun z ↦ (z.val.app (op (Over.mk i))) x)
    (sectionsIso_homMap_v X g f U n p q hpq s)

/-- The value of the image of `s` under `homMap g f` at `x` is `f(s(g(x)))`. -/
lemma applyHomSection_homMap
    {K' L' : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ}
    (g : K' ⟶ K) (f : L ⟶ L') (U : X.C) (n p q : ℤ) (hpq : p + n = q)
    (s : ((sheafHomComplex X K L).obj.X n).val.obj (op U)) (x : (K'.X p).val.obj (op U)) :
    applyHomSection X (sheafHomComplex X K' L') U n p q hpq
        (((homMap X g f).f n).val.app (op U) s) x =
      (f.f q).val.app (op U)
        (applyHomSection X (sheafHomComplex X K L) U n p q hpq s ((g.f p).val.app (op U) x)) :=
  applyHomSectionOver_homMap X g f U U (𝟙 U) n p q hpq s x

section Fixed

variable {K L : CochainComplex (SheafOfModules.{max u v m} (ringSheaf X.O)) ℤ}
  (H : SheafHomComplex X K L)

/-- The morphism of presheaves of abelian groups of `evaluateHomSectionMap`. -/
def evaluateHomSectionPresheafMap (U : X.C) (n p q : ℤ) (hpq : p + n = q)
    (k : (K.X p).val.obj (op U)) :
    ((SheafOfModules.overFunctor (ringSheaf X.O) U).obj
        (H.obj.X n)).val.presheaf ⟶
      ((SheafOfModules.overFunctor (ringSheaf X.O) U).obj
        (L.X q)).val.presheaf where
  app W := AddCommGrpCat.ofHom
    { toFun := fun ψ ↦ applyHomSection X H W.unop.left n p q hpq ψ
        ((K.X p).val.map W.unop.hom.op k)
      map_zero' := congrArg
        (fun z : Cochain _ _ n ↦
          ((z.v p q hpq).val.app (op (Over.mk (𝟙 W.unop.left))))
            ((K.X p).val.map W.unop.hom.op k))
        (map_zero (H.sectionsEquiv W.unop.left n))
      map_add' := fun ψ ψ' ↦ applyHomSection_add_left X H W.unop.left n p q hpq ψ ψ'
        ((K.X p).val.map W.unop.hom.op k) }
  naturality := by
    intro W Z g
    ext ψ
    have hk : (K.X p).val.map Z.unop.hom.op k =
        (K.X p).val.map g.unop.left.op ((K.X p).val.map W.unop.hom.op k) := by
      rw [← PresheafOfModules.map_comp_apply, ← op_comp, Over.w g.unop]
    change applyHomSection X H Z.unop.left n p q hpq
        ((H.obj.X n).val.map g.unop.left.op ψ)
        ((K.X p).val.map Z.unop.hom.op k) =
      (L.X q).val.map g.unop.left.op
        (applyHomSection X H W.unop.left n p q hpq ψ
          ((K.X p).val.map W.unop.hom.op k))
    rw [← applyHomSectionOver_restrict X H W.unop.left Z.unop.left g.unop.left n p q hpq
      ψ ((K.X p).val.map Z.unop.hom.op k), hk]
    exact applyHomSectionOver_map X H W.unop.left Z.unop.left g.unop.left n p q hpq ψ
      ((K.X p).val.map W.unop.hom.op k)

/-- The morphism `SheafHom(K, L)ⁿ|_U ⟶ L^q|_U` that evaluates sections at a fixed section `k` of
`Kᵖ` over `U`. -/
def evaluateHomSectionMap (U : X.C) (n p q : ℤ) (hpq : p + n = q)
    (k : (K.X p).val.obj (op U)) :
    (SheafOfModules.overFunctor (ringSheaf X.O) U).obj (H.obj.X n) ⟶
      (SheafOfModules.overFunctor (ringSheaf X.O) U).obj (L.X q) :=
  ⟨PresheafOfModules.homMk (evaluateHomSectionPresheafMap.{m} X H U n p q hpq k) (fun W r ψ ↦
    applyHomSection_smul_left X H W.unop.left r n p q hpq ψ
      ((K.X p).val.map W.unop.hom.op k))⟩

/-- `evaluateHomSectionMap` on sections. -/
lemma evaluateHomSectionMap_app (U : X.C) (W : (Over U)ᵒᵖ) (n p q : ℤ) (hpq : p + n = q)
    (k : (K.X p).val.obj (op U))
    (ψ : ((SheafOfModules.overFunctor (ringSheaf X.O) U).obj
      (H.obj.X n)).val.obj W) :
    (evaluateHomSectionMap.{m} X H U n p q hpq k).val.app W ψ =
      applyHomSection X H W.unop.left n p q hpq ψ ((K.X p).val.map W.unop.hom.op k) := rfl

end Fixed

end AlgebraicGeometry.RingedSite

end
