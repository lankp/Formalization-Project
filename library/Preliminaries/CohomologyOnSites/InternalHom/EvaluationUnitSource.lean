/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/EvaluationUnitSource.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomSlice
public import Preliminaries.CohomologyOnSites.InternalHom.TensorTotalUnitRightFactor
public import Preliminaries.CohomologyOnSites.InternalHom.TensorHomInterchangeUnitSource
public import Preliminaries.CohomologyOnSites.InternalHom.TensorHomInterchange
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.TensorUnitFactor

/-!
# The evaluation morphism for a shift of the structure sheaf

Let `(C, O)` be a ringed site, `E` a complex of `O`-modules with `E^k ≅ O` and `E^p = 0` for
`p ≠ k`, and `I`, `I'` complexes of `O`-modules. The evaluation
`Tot(SheafHom(I, I') ⊗ E) ⟶ SheafHom(SheafHom(E, I), I')` is an isomorphism.

## Main definitions

* `AlgebraicGeometry.RingedSite.unitSourceHomIso`: the isomorphism `SheafHom(E, I)^s ≅ I^(k + s)`.

## Main results

* `AlgebraicGeometry.RingedSite.isIso_evaluationMap_of_unitSource`: the evaluation is an
  isomorphism.

## References

* [Stacks Project, Tag 0A92](https://stacks.math.columbia.edu/tag/0A92)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open DCAG.SheafOfModules.Tensor CochainComplex.HomComplex

universe u

namespace AlgebraicGeometry.RingedSite

attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms
  DCAG.hasSheafCompose_forget₂_commRingCat

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

omit [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The restriction of the section `1` of `A ≅ O` is the section `1`. -/
private lemma restrictSection_one {A : SheafOfModules.{u} (ringSheaf X.O)}
    (e : A ≅ SheafOfModules.unit (ringSheaf X.O)) {V W : X.C} (i : W ⟶ V) :
    restrictSection X i (e.inv.val.app (op V) (1 : (ringSheaf X.O).obj.obj (op V))) =
      e.inv.val.app (op W) (1 : (ringSheaf X.O).obj.obj (op W)) :=
  (restrictSection_natural X e.inv i (1 : (ringSheaf X.O).obj.obj (op V))).trans
    (congrArg (fun z ↦ e.inv.val.app (op W) z)
      (map_one (RingCat.Hom.hom ((ringSheaf X.O).obj.map i.op))))

omit [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The restriction of `φ` to `C/V` acts on the sections over `i : W ⟶ V` as `φ` acts on the
sections over `W`. -/
private lemma over_val_app_mk
    {A B : SheafOfModules.{u} (ringSheaf X.O)} (φ : A ⟶ B) {V W : X.C}
    (i : W ⟶ V) (x : A.val.obj (op W)) :
    (φ.over V).val.app (op (Over.mk i)) x = φ.val.app (op W) x := rfl

variable {E : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
  (k : ℤ) (e : E.X k ≅ SheafOfModules.unit (ringSheaf X.O))
  (hE : ∀ p, p ≠ k → IsZero (E.X p))
  (I I' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)

/-- The isomorphism `SheafHom(E, I)^s ≅ I^a` for `k + s = a`: the value at the section `1` of
`E^k ≅ O`. -/
def unitSourceHomIso (s a : ℤ) (h : k + s = a) :
    (sheafHomComplex X E I).obj.X s ≅ I.X a :=
  homUnitEvaluationIso X k s e hE ≪≫ I.XIsoOfEq h

omit [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The isomorphism `SheafHom(E, I)^s ≅ I^a` takes `ψ` to its value at `1`. -/
lemma unitSourceHomIso_hom_apply (s a : ℤ) (h : k + s = a) (W : X.C)
    (ψ : ((sheafHomComplex X E I).obj.X s).val.obj (op W)) :
    (unitSourceHomIso X k e hE I s a h).hom.val.app (op W) ψ =
      applyHomSection X (sheafHomComplex X E I) W s k a h ψ
        (e.inv.val.app (op W)
          (1 : (ringSheaf X.O).obj.obj (op W))) := by
  subst h
  have hid : (unitSourceHomIso X k e hE I s (k + s) rfl).hom =
      homUnitEvaluation X (F := I) k s e := Category.comp_id _
  rw [hid]
  exact homUnitEvaluation_val_app X k s e W ψ

/-- The evaluation takes `φ ⊗ 1` to `ψ ↦ (-1)^(k + ak) φ(ψ(1))`. -/
theorem applyHomSectionOver_evaluationMap_unitRightFactor
    (m c : ℤ) (hc : m + k = c) (V W : X.C) (i : W ⟶ V) (s a p : ℤ)
    (hka : k + s = a) (hap : a + m = p)
    (φ : ((sheafHomComplex X I I').obj.X m).val.obj (op V))
    (ψ : ((sheafHomComplex X E I).obj.X s).val.obj (op W)) :
    applyHomSectionOver X (sheafHomComplex X (sheafHomComplex X E I).obj I') V W i c s p
        (by lia)
        (((evaluationMap X E I I').f c).val.app (op V)
          ((unitRightFactorIsoAt X k e hE m c hc).hom.val.app (op V) φ)) ψ =
      (k + (-a) * k).negOnePow •
        applyHomSectionOver X (sheafHomComplex X I I') V W i m a p hap φ
          ((unitSourceHomIso X k e hE I s a hka).hom.val.app (op W) ψ) := by
  subst hc
  refine Eq.trans (congrArg (fun z ↦
    applyHomSectionOver X (sheafHomComplex X (sheafHomComplex X E I).obj I') V W i (m + k) s p
      (by lia) z ψ)
    ((congrArg (fun y ↦ ((evaluationMap X E I I').f (m + k)).val.app (op V) y)
        (unitRightFactorIsoAt_hom_apply X k e hE m (m + k) rfl V φ)).trans
      (evaluationMap_tensorTotalSection X E I I' V m k φ
        (e.inv.val.app (op V) (1 : (ringSheaf X.O).obj.obj (op V)))))) ?_
  refine Eq.trans (evaluationSection_applyOver X V W i m k (m + k) s a p rfl hka hap φ
    (e.inv.val.app (op V) (1 : (ringSheaf X.O).obj.obj (op V))) ψ) ?_
  refine congrArg (fun z ↦ (k + (-a) * k).negOnePow •
    applyHomSectionOver X (sheafHomComplex X I I') V W i m a p hap φ z) ?_
  refine Eq.trans (congrArg
    (fun y ↦ applyHomSection X (sheafHomComplex X E I) W s k a hka ψ y)
    (restrictSection_one X e i)) ?_
  exact (unitSourceHomIso_hom_apply X k e hE I s a hka W ψ).symm

/-- The evaluation is injective on sections. -/
private lemma injective_evaluationMap_unitRightFactor (m c : ℤ) (hc : m + k = c) (V : X.Cᵒᵖ) :
    Function.Injective (((unitRightFactorIsoAt X k e hE m c hc).hom ≫
      (evaluationMap X E I I').f c).val.app V) := by
  intro φ φ' hφ
  refine homSection_ext X (sheafHomComplex X I I') V.unop m (fun a q haq W i x ↦ ?_)
  obtain ⟨ψ, hψ⟩ : ∃ ψ, (unitSourceHomIso X k e hE I (a - k) a (by lia)).hom.val.app (op W) ψ
      = x :=
    (bijective_val_app_of_iso X (unitSourceHomIso X k e hE I (a - k) a (by lia)) (op W)).2 x
  have hev := congrArg (fun z ↦
    applyHomSectionOver X (sheafHomComplex X (sheafHomComplex X E I).obj I') V.unop W i c
      (a - k) q (by lia) z ψ) hφ
  rw [comp_val_app_apply, comp_val_app_apply] at hev
  rw [applyHomSectionOver_evaluationMap_unitRightFactor X k e hE I I' m c hc V.unop W i
      (a - k) a q (by lia) (by lia) φ ψ,
    applyHomSectionOver_evaluationMap_unitRightFactor X k e hE I I' m c hc V.unop W i
      (a - k) a q (by lia) (by lia) φ' ψ, hψ] at hev
  exact MulAction.injective _ hev

/-- The section `φ` of `SheafHom(I, I')` with `φ(x) = (-1)^(k + ak) t(ψ)` for `x` of degree `a` and
the section `ψ` of `SheafHom(E, I)` with `ψ(1) = x`. -/
private def evaluationPreimage (m c : ℤ) (hc : m + k = c) (V : X.C)
    (t : ((sheafHomComplex X (sheafHomComplex X E I).obj I').obj.X c).val.obj (op V)) :
    ((sheafHomComplex X I I').obj.X m).val.obj (op V) :=
  ((sheafHomComplex X I I').sectionsEquiv V m).symm
    (Cochain.mk fun a q haq ↦ (k + (-a) * k).negOnePow •
      ((unitSourceHomIso X k e hE I (a - k) a (by lia)).inv.over V ≫
        (((sheafHomComplex X (sheafHomComplex X E I).obj I').sectionsEquiv V c t).v
          (a - k) q (by lia))))

omit [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The section `evaluationPreimage` takes `ψ(1)` to `(-1)^(k + ak) t(ψ)`. -/
private lemma applyHomSectionOver_evaluationPreimage (m c : ℤ) (hc : m + k = c) {V W : X.C}
    (i : W ⟶ V) (t : ((sheafHomComplex X (sheafHomComplex X E I).obj I').obj.X c).val.obj (op V))
    (a p : ℤ) (hap : a + m = p) (ψ : ((sheafHomComplex X E I).obj.X (a - k)).val.obj (op W)) :
    applyHomSectionOver X (sheafHomComplex X I I') V W i m a p hap
        (evaluationPreimage X k e hE I I' m c hc V t)
        ((unitSourceHomIso X k e hE I (a - k) a (by lia)).hom.val.app (op W) ψ) =
      (k + (-a) * k).negOnePow •
        applyHomSectionOver X (sheafHomComplex X (sheafHomComplex X E I).obj I') V W i c
          (a - k) p (by lia) t ψ := by
  refine (congrArg (fun z : Cochain (restrictComplex X I V) (restrictComplex X I' V) m ↦
      (z.v a p hap).val.app (op (Over.mk i))
        ((unitSourceHomIso X k e hE I (a - k) a (by lia)).hom.val.app (op W) ψ))
    (((sheafHomComplex X I I').sectionsEquiv V m).apply_symm_apply _)).trans ?_
  refine (units_zsmul_val_app_apply _ ((k + (-a) * k).negOnePow) (op (Over.mk i)) _).trans ?_
  refine congrArg (fun z ↦ (k + (-a) * k).negOnePow •
    ((((sheafHomComplex X (sheafHomComplex X E I).obj I').sectionsEquiv V c t).v
      (a - k) p (by lia))).val.app (op (Over.mk i)) z) ?_
  exact (over_val_app_mk X (unitSourceHomIso X k e hE I (a - k) a (by lia)).inv i _).trans
    (congrArg (fun φ : (sheafHomComplex X E I).obj.X (a - k) ⟶
        (sheafHomComplex X E I).obj.X (a - k) ↦ φ.val.app (op W) ψ)
      (unitSourceHomIso X k e hE I (a - k) a (by lia)).hom_inv_id)

/-- The evaluation is surjective on sections. -/
private lemma surjective_evaluationMap_unitRightFactor (m c : ℤ) (hc : m + k = c) (V : X.Cᵒᵖ) :
    Function.Surjective (((unitRightFactorIsoAt X k e hE m c hc).hom ≫
      (evaluationMap X E I I').f c).val.app V) := by
  intro t
  refine ⟨evaluationPreimage X k e hE I I' m c hc V.unop t,
    homSection_ext X (sheafHomComplex X (sheafHomComplex X E I).obj I') V.unop c
      fun s p hsp W i ψ ↦ ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a, s = a - k := ⟨k + s, by lia⟩
  rw [comp_val_app_apply,
    applyHomSectionOver_evaluationMap_unitRightFactor X k e hE I I' m c hc V.unop W i
      (a - k) a p (by lia) (by lia) _ ψ,
    applyHomSectionOver_evaluationPreimage X k e hE I I' m c hc i t a p (by lia) ψ,
    smul_smul, Int.units_mul_self, one_smul]

include e hE in
/-- If `E^k ≅ O` and `E^p = 0` for `p ≠ k`, then the evaluation
`Tot(SheafHom(I, I') ⊗ E) ⟶ SheafHom(SheafHom(E, I), I')` is an isomorphism. -/
theorem isIso_evaluationMap_of_unitSource : IsIso (evaluationMap X E I I') := by
  have hn : ∀ n, IsIso ((evaluationMap X E I I').f n) := by
    intro n
    have : IsIso ((unitRightFactorIsoAt X k e hE (n - k) n (by lia)).hom ≫
        (evaluationMap X E I I').f n) :=
      DCAG.SheafOfModules.isIso_of_bijective_app _ (fun V ↦
        ⟨injective_evaluationMap_unitRightFactor X k e hE I I' (n - k) n (by lia) V,
          surjective_evaluationMap_unitRightFactor X k e hE I I' (n - k) n (by lia) V⟩)
    exact IsIso.of_isIso_comp_left (unitRightFactorIsoAt X k e hE (n - k) n _).hom _
  exact HomologicalComplex.Hom.isIso_of_components _

end AlgebraicGeometry.RingedSite

end
