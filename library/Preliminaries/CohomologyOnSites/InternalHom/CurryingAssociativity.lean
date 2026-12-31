/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/CurryingAssociativity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.CurryingDoubleEvaluation
public import Preliminaries.CohomologyOnSites.InternalHom.CurryingHomEquiv

/-!
# Associativity of the currying bijection

Let `X` be a ringed site and let `A`, `B`, `C`, `D` be complexes of `O`-modules. A morphism
`g : A ⟶ SheafHom(B, SheafHom(C, D))` has two transposes `Tot(Tot(A ⊗ B) ⊗ C) ⟶ D` and
`Tot(A ⊗ Tot(B ⊗ C)) ⟶ D`. They correspond under the associativity of the tensor product.

## Main results

* `AlgebraicGeometry.RingedSite.curryHomEquiv_curryHomEquiv_of_reassociate`: this correspondence.

## References

* [Stacks Project, Tag 0A90](https://stacks.math.columbia.edu/tag/0A90)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf tensorComplex)

namespace AlgebraicGeometry.RingedSite

universe u

variable (X : RingedSite.{u, u, u}) [HasWeakSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Morphisms out of `Tot(Tot(A ⊗ B) ⊗ C)` which agree on the sections `(x ⊗ y) ⊗ z` are equal. -/
lemma tensorComplexSection_hom_ext₂
    {A B C D : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    {e e' : ((tensorComplex X.O).obj (((tensorComplex X.O).obj A).obj B)).obj C ⟶ D}
    (h : ∀ (W : X.C) (a b d j : ℤ) (h : a + b + d = j) (x : (A.X a).val.obj (op W))
      (y : (B.X b).val.obj (op W)) (z : (C.X d).val.obj (op W)),
      (e.f j).val.app (op W)
          (tensorComplexSection X (a + b) d j h (tensorComplexSection X a b (a + b) rfl x y) z) =
        (e'.f j).val.app (op W)
          (tensorComplexSection X (a + b) d j h (tensorComplexSection X a b (a + b) rfl x y) z)) :
    e = e' := by
  obtain ⟨g, rfl⟩ := (curryHomEquiv X (((tensorComplex X.O).obj A).obj B) C D).surjective e
  obtain ⟨g', rfl⟩ := (curryHomEquiv X (((tensorComplex X.O).obj A).obj B) C D).surjective e'
  refine congrArg (curryHomEquiv X (((tensorComplex X.O).obj A).obj B) C D)
    (tensorComplexSection_hom_ext X A B (sheafHomComplex X C D).obj fun c t r htr W a b ↦ ?_)
  subst htr
  refine homSection_ext X (sheafHomComplex X C D) W (t + r) fun p q hpq V i x ↦ ?_
  rw [applyHomSectionOver_restrict, applyHomSectionOver_restrict,
    ← PresheafOfModules.naturality_apply (g.f (t + r)).val i.op,
    ← PresheafOfModules.naturality_apply (g'.f (t + r)).val i.op, ← tensorComplexSection_restrict,
    ← curryHomEquiv_val_app_tensorComplexSection X _ C D g q (t + r) p (by lia) hpq V,
    ← curryHomEquiv_val_app_tensorComplexSection X _ C D g' q (t + r) p (by lia) hpq V]
  exact h V t r p q (by lia) _ _ x

/-- Let `e : Tot(Tot(A ⊗ B) ⊗ C) ⟶ Tot(A ⊗ Tot(B ⊗ C))` take `(x ⊗ y) ⊗ z` to `x ⊗ (y ⊗ z)`. The
double transpose of `g : A ⟶ SheafHom(B, SheafHom(C, D))` is `e` followed by the transpose of the
morphism `A ⟶ SheafHom(Tot(B ⊗ C), D)` given by `g`. -/
theorem curryHomEquiv_curryHomEquiv_of_reassociate
    (A B C D : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (g : A ⟶ (sheafHomComplex X B (sheafHomComplex X C D).obj).obj)
    (e : ((tensorComplex X.O).obj (((tensorComplex X.O).obj A).obj B)).obj C ⟶
      ((tensorComplex X.O).obj A).obj (((tensorComplex X.O).obj B).obj C))
    (he : ∀ (W : X.C) (a b d j : ℤ) (h : a + b + d = j) (h' : a + (b + d) = j)
      (x : (A.X a).val.obj (op W)) (y : (B.X b).val.obj (op W)) (z : (C.X d).val.obj (op W)),
      (e.f j).val.app (op W)
          (tensorComplexSection X (a + b) d j h (tensorComplexSection X a b (a + b) rfl x y) z) =
        tensorComplexSection X a (b + d) j h' x (tensorComplexSection X b d (b + d) rfl y z)) :
    curryHomEquiv X (((tensorComplex X.O).obj A).obj B) C D
        (curryHomEquiv X A B (sheafHomComplex X C D).obj g) =
      e ≫ curryHomEquiv X A (((tensorComplex X.O).obj B).obj C) D
        (g ≫ (sheafHomTensorCurryIso X B C D).hom) := by
  refine tensorComplexSection_hom_ext₂ X fun W a b d j h x y z ↦ ?_
  rw [HomologicalComplex.comp_f, comp_val_app_apply, he W a b d j h (by lia),
    curryHomEquiv_val_app_tensorComplexSection X _ C D _ j (a + b) d h (by lia) W,
    curryHomEquiv_val_app_tensorComplexSection X A B _ g (a + b) a b rfl (by lia) W x y,
    curryHomEquiv_val_app_tensorComplexSection X A _ D _ j a (b + d) (by lia) (by lia) W,
    HomologicalComplex.comp_f, comp_val_app_apply, sheafHomTensorCurryIso_hom_f, curryHom_app]
  exact (applyHomSectionOver_curryFun_tensorComplexSection X W _ b d (b + d) j (a + b) rfl
    (by lia) (by lia) (by lia) _ z).symm

end AlgebraicGeometry.RingedSite

end
