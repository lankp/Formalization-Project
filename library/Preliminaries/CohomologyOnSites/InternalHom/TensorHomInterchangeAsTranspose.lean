/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/UncurryTensorHomInterchange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.CohomologyOnSites.InternalHom.CurryingAssociativity
public import Preliminaries.CohomologyOnSites.InternalHom.TensorHomInterchange
public import Preliminaries.CohomologyOnSites.TensorComplex.AssociatorSections
public import Preliminaries.CohomologyOnSites.TensorComplex.TotalComplexComparisonSections

/-!
# The transpose of the interchange morphism

Let `(C, O)` be a ringed site. The transpose of the morphism
`Tot(A ⊗ SheafHom(B, I)) ⟶ SheafHom(B, Tot(A ⊗ I))` is the associator followed by `A ⊗ ev`, where
`ev : Tot(SheafHom(B, I) ⊗ B) ⟶ I` is the evaluation.

## Main results

* `AlgebraicGeometry.RingedSite.curryHomEquiv_tensorHomInterchange`: this statement, for a morphism
  `s : F ⟶ SheafHom(B, I)` and a morphism `q : Tot(A ⊗ I) ⟶ J`.

## References

* [Stacks Project, Tag 0BYT](https://stacks.math.columbia.edu/tag/0BYT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf tensorComplex)

universe u

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u})

/-- The section `x ⊗ φ(z)` does not depend on the name of the degree of `φ(z)`. -/
private lemma tensorTotalSectionAt_applyHomSection_congr
    {A B I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ} (W : X.C) {a b d n n' j : ℤ}
    (e : n = n') (hn : d + b = n) (hn' : d + b = n') (h : a + n = j) (h' : a + n' = j)
    (x : (A.X a).val.obj (op W)) (φ : ((sheafHomComplex X B I).obj.X b).val.obj (op W))
    (z : (B.X d).val.obj (op W)) :
    tensorTotalSectionAt X A I W a n j h x
        (applyHomSection X (sheafHomComplex X B I) W b d n hn φ z) =
      tensorTotalSectionAt X A I W a n' j h' x
        (applyHomSection X (sheafHomComplex X B I) W b d n' hn' φ z) := by
  subst e
  rfl

variable [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- For `s : F ⟶ SheafHom(B, I)` and `q : Tot(A ⊗ I) ⟶ J`, the transpose of
`Tot(A ⊗ F) ⟶ Tot(A ⊗ SheafHom(B, I)) ⟶ SheafHom(B, Tot(A ⊗ I)) ⟶ SheafHom(B, J)` is the associator
followed by `A ⊗ s'` and `q`, where `s'` is the transpose of `s`. -/
theorem curryHomEquiv_tensorHomInterchange
    {A F B I J : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (s : F ⟶ (sheafHomComplex X B I).obj) (q : tensorTotal X A I ⟶ J) :
    curryHomEquiv X _ B J ((tensorTotalIsoTensorComplex X A F).inv ≫ tensorTotalMap X (𝟙 A) s ≫
        tensorHomInterchange X A I B ≫ homMap X (𝟙 B) q) =
      (DCAG.SheafOfModules.DerivedTensorProduct.tensorComplexAssociator A F B).hom ≫
        ((tensorComplex X.O).obj A).map (curryHomEquiv X F B I s) ≫
        (tensorTotalIsoTensorComplex X A I).inv ≫ q := by
  refine tensorComplexSection_hom_ext₂ X fun W a b d j h x y z ↦ ?_
  have hA := tensorComplexMap_tensorComplexSection X (𝟙 A) (curryHomEquiv X F B I s) a (b + d) j
    (by lia) x (tensorComplexSection X b d (b + d) rfl y z)
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, id_f_val_app_apply] at hA
  rw [curryHomEquiv_val_app_tensorComplexSection X _ B J _ j (a + b) d h (by lia)]
  simp only [HomologicalComplex.comp_f, comp_val_app_apply]
  rw [tensorTotalIsoTensorComplex_inv_tensorComplexSection, tensorTotalSectionAt_self,
    tensorTotalMap_tensorTotalSection, id_f_val_app_apply, applyHomSection_homMap,
    tensorHomInterchange_applyHomSection X A I B W a b d (d + b) j rfl (by lia),
    id_f_val_app_apply, tensorComplexAssociator_hom_tensorComplexSection X a b d (a + b) (b + d) j
      rfl rfl h (by lia), hA, tensorTotalIsoTensorComplex_inv_tensorComplexSection,
    curryHomEquiv_val_app_tensorComplexSection X F B I s (b + d) b d rfl (by lia)]
  exact congrArg _ (tensorTotalSectionAt_applyHomSection_congr X W (add_comm d b) _ _ _ _ x _ z)

end AlgebraicGeometry.RingedSite

end
