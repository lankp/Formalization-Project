/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/CompositionAsTranspose.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.Sites.Cohomology.InternalHom.CompositionMorphism
public import Preliminaries.CohomologyOnSites.InternalHom.CurryingHomEquiv
public import Preliminaries.CohomologyOnSites.InternalHom.CurryingIsomorphism
public import Preliminaries.CohomologyOnSites.InternalHom.DiagonalMorphism
public import Preliminaries.CohomologyOnSites.TensorComplex.TotalComplexComparisonSections

/-!
# The composition of `SheafHom` as a transpose

Let `X` be a ringed site and let `K`, `L`, `M` be complexes of `O`-modules. The composition
`Tot(SheafHom(L, M) ⊗ SheafHom(K, L)) ⟶ SheafHom(K, M)` is the transpose of the morphism
`SheafHom(L, M) ⟶ SheafHom(SheafHom(K, L), SheafHom(K, M))` with `β ↦ (γ ↦ β ∘ γ)`, which is given
by the evaluation `Tot(SheafHom(K, L) ⊗ K) ⟶ L`.

## Main definitions

* `AlgebraicGeometry.RingedSite.doubleContraction`: the morphism `β ↦ (γ ↦ β ∘ γ)`.

## Main results

* `AlgebraicGeometry.RingedSite.curryHomEquiv_doubleContraction`: its transpose is the composition.

## References

* [Stacks Project, Tag 0A90](https://stacks.math.columbia.edu/tag/0A90)
* [Stacks Project, Tag 0A91](https://stacks.math.columbia.edu/tag/0A91)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex.HomComplex
open DCAG.SheafOfModules.Tensor (ringSheaf)

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  ringSheafOverSectionsCommRing

variable (X : RingedSite.{u, u, u}) [HasWeakSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (K L M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)

/-- The morphism `SheafHom(L, M) ⟶ SheafHom(SheafHom(K, L), SheafHom(K, M))` with `β ↦ (γ ↦ β ∘ γ)`:
the composition with the evaluation `Tot(SheafHom(K, L) ⊗ K) ⟶ L`, uncurried. -/
def doubleContraction :
    (sheafHomComplex X L M).obj ⟶
      (sheafHomComplex X (sheafHomComplex X K L).obj (sheafHomComplex X K M).obj).obj :=
  homMap X (cochainEvaluation X K L) (𝟙 M) ≫
    (sheafHomTensorCurryIso X (sheafHomComplex X K L).obj K M).inv

/-- The transpose of the morphism `β ↦ (γ ↦ β ∘ γ)` takes `β ⊗ γ` to `x ↦ β(γ(x))`. -/
lemma applyHomSectionOver_curryHomEquiv_doubleContraction
    (b g e u : ℤ) (heu : e + (b + g) = u) (W V : X.C) (i : V ⟶ W)
    (β : ((sheafHomComplex X L M).obj.X b).val.obj (op W))
    (γ : ((sheafHomComplex X K L).obj.X g).val.obj (op W))
    (x : (K.X e).val.obj (op V)) :
    applyHomSectionOver X (sheafHomComplex X K M) W V i (b + g) e u heu
        ((((curryHomEquiv X (sheafHomComplex X L M).obj (sheafHomComplex X K L).obj
            (sheafHomComplex X K M).obj) (doubleContraction X K L M)).f (b + g)).val.app (op W)
          (tensorComplexSection X b g (b + g) rfl β γ)) x =
      applyHomSectionOver X (sheafHomComplex X L M) W V i b (g + e) u (by lia) β
        (applyHomSectionOver X (sheafHomComplex X K L) W V i g e (g + e) (by lia) γ x) := by
  have h1 := applyHomSectionOver_applyHomSectionOver_uncurryFun X W
    (((homMap X (cochainEvaluation X K L) (𝟙 M)).f b).val.app (op W) β)
    g (b + g) (by lia) e u heu (𝟙 W) i γ x
  have h2 := applyHomSectionOver_homMap X (cochainEvaluation X K L) (𝟙 M) W V i b (g + e) u
    (by lia) β (tensorComplexSection X g e (g + e) rfl (restrictSection X i γ) x)
  have h3 := cochainEvaluation_val_app_tensorComplexSection X K L (g + e) g e rfl (by lia) V
    (restrictSection X i γ) x
  have h4 := applyHomSectionOver_restrict X (sheafHomComplex X K L) W V i g e (g + e) (by lia)
    γ x
  rw [Category.comp_id, h2, h3, ← h4, id_f_val_app_apply] at h1
  rwa [curryHomEquiv_val_app_tensorComplexSection X _ _ _ _ (b + g) b g rfl (by lia) W β γ]

/-- The composition of `SheafHom` takes `β ⊗ γ` to `x ↦ β(γ(x))`. -/
lemma applyHomSectionOver_compositionMap
    (b g e u : ℤ) (heu : e + (b + g) = u) (W V : X.C) (i : V ⟶ W)
    (β : ((sheafHomComplex X L M).obj.X b).val.obj (op W))
    (γ : ((sheafHomComplex X K L).obj.X g).val.obj (op W))
    (x : (K.X e).val.obj (op V)) :
    applyHomSectionOver X (sheafHomComplex X K M) W V i (b + g) e u heu
        ((((tensorTotalIsoTensorComplex X (sheafHomComplex X L M).obj
            (sheafHomComplex X K L).obj).inv ≫ compositionMap X K L M).f (b + g)).val.app (op W)
          (tensorComplexSection X b g (b + g) rfl β γ)) x =
      applyHomSectionOver X (sheafHomComplex X L M) W V i b (g + e) u (by lia) β
        (applyHomSectionOver X (sheafHomComplex X K L) W V i g e (g + e) (by lia) γ x) := by
  rw [HomologicalComplex.comp_f, comp_val_app_apply,
    tensorTotalIsoTensorComplex_inv_tensorComplexSection, tensorTotalSectionAt_self,
    compositionMap_tensorTotalSection]
  exact compositionSection_applyOver X W V i b g (b + g) e (g + e) u rfl (by lia) (by lia)
    β γ x

/-- The composition of `SheafHom` is the transpose of the morphism `β ↦ (γ ↦ β ∘ γ)`. -/
theorem curryHomEquiv_doubleContraction :
    (curryHomEquiv X (sheafHomComplex X L M).obj (sheafHomComplex X K L).obj
        (sheafHomComplex X K M).obj) (doubleContraction X K L M) =
      (tensorTotalIsoTensorComplex X (sheafHomComplex X L M).obj
          (sheafHomComplex X K L).obj).inv ≫ compositionMap X K L M := by
  refine tensorComplexSection_hom_ext X _ _ _ fun c b g hbg W β γ ↦ ?_
  subst hbg
  refine homSection_ext X (sheafHomComplex X K M) W (b + g) fun e u heu V i x ↦ ?_
  exact (applyHomSectionOver_curryHomEquiv_doubleContraction X K L M b g e u heu W V i β γ x).trans
    (applyHomSectionOver_compositionMap X K L M b g e u heu W V i β γ x).symm

end AlgebraicGeometry.RingedSite

end
