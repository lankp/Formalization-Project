/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/CompositionFunctoriality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.Sites.Cohomology.InternalHom.CompositionMorphism
public import Preliminaries.CohomologyOnSites.InternalHom.EvaluationMorphism
import Preliminaries.Tags.StacksAttribute

/-!
# Functoriality of the composition of `SheafHom`

Let `X` be a ringed site. The composition `Tot(SheafHom(L, M) ⊗ SheafHom(K, L)) ⟶ SheafHom(K, M)` is
natural in the complexes `K` and `M` of `O`-modules and dinatural in `L`.

## Main results

* `AlgebraicGeometry.RingedSite.compositionMap_natural`: this statement in the three complexes
  together.
* `AlgebraicGeometry.RingedSite.compositionMap_natural_target`,
  `AlgebraicGeometry.RingedSite.compositionMap_dinatural_middle`: the statements in `M` and in `L`.

## References

* [Stacks Project, Tag 0A91](https://stacks.math.columbia.edu/tag/0A91)
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u})

attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms

variable {K K' L L' M M' :
  CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}

/-- The composition of the images of sections `β` of `SheafHom(L', M)` and `γ` of `SheafHom(K, L)`
under morphisms `k`, `l`, `m` is the image under `k`, `m` of the composition of `β ∘ l` with `γ`. -/
lemma compositionSection_homMap (k : K' ⟶ K) (l : L ⟶ L') (m : M ⟶ M') (U : X.C) (p q : ℤ)
    (β : ((sheafHomComplex X L' M).obj.X p).val.obj (op U))
    (γ : ((sheafHomComplex X K L).obj.X q).val.obj (op U)) :
    compositionSection X U p q (p + q) rfl
        (((homMap X (𝟙 L') m).f p).val.app (op U) β)
        (((homMap X k l).f q).val.app (op U) γ) =
      ((homMap X k m).f (p + q)).val.app (op U)
        (compositionSection X U p q (p + q) rfl
          (((homMap X l (𝟙 M)).f p).val.app (op U) β) γ) := by
  refine homSection_ext X (sheafHomComplex X K' M') U (p + q) fun r t hrt V i x ↦ ?_
  rw [compositionSection_applyOver X U V i p q (p + q) r (r + q) t rfl rfl (by lia),
    applyHomSectionOver_homMap X k l U V i q r (r + q) rfl γ x,
    applyHomSectionOver_homMap X (𝟙 L') m U V i p (r + q) t (by lia) β _,
    applyHomSectionOver_homMap X k m U V i (p + q) r t hrt _ x,
    compositionSection_applyOver X U V i p q (p + q) r (r + q) t rfl rfl (by lia),
    applyHomSectionOver_homMap X l (𝟙 M) U V i p (r + q) t (by lia) β _]
  simp

/-- The composition of `SheafHom` is natural in `K` and `M` and dinatural in `L`. -/
theorem compositionMap_natural (k : K' ⟶ K) (l : L ⟶ L') (m : M ⟶ M') :
    tensorTotalMap X (homMap X (𝟙 L') m) (homMap X k l) ≫ compositionMap X K' L' M' =
      tensorTotalMap X (homMap X l (𝟙 M)) (𝟙 (sheafHomComplex X K L).obj) ≫
        compositionMap X K L M ≫ homMap X k m := by
  refine tensorTotal_hom_ext X fun U p q β γ ↦ ?_
  rw [HomologicalComplex.comp_f, comp_val_app_apply,
    tensorTotalMap_tensorTotalSection, compositionMap_tensorTotalSection,
    HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    comp_val_app_apply,
    comp_val_app_apply, tensorTotalMap_tensorTotalSection,
    compositionMap_tensorTotalSection, compositionSection_homMap]
  simp

/-- The morphism `Tot(1 ⊗ 1)` is the identity. -/
lemma tensorTotalMap_id
    (A B : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) :
    tensorTotalMap X (𝟙 A) (𝟙 B) = 𝟙 (tensorTotal X A B) := by
  refine tensorTotal_hom_ext X fun U t r a b ↦ ?_
  rw [tensorTotalMap_tensorTotalSection]
  simp

/-- The composition of `SheafHom` is natural in the complex `M`. -/
theorem compositionMap_natural_target (K L : CochainComplex
    (SheafOfModules.{u} (ringSheaf X.O)) ℤ) (m : M ⟶ M') :
    tensorTotalMap X (homMap X (𝟙 L) m) (𝟙 (sheafHomComplex X K L).obj) ≫
        compositionMap X K L M' =
      compositionMap X K L M ≫ homMap X (𝟙 K) m := by
  simpa only [homMap_id, tensorTotalMap_id, Category.id_comp] using
    compositionMap_natural X (𝟙 K) (𝟙 L) m

/-- The composition of `SheafHom` is dinatural in the complex `L`. -/
theorem compositionMap_dinatural_middle (K : CochainComplex
    (SheafOfModules.{u} (ringSheaf X.O)) ℤ) (l : L ⟶ L')
    (M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) :
    tensorTotalMap X (𝟙 (sheafHomComplex X L' M).obj) (homMap X (𝟙 K) l) ≫
        compositionMap X K L' M =
      tensorTotalMap X (homMap X l (𝟙 M)) (𝟙 (sheafHomComplex X K L).obj) ≫
        compositionMap X K L M := by
  simpa only [homMap_id, Category.comp_id] using compositionMap_natural X (𝟙 K) l (𝟙 M)

end AlgebraicGeometry.RingedSite

end
