/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/TensorHomInterchangeRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.CompositionRestriction
public import Preliminaries.CohomologyOnSites.InternalHom.TensorHomInterchange

/-!
# The morphism `Tot(A ⊗ SheafHom(N, I)) ⟶ SheafHom(N, Tot(A ⊗ I))` and restriction

Let `X` be a ringed site, `U` an object of its category and `A`, `I`, `N` complexes of
`O`-modules. The restriction to the site over `U` of the morphism
`Tot(A ⊗_O SheafHom(N, I)) ⟶ SheafHom(N, Tot(A ⊗_O I))` is that of the restrictions of `A`, `I`
and `N`.

## Main results

* `AlgebraicGeometry.RingedSite.tensorHomInterchange_restrict_square`: this compatibility.

## References

* [Stacks Project, Tag 0BYR](https://stacks.math.columbia.edu/tag/0BYR)
* [Stacks Project, Tag 04IX](https://stacks.math.columbia.edu/tag/04IX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open DCAG.SheafOfModules.Tensor DCAG.SheafOfModules.UliftTensor

universe u

namespace AlgebraicGeometry.RingedSite

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms
  ringSheafOverSectionsCommRing

variable (X : RingedSite.{u, u, u}) (U : X.C)
  [HasWeakSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify (X.J.over U) AddCommGrpCat.{u}]
  [(X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]

variable (A I N : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)

/-- The restriction to the site over `U` of the morphism
`Tot(A ⊗_O SheafHom(N, I)) ⟶ SheafHom(N, Tot(A ⊗_O I))` is that of `A|_U`, `I|_U` and `N|_U`,
under the isomorphisms `SheafHom(A, B)|_U ≅ SheafHom(A|_U, B|_U)` and
`Tot(A ⊗_O B)|_U ≅ Tot(A|_U ⊗ B|_U)`. -/
theorem tensorHomInterchange_restrict_square :
    restrictComplexMap X U (tensorHomInterchange X A I N) ≫
        (sheafHomRestrictionComplexIso X U N (tensorTotal X A I)).hom ≫
          homMap (X.over U) (𝟙 (restrictComplex X N U)) (tensorTotalOverIso X U A I).hom =
      (tensorTotalOverIso X U A (sheafHomComplex X N I).obj).hom ≫
        tensorTotalMap (X.over U) (𝟙 (restrictComplex X A U))
          (sheafHomRestrictionComplexIso X U N I).hom ≫
          tensorHomInterchange (X.over U) (restrictComplex X A U) (restrictComplex X I U)
            (restrictComplex X N U) := by
  apply (Iso.inv_comp_eq (tensorTotalOverIso X U A (sheafHomComplex X N I).obj)).mp
  refine tensorTotalHomSection_ext (X.over U) fun W₁ W₂ i t r b q hbq x φ z ↦ ?_
  let φ' := ((sheafHomRestrictionComplexIso X U N I).hom.f r).val.app (op W₁) φ
  have hright := congrArg (((tensorHomInterchange (X.over U) (restrictComplex X A U)
      (restrictComplex X I U) (restrictComplex X N U)).f (t + r)).val.app (op W₁))
    (tensorTotalMap_tensorTotalSection (X.over U) (𝟙 (restrictComplex X A U))
      (sheafHomRestrictionComplexIso X U N I).hom W₁ t r x φ)
  refine Eq.trans ?_ ((congrArg (fun s ↦ applyHomSectionOver (X.over U)
    (sheafHomComplex (X.over U) (restrictComplex X N U)
      (tensorTotal (X.over U) (restrictComplex X A U) (restrictComplex X I U)))
    W₁ W₂ i (t + r) b q hbq s z) hright).trans (tensorHomInterchange_applyHomSectionOver (X.over U)
      (restrictComplex X A U) (restrictComplex X I U) (restrictComplex X N U) W₁ W₂ i t r b
      (b + r) q rfl (by lia) x φ' z)).symm
  refine (applyHomSectionOver_homMap (X.over U) (𝟙 (restrictComplex X N U))
    (tensorTotalOverIso X U A I).hom W₁ W₂ i (t + r) b q hbq _ z).trans ?_
  refine (congrArg (((tensorTotalOverIso X U A I).hom.f q).val.app (op W₂))
    (((sheafHomRestrictionComplexIso_apply X U N (tensorTotal X A I) (op W₁) (op (Over.mk i))
      (t + r) b q hbq _ _).trans (congrArg (fun s ↦ applyHomSectionOver X
        (sheafHomComplex X N (tensorTotal X A I)) W₁.left W₂.left i.left (t + r) b q hbq s z)
        (restrictComplexMap_tensorTotalOverIso_inv X U (tensorHomInterchange X A I N)
          W₁ t r x φ))).trans (tensorHomInterchange_applyHomSectionOver X A I N W₁.left W₂.left
            i.left t r b (b + r) q rfl (by lia) x φ z))).trans ?_
  refine (tensorTotalOverIso_hom_tensorTotalSectionAt X U A I W₂ t (b + r) q (by lia) _ _).trans ?_
  exact congrArg (tensorTotalSectionAt (X.over U) (restrictComplex X A U)
    (restrictComplex X I U) W₂ t (b + r) q (by lia) _) (sheafHomRestrictionComplexIso_apply X U N I
      (op W₁) (op (Over.mk i)) r b (b + r) rfl φ z).symm

end AlgebraicGeometry.RingedSite

end
