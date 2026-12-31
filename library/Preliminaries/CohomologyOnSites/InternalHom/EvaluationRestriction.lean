/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/EvaluationRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.CompositionRestriction
public import Preliminaries.CohomologyOnSites.InternalHom.EvaluationMorphism

/-!
# The evaluation morphism of internal Hom complexes and restriction

Let `X` be a ringed site, `U` an object of its category and `K`, `L`, `M` complexes of
`O`-modules. The restriction to the site over `U` of the evaluation morphism
`Tot(SheafHom(L, M) ⊗_O K) ⟶ SheafHom(SheafHom(K, L), M)` is the evaluation morphism of the
restrictions of `K`, `L` and `M`.

## Main results

* `AlgebraicGeometry.RingedSite.evaluationMap_restrict_square`: this compatibility.

## References

* [Stacks Project, Tag 0A92](https://stacks.math.columbia.edu/tag/0A92)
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

variable (K L M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)

/-- The restriction to the site over `U` of the evaluation morphism
`Tot(SheafHom(L, M) ⊗_O K) ⟶ SheafHom(SheafHom(K, L), M)` is the evaluation morphism of `K|_U`,
`L|_U` and `M|_U`, under the isomorphisms `SheafHom(A, B)|_U ≅ SheafHom(A|_U, B|_U)` and
`Tot(A ⊗_O B)|_U ≅ Tot(A|_U ⊗ B|_U)`. -/
theorem evaluationMap_restrict_square :
    (tensorTotalOverIso X U (sheafHomComplex X L M).obj K).inv ≫
        restrictComplexMap X U (evaluationMap X K L M) ≫
          (sheafHomRestrictionComplexIso X U (sheafHomComplex X K L).obj M).hom =
      tensorTotalMap (X.over U) (sheafHomRestrictionComplexIso X U L M).hom
          (𝟙 (restrictComplex X K U)) ≫
        evaluationMap (X.over U) (restrictComplex X K U) (restrictComplex X L U)
            (restrictComplex X M U) ≫
          homMap (X.over U) (sheafHomRestrictionComplexIso X U K L).hom
            (𝟙 (restrictComplex X M U)) := by
  refine tensorTotalHomSection_ext (X.over U) fun W₁ W₂ i t r a q haq x y z ↦ ?_
  let x' := ((sheafHomRestrictionComplexIso X U L M).hom.f t).val.app (op W₁) x
  let z' := ((sheafHomRestrictionComplexIso X U K L).hom.f a).val.app (op W₂) z
  have hright := (congrArg (((evaluationMap (X.over U) (restrictComplex X K U)
      (restrictComplex X L U) (restrictComplex X M U)).f (t + r)).val.app (op W₁))
    (tensorTotalMap_tensorTotalSection (X.over U) (sheafHomRestrictionComplexIso X U L M).hom
      (𝟙 (restrictComplex X K U)) W₁ t r x y)).trans
    (evaluationMap_tensorTotalSection (X.over U) (restrictComplex X K U)
      (restrictComplex X L U) (restrictComplex X M U) W₁ t r x' y)
  have hleft := (restrictComplexMap_tensorTotalOverIso_inv X U (evaluationMap X K L M)
    W₁ t r x y).trans (evaluationMap_tensorTotalSection X K L M W₁.left t r x y)
  refine (sheafHomRestrictionComplexIso_apply X U (sheafHomComplex X K L).obj M (op W₁)
    (op (Over.mk i)) (t + r) a q haq _ z).trans ?_
  refine (congrArg (fun s ↦ applyHomSectionOver X (sheafHomComplex X (sheafHomComplex X K L).obj M)
    W₁.left W₂.left i.left (t + r) a q haq s z) hleft).trans ?_
  refine Eq.trans ?_ (applyHomSectionOver_homMap (X.over U)
    (sheafHomRestrictionComplexIso X U K L).hom (𝟙 (restrictComplex X M U))
    W₁ W₂ i (t + r) a q haq _ z).symm
  refine Eq.trans ?_ ((congrArg (fun s ↦ applyHomSectionOver (X.over U)
    (sheafHomComplex (X.over U) (sheafHomComplex (X.over U) (restrictComplex X K U)
      (restrictComplex X L U)).obj (restrictComplex X M U)) W₁ W₂ i (t + r) a q haq s z')
    hright).trans (evaluationSection_applyOver (X.over U) W₁ W₂ i t r (t + r) a (r + a) q rfl rfl
      (by lia) x' y z')).symm
  refine (evaluationSection_applyOver X W₁.left W₂.left i.left t r (t + r) a (r + a) q rfl rfl
    (by lia) x y z).trans (congrArg (fun w ↦ (r + -(r + a) * r).negOnePow • w) ?_)
  refine Eq.trans ?_ (sheafHomRestrictionComplexIso_apply X U L M (op W₁) (op (Over.mk i))
    t (r + a) q (by lia) x _).symm
  exact congrArg (applyHomSectionOver X (sheafHomComplex X L M) W₁.left W₂.left i.left
    t (r + a) q (by lia) x) (sheafHomRestrictionComplexIso_apply X U K L (op W₂)
      (op (Over.mk (𝟙 W₂))) a r (r + a) rfl z _).symm

end AlgebraicGeometry.RingedSite

end
