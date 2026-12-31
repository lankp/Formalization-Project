/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/EvaluationStrictlyPerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.InternalHom.DiagonalUnitality
public import Preliminaries.CohomologyOnSites.InternalHom.EvaluationUnitSource
public import Preliminaries.CohomologyOnSites.InternalHom.StrictlyPerfectInduction
public import Preliminaries.CohomologyOnSites.InternalHom.TensorHomInterchangeStrictlyPerfect
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectHomFiniteFree
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits

/-!
# The evaluation morphism at a strictly perfect complex

Let `X` be a ringed site and let `I`, `I'` be complexes of `O`-modules. The evaluation morphism
`Tot(SheafHom(I, I') ⊗ P) ⟶ SheafHom(SheafHom(P, I), I')` is a quasi-isomorphism if `P` is strictly
perfect.

## Main definitions

* `AlgebraicGeometry.RingedSite.evaluationArrowFunctor`: the evaluation morphism as a functor of `P`
  with values in the arrow category.

## Main results

* `AlgebraicGeometry.RingedSite.evaluationMap_quasiIso_of_retract`,
  `AlgebraicGeometry.RingedSite.evaluationMap_quasiIso_of_isZero`,
  `AlgebraicGeometry.RingedSite.evaluationMap_quasiIso_of_degreewiseSplit`: the evaluation morphism
  is a quasi-isomorphism for retracts, for zero, and for the middle term of a degreewise split short
  exact sequence if it is one for the outer terms.
* `AlgebraicGeometry.RingedSite.evaluationMap_quasiIso_of_isFiniteFreeSummand`,
  `AlgebraicGeometry.RingedSite.quasiIso_evaluationMap_of_isStrictlyPerfect`: it is a
  quasi-isomorphism for a strictly perfect `P`.

## References

* [Stacks Project, Tag 0A92](https://stacks.math.columbia.edu/tag/0A92)
* [Stacks Project, Tag 08FL](https://stacks.math.columbia.edu/tag/08FL)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open DCAG.SheafOfModules.Tensor

universe u

namespace AlgebraicGeometry.RingedSite

attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms
  curriedTensorAdditive curriedTensorObjAdditive hasFiniteBiproducts_sheafOfModules
  DCAG.hasSheafCompose_forget₂_commRingCat

variable (X : RingedSite.{u, u, u})
  (I I' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)

/-- The evaluation morphism `Tot(SheafHom(I, I') ⊗ P) ⟶ SheafHom(SheafHom(P, I), I')` as a functor
of `P` with values in the arrow category. -/
def evaluationArrowFunctor :
    CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ ⥤
      Arrow
        (CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) where
  obj P := Arrow.mk (evaluationMap X P I I')
  map {P P'} g := Arrow.homMk
    (tensorTotalMap X (𝟙 (sheafHomComplex X I I').obj) g)
    (homMap X (homMap X g (𝟙 I)) (𝟙 I'))
    (by
      have h := evaluationMap_natural X g (𝟙 I) (𝟙 I')
      rw [homMap_id] at h
      exact h)
  map_id P := Arrow.hom_ext _ _ (tensorTotalMap_id X _ P)
    ((congrArg (homMap X · (𝟙 I')) (homMap_id X P I)).trans (homMap_id X _ I'))
  map_comp g h := by
    apply Arrow.hom_ext <;>
      simp only [Arrow.homMk_left, Arrow.homMk_right, Arrow.comp_left, Arrow.comp_right,
        tensorTotalMap_comp, homMap_comp, Category.comp_id]

/-- If the evaluation morphism is a quasi-isomorphism for `P'`, then it is one for every retract of
`P'`. -/
theorem evaluationMap_quasiIso_of_retract
    {P P' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (ρ : Retract P P')
    [QuasiIso (evaluationMap X P' I I')] :
    QuasiIso (evaluationMap X P I I') :=
  quasiIso_of_retractArrow (ρ.map (evaluationArrowFunctor X I I'))

/-- The evaluation morphism is a quasi-isomorphism for `P = 0`. -/
theorem evaluationMap_quasiIso_of_isZero
    {P : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (hP : IsZero P) :
    QuasiIso (evaluationMap X P I I') := by
  have h₁ := tensorTotal_isZero_of_isZero_right X (sheafHomComplex X I I').obj hP
  have h₂ := sheafHomComplex_isZero_of_isZero X (sheafHomComplex_isZero_of_isZero X hP I) I'
  have : IsIso (evaluationMap X P I I') := ⟨0, h₁.eq_of_src _ _, h₂.eq_of_src _ _⟩
  infer_instance

/-- Let the short complex `S` split in each degree. If the evaluation morphism is a
quasi-isomorphism for `S.X₁` and `S.X₃`, then it is one for `S.X₂`. -/
theorem evaluationMap_quasiIso_of_degreewiseSplit
    (S : ShortComplex
      (CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ))
    (σ : ∀ q : ℤ, (S.map (HomologicalComplex.eval _ _ q)).Splitting)
    [QuasiIso (evaluationMap X S.X₁ I I')] [QuasiIso (evaluationMap X S.X₃ I I')] :
    QuasiIso (evaluationMap X S.X₂ I I') := by
  let φ : tensorTotalShortComplex X (sheafHomComplex X I I').obj S ⟶
      internalHomShortComplex X (internalHomShortComplex X S I) I' :=
    { τ₁ := evaluationMap X S.X₁ I I'
      τ₂ := evaluationMap X S.X₂ I I'
      τ₃ := evaluationMap X S.X₃ I I'
      comm₁₂ := (Arrow.w ((evaluationArrowFunctor X I I').map S.f)).symm
      comm₂₃ := (Arrow.w ((evaluationArrowFunctor X I I').map S.g)).symm }
  have : QuasiIso φ.τ₁ := ‹QuasiIso (evaluationMap X S.X₁ I I')›
  have : QuasiIso φ.τ₃ := ‹QuasiIso (evaluationMap X S.X₃ I I')›
  exact DCAG.TotalComplexQuasiIso.quasiIso_τ₂ φ
    (tensorTotalShortComplex_shortExact X (sheafHomComplex X I I').obj S σ)
    (HomologicalComplex.shortExact_of_degreewise_shortExact _
      (fun n ↦ (internalHomTermwiseSplitting X (internalHomShortComplex X S I) I'
        (fun q ↦ internalHomTermwiseSplitting X S I σ q) n).shortExact))

variable [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Let `P` be bounded with terms that are direct summands of finite free modules. Then the
evaluation morphism `Tot(SheafHom(I, I') ⊗ P) ⟶ SheafHom(SheafHom(P, I), I')` is a
quasi-isomorphism. -/
theorem evaluationMap_quasiIso_of_isFiniteFreeSummand
    (P : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (hbdd : {i : ℤ | ¬ IsZero (P.X i)}.Finite)
    (hterm : ∀ i, IsFiniteFreeSummand X (P.X i)) :
    QuasiIso (evaluationMap X P I I') := by
  let Q : ObjectProperty (CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) := fun P ↦
    QuasiIso (evaluationMap X P I I')
  have : Q.IsStableUnderRetracts :=
    ⟨fun ρ (_ : QuasiIso _) ↦ evaluationMap_quasiIso_of_retract X I I' ρ⟩
  refine prop_of_isFiniteFreeSummand X Q (fun _ ↦ evaluationMap_quasiIso_of_isZero X I I')
    (fun S σ (_ : QuasiIso _) (_ : QuasiIso _) ↦
      evaluationMap_quasiIso_of_degreewiseSplit X I I' S σ) (fun k ↦ ?_) P hbdd hterm
  have := isIso_evaluationMap_of_unitSource X k (HomologicalComplex.singleObjXSelf (.up ℤ) k _)
    (HomologicalComplex.isZero_single_obj_X (.up ℤ) k _) I I'
  exact inferInstanceAs (QuasiIso _)

/-- The evaluation morphism `Tot(SheafHom(I, I') ⊗ P) ⟶ SheafHom(SheafHom(P, I), I')` is a
quasi-isomorphism for a strictly perfect complex `P`. -/
theorem quasiIso_evaluationMap_of_isStrictlyPerfect
    (P I I' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (hP : IsStrictlyPerfect (ringSheaf X.O) P)
    [I.IsKInjective] [I'.IsKInjective] :
    QuasiIso (evaluationMap X P I I') :=
  evaluationMap_quasiIso_of_isFiniteFreeSummand X I I' P hP.bounded
    (fun i ↦ IsDirectSummandOfFiniteFree.isFiniteFreeSummand X (hP.termDirectSummand i))

end AlgebraicGeometry.RingedSite

end
