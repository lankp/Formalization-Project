/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/EvaluationPerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.Existence
public import Preliminaries.CohomologyOnSites.InternalHom.EvaluationLocality
public import Preliminaries.CohomologyOnSites.InternalHom.EvaluationStrictlyPerfect
public import Preliminaries.CohomologyOnSites.KFlat.RestrictionToSlice
public import Preliminaries.CohomologyOnSites.KFlat.StrictlyPerfectIsKFlat
public import Preliminaries.CohomologyOnSites.Perfect.PerfectObjects
import Preliminaries.Tags.StacksAttribute

/-!
# The evaluation morphism for a perfect object

Let `(C, O)` be a ringed site and `K` a perfect object of `D(O)`. The morphism
`RSheafHom(L, M) ⊗ᴸ K ⟶ RSheafHom(RSheafHom(K, L), M)` is an isomorphism for all `L` and `M`. In
particular `K ⟶ (K^∨)^∨` is an isomorphism, where `K^∨ = RSheafHom(K, O)`.

## Main results

* `AlgebraicGeometry.RingedSite.isIso_derivedSheafHomEvaluation_of_isPerfect`: the first statement.
* `AlgebraicGeometry.RingedSite.isIso_derivedBidual_of_isPerfect`: the second statement.

## References

* [Stacks Project, Tag 08JJ](https://stacks.math.columbia.edu/tag/08JJ)
* [Stacks Project, Tag 0A92](https://stacks.math.columbia.edu/tag/0A92)
* [Stacks Project, Tag 0A97](https://stacks.math.columbia.edu/tag/0A97)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf sheafTensor)

universe u

namespace AlgebraicGeometry.RingedSite

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms
  ringSheafOverSectionsCommRing

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]

omit [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})] in
/-- Let `A` and `A₀` be K-flat complexes which are isomorphic in `D(O)`, and let `B` and `C` be
K-injective. If `Tot(SheafHom(B, C) ⊗ A) ⟶ SheafHom(SheafHom(A, B), C)` is a quasi-isomorphism, then
so is the morphism for `A₀`. -/
private theorem quasiIso_evaluationMap_of_quasiIsoModels
    {A A₀ B C : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (hA : DCAG.SheafOfModules.IsKFlat X.O A)
    (hA₀ : DCAG.SheafOfModules.IsKFlat X.O A₀)
    [B.IsKInjective] [C.IsKInjective]
    (e : DerivedCategory.Q.obj A ≅ DerivedCategory.Q.obj A₀)
    (h : QuasiIso (evaluationMap X A B C)) :
    QuasiIso (evaluationMap X A₀ B C) :=
  (isIso_derivedSheafHomEvaluation_iff_quasiIso_ofModels X
      (DCAG.SheafOfModules.canonicalDerivedTensorProduct X) (derivedInternalHomOfBifunctor X)
      (DerivedCategory.Q.obj A₀) (DerivedCategory.Q.obj B) (DerivedCategory.Q.obj C)
      hA₀ (Iso.refl _) (Iso.refl _) (Iso.refl _)).1
    ((isIso_derivedSheafHomEvaluation_iff_quasiIso_ofModels X
      (DCAG.SheafOfModules.canonicalDerivedTensorProduct X) (derivedInternalHomOfBifunctor X)
      (DerivedCategory.Q.obj A₀) (DerivedCategory.Q.obj B) (DerivedCategory.Q.obj C)
      hA e (Iso.refl _) (Iso.refl _)).2 h)

section Perfect

variable (T : DCAG.SheafOfModules.DerivedTensorProduct X) (Hd : DerivedInternalHom X)

omit [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})] in
/-- If `K` is perfect, then `RSheafHom(L, M) ⊗ᴸ K ⟶ RSheafHom(RSheafHom(K, L), M)` is an
isomorphism. -/
theorem isIso_derivedSheafHomEvaluation_of_isPerfect
    (K L M : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)))
    (hK : X.IsPerfect K) :
    IsIso (derivedSheafHomEvaluation X T Hd K L M) := by
  obtain ⟨E, hE, ⟨eE⟩⟩ := hK
  obtain ⟨ι, V, hV, hP⟩ := exists_coversTop_isStrictlyPerfect_of_isPerfectComplex X E hE
  obtain ⟨A, fA, hAkf, hAflat, hAq, hAepi, hArestr⟩ :=
    DCAG.SheafOfModules.KFlatRestriction.exists_kFlatResolution_restriction_forall X.O E
  have : IsIso (DerivedCategory.Q.map fA) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hAq
  refine isIso_derivedSheafHomEvaluation_of_coversTop X T Hd K L M hAkf
    (asIso (DerivedCategory.Q.map fA) ≪≫ eE) (kInjectiveModelIso X L) (kInjectiveModelIso X M) hV ?_
  intro i
  obtain ⟨P, hPsp, q, hq⟩ := hP i
  have : (SheafOfModules.overFunctor.{u} (ringSheaf X.O) (V i)).PreservesHomology :=
    DCAG.SheafOfModules.preservesHomology_overFunctor (V i)
  have hKi (N : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
      [N.IsKInjective] :
      (show CochainComplex (SheafOfModules.{u}
        (ringSheaf (X.over (V i)).O)) ℤ from
        restrictComplex X N (V i)).IsKInjective :=
    DCAG.Cohomology.Localization.isKInjective_over X.J
      (ringSheaf X.O) (V i) N
  have := hKi (kInjectiveModel X L)
  have := hKi (kInjectiveModel X M)
  have : IsIso (DerivedCategory.Q.map q) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 inferInstance
  let e := asIso (DerivedCategory.Q.map q)
  have : IsIso (DerivedCategory.Q.map (restrictComplexMap X (V i) fA)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 inferInstance
  exact quasiIso_evaluationMap_of_quasiIsoModels (X.over (V i))
    (kFlat_of_isStrictlyPerfect (X.over (V i)) P hPsp) (hArestr (V i))
    (e ≪≫ (asIso (DerivedCategory.Q.map (restrictComplexMap X (V i) fA))).symm)
    (quasiIso_evaluationMap_of_isStrictlyPerfect (X.over (V i)) P _ _ hPsp)

omit [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})] in
/-- For `K` perfect the canonical map `K ⟶ (K^∨)^∨` is an isomorphism, where `K^∨` is
`RSheafHom(K, O)`. -/
@[stacks 08JJ "the canonical map `K ⟶ (K^∨)^∨` is an isomorphism for perfect `K`"]
theorem isIso_derivedBidual_of_isPerfect
    (K : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)))
    (hK : X.IsPerfect K) :
    IsIso (derivedBidual X T K) :=
  (isIso_derivedBidual_iff X T K).2
    (isIso_derivedSheafHomEvaluation_of_isPerfect X T (derivedInternalHomOfBifunctor X) K
      (derivedStructureSheaf X) (derivedStructureSheaf X) hK)

end Perfect

end AlgebraicGeometry.RingedSite

end
