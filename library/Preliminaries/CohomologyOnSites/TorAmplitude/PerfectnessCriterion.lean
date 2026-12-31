/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/TorAmplitude/PerfectnessCriterionGeneral.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/TorAmplitude/PerfectnessCriterion.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/TorAmplitude/PerfectnessFromTorAmplitude.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; one proof in all universes, without
the brutal truncation; docstrings.
-/
module

public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOnSites.DerivedTensor.Existence
public import Preliminaries.CohomologyOnSites.Perfect.LocalModelsGeneral
public import Preliminaries.CohomologyOnSites.PseudoCoherent.BoundedAboveApproximations
public import Preliminaries.CohomologyOnSites.PseudoCoherent.LocalNature
public import Preliminaries.CohomologyOnSites.Slice.Sheafification
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.FiniteFreeSummands
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.Truncations
public import Preliminaries.CohomologyOnSites.TorAmplitude.FlatOpcycles
public import Preliminaries.CohomologyOnSites.TorAmplitude.Restriction
public import Preliminaries.DerivedCategories.DerivedCategory.TruncGEIsoOfCohomologyIsomorphisms
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Characterization
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorCoherence
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
import Preliminaries.Tags.StacksAttribute

/-!
# Tor-amplitude and perfect objects

Let `(C, O)` be a ringed site. An object of `D(O)` with tor-amplitude in `[a, b]` that is
`(a - 1)`-pseudo-coherent is perfect.

Locally there is an approximation `P ⟶ E` in the degrees `≥ a - 1` by a strictly perfect complex
with terms in the degrees `≤ b`. Then `τ_{≥a} P` is isomorphic to `E`, and `P^a / d(P^{a-1})` is
flat and of finite presentation. So it is locally a direct summand of a finite free module, and
`τ_{≥a} P` is locally strictly perfect.

## Main results

* `DCAG.SheafOfModules.DerivedTensorProduct.isPerfect_of_hasTorAmplitude`

## References

* [Stacks Project, Tag 08G7](https://stacks.math.columbia.edu/tag/08G7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CochainComplex
open DCAG.SheafOfModules.LocalCokernel
open DCAG.SheafOfModules.Tensor (ringSheaf sheafTensor)

universe u d

namespace DCAG.SheafOfModules.DerivedTensorProduct

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable {X : RingedSite.{u, u, u}} [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasDerivedCategory.{d} (RingedSite.Modules.{u, u, u} X)]
  [(sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ M, ((sheafTensor.{u, u, u, u, u} X.O).obj M).Additive]
  [∀ (K L : CochainComplex (RingedSite.Modules.{u, u, u} X) ℤ),
    HomologicalComplex.HasMapBifunctor K L (sheafTensor X.O) (ComplexShape.up ℤ)]

/-- Let `P ⟶ K` be an approximation in the degrees `≥ a - 1` by a strictly perfect complex with
terms in the degrees `≤ b`, where `K` has tor-amplitude in `[a, ∞)`. Then `τ_{≥a} P` is isomorphic
to `K` in `D(O)`, and `P^a / d(P^{a-1})` is flat and of finite presentation. -/
theorem isFlat_opcycles_of_isApproximation [∀ U : X.C, HasSheafify (X.J.over U) AddCommGrpCat.{u}]
    [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (T : DerivedTensorProduct.{u, u, u, d} X) {P K : CochainComplex (RingedSite.Modules.{u, u, u} X)
      ℤ}
    (hP : IsStrictlyPerfect (ringSheaf X.O) P) {a b : ℤ} (hb : ∀ i, b < i → IsZero (P.X i))
    {α : P ⟶ K}
    (hα : IsApproximation α (a - 1)) (hK : HasTorAmplitudeGE T (DerivedCategory.Q.obj K) a) :
    Nonempty (DerivedCategory.Q.obj (P.truncGE a) ≅ DerivedCategory.Q.obj K) ∧
      AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := X.O) (P.opcycles a) ∧
      (P.opcycles a).IsFinitePresentation := by
  have := isGE_of_hasTorAmplitudeGE T _ a hK
  have : P.IsStrictlyLE b := (isStrictlyLE_iff _ _).2 hb
  obtain ⟨e⟩ := exists_iso_Q_truncGE_of_isIso_homologyMap a α fun i hi ↦ hα.1 i (by lia)
  have h (i : ℤ) := isFinitePresentation_of_isDirectSummandOfFiniteFree (ringSheaf X.O) _
    (hP.termDirectSummand i)
  have := h a
  have := h (a - 1)
  exact ⟨⟨e⟩, isFlat_opcycles_of_hasTorAmplitudeGE_truncGE T P a b
    (fun i ↦ isFlat_X_of_isStrictlyPerfect hP i) (hK.of_iso e),
    (_root_.SheafOfModules.isFinitePresentation _).prop_of_iso (P.opcyclesIsoCokernelD a).symm
      (isFinitePresentation_cokernel X (P.d (a - 1) a))⟩

variable [∀ U : X.C, HasSheafify (X.J.over U) AddCommGrpCat.{u}]
  [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]

attribute [local instance] RingedSite.iterHasSheafify RingedSite.iterWEq
  RingedSite.iterHasSheafifyAll RingedSite.iterWEqAll
  RingedSite.sliceRestrictionPreservesFiniteLimits
      RingedSite.sliceRestrictionPreservesFiniteColimits

omit [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasDerivedCategory.{d} (RingedSite.Modules.{u, u, u} X)]
  [(sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ M, ((sheafTensor.{u, u, u, u, u} X.O).obj M).Additive]
  [∀ (K L : CochainComplex (RingedSite.Modules.{u, u, u} X) ℤ),
    HomologicalComplex.HasMapBifunctor K L (sheafTensor X.O) (ComplexShape.up ℤ)] in
/-- Let `P` be a strictly perfect complex over `V` such that `P^a / d(P^{a-1})` is flat and of
finite presentation. Then `τ_{≥a} P` is strictly perfect over the objects of a covering of `V`. -/
theorem exists_coveringSieve_isStrictlyPerfect_truncGE {V : X.C}
    {P : CochainComplex (_root_.SheafOfModules.{u} ((ringSheaf X.O).over V)) ℤ}
    (hP : IsStrictlyPerfect ((ringSheaf X.O).over V) P) (a : ℤ)
    (hflat : AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := X.O.over V) (P.opcycles a))
    (hfp : (P.opcycles a).IsFinitePresentation) :
    ∃ S : Sieve V, S ∈ X.J V ∧ ∀ ⦃W : X.C⦄ (g : W ⟶ V), S g →
      IsStrictlyPerfect ((ringSheaf X.O).over W)
        (((_root_.SheafOfModules.overMap.{u} (ringSheaf X.O) g).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (P.truncGE a)) := by
  have : _root_.SheafOfModules.IsFinitePresentation
      (R := commRingSheafToRingSheaf.{u, u, u} (X.O.over V)) (P.opcycles a) := hfp
  obtain ⟨S, hS, h⟩ := exists_coveringSieve_isDirectSummandOfFiniteFree_overMap V X.O
    (P.opcycles a) hflat (Over.mk (𝟙 V))
  refine ⟨Sieve.overEquiv _ S, (X.J.mem_over_iff S).1 hS, fun W g hg ↦ ?_⟩
  let F := _root_.SheafOfModules.overMap.{u} (ringSheaf X.O) g
  have := overMap_preservesFiniteColimits (R := ringSheaf X.O) g
  have hF : IsDirectSummandOfFiniteFree ((ringSheaf X.O).over W) (F.obj (P.opcycles a)) := by
    have h' := h _ ((Sieve.overEquiv_iff _ _).1 hg)
    simp only [Over.mk_left, Over.mk_hom, Category.comp_id] at h'
    exact h'
  refine (_root_.SheafOfModules.isStrictlyPerfect_overMap (ringSheaf X.O) g hP).of_ne a
    (.of_iso _ (F.mapIso (P.truncGEXIsoOpcycles a)) hF) fun i hi ↦ ?_
  obtain h | h := lt_or_gt_of_ne hi
  · exact .inl (F.map_isZero ((P.truncGE a).isZero_of_isStrictlyGE a i h))
  · exact .inr ⟨F.mapIso (P.truncGEXIso a i h)⟩

variable [hSliceDerived : ∀ U : X.C, HasDerivedCategory.{d} (RingedSite.Modules.{u, u, u}
    (X.over U))]
  [∀ U : X.C, (sheafTensor.{u, u, u, u, u} (X.over U).O).Additive]
  [∀ (U : X.C) M, ((sheafTensor.{u, u, u, u, u} (X.over U).O).obj M).Additive]
  [∀ (U : X.C) (K L : CochainComplex (RingedSite.Modules.{u, u, u} (X.over U)) ℤ),
    HomologicalComplex.HasMapBifunctor K L (sheafTensor (X.over U).O) (ComplexShape.up ℤ)]

attribute [local instance] RingedSite.sliceHasDerivedCategory sliceDerived sliceTensorAdditive
  sliceTensorObjAdditive sliceHasMapBifunctor

/-- Let `K` be a complex with tor-amplitude in `[a, ∞)`, and let `P ⟶ K|_V` be an approximation in
the degrees `≥ a - 1` by a strictly perfect complex with terms in the degrees `≤ b`. Then `K` is
isomorphic in the derived category to a strictly perfect complex over the objects of a covering of
`V`. -/
theorem exists_coveringSieve_isStrictlyPerfect_of_isApproximation
    (T : DerivedTensorProduct.{u, u, u, d} X) {K : CochainComplex (RingedSite.Modules.{u, u, u} X)
      ℤ}
    {a b : ℤ} (hK : HasTorAmplitudeGE T (DerivedCategory.Q.obj K) a) {V : X.C}
    {P : CochainComplex (_root_.SheafOfModules.{u} ((ringSheaf X.O).over V)) ℤ}
    (hP : IsStrictlyPerfect ((ringSheaf X.O).over V) P)
    (hb : ∀ i, b < i → IsZero (P.X i)) {α : P ⟶ X.restrictComplex K V}
    (hα : IsApproximation α (a - 1)) :
    ∃ S : Sieve V, S ∈ X.J V ∧ ∀ ⦃W : X.C⦄ (g : W ⟶ V), S g →
      ∃ Q : CochainComplex (_root_.SheafOfModules.{u} ((ringSheaf X.O).over W)) ℤ,
        IsStrictlyPerfect ((ringSheaf X.O).over W) Q ∧
          Nonempty (DerivedCategory.Q.obj Q ≅ DerivedCategory.Q.obj (X.restrictComplex K W)) := by
  let F := _root_.SheafOfModules.overFunctor.{u} (ringSheaf X.O) V
  obtain ⟨⟨e⟩, hflat, hfp⟩ := isFlat_opcycles_of_isApproximation (X := X.over V)
    (canonicalDerivedTensorProduct.{u, u, d} (X.over V)) hP hb hα
    ((hasTorAmplitudeGE_derivedRestriction T V _ _ a hK).of_iso
      (F.mapDerivedCategoryFactors.app K).symm)
  obtain ⟨S, hS, h⟩ := exists_coveringSieve_isStrictlyPerfect_truncGE hP a hflat hfp
  refine ⟨S, hS, fun W g hg ↦ ⟨_, h g hg, ⟨?_⟩⟩⟩
  have := overMap_preservesFiniteColimits (R := ringSheaf X.O) g
  have := overMap_preservesFiniteLimits (R := ringSheaf X.O) g
  let G := _root_.SheafOfModules.overMap.{u} (ringSheaf X.O) g
  exact (G.mapDerivedCategoryFactors.app (P.truncGE a)).symm ≪≫ G.mapDerivedCategory.mapIso e ≪≫
    X.restrictComplexOverMapIso K g

/-- **Tag 08G7.** An object of `D(O)` with tor-amplitude in `[a, b]` that is
`(a - 1)`-pseudo-coherent is perfect. -/
@[stacks 08G7]
theorem isPerfect_of_hasTorAmplitude (T : DerivedTensorProduct.{u, u, u, d} X)
    (E : RingedSite.DerivedModules.{u, u, u, d} X) (a b : ℤ) (hab : a ≤ b)
    (hamp : HasTorAmplitude T E a b) (hE : X.IsPseudoCoherentFrom E (a - 1)) : X.IsPerfect E := by
  let R := ringSheaf X.O
  let K := DerivedCategory.Q.objPreimage E
  let eK : DerivedCategory.Q.obj K ≅ E := DerivedCategory.Q.objObjPreimageIso E
  have h0 (i : ℤ) (hi : b < i) : IsZero (K.homology i) :=
    (isZero_homology_of_hasTorAmplitude T E hamp (Set.notMem_Icc_of_gt hi)).of_iso
      (((DerivedCategory.homologyFunctorFactors _ i).app K).symm ≪≫
        (DerivedCategory.homologyFunctor _ i).mapIso eK)
  refine RingedSite.isPerfect_of_forall_coveringFamily_strictlyPerfect_general X E fun U ↦ ?_
  obtain ⟨S, hS, h⟩ := RingedSite.exists_isApproximation_of_isZero_homology (by lia : a - 1 ≤ b)
    (X.isPseudoCoherentComplexFrom_of_iso E _ hE K eK) h0 U
  obtain ⟨S', hS', h'⟩ := X.J.exists_mem_of_locally hS (fun V _ ↦
    ∃ Q : CochainComplex (_root_.SheafOfModules.{u} ((ringSheaf X.O).over V)) ℤ, IsStrictlyPerfect
        (R.over V) Q ∧
      Nonempty (DerivedCategory.Q.obj Q ≅ DerivedCategory.Q.obj (X.restrictComplex K V))) (by
    rintro V _ ⟨V', c, f, hf, rfl⟩
    obtain ⟨P, hP, hb, α, hα⟩ := h f hf
    obtain ⟨T', hT', hQ⟩ := exists_coveringSieve_isStrictlyPerfect_of_isApproximation T
      ((hasTorAmplitudeGE_of_hasTorAmplitude T E a b hamp).of_iso eK) hP hb hα
    exact ⟨T'.pullback c, X.J.pullback_stable c hT', fun W g hg ↦ hQ _ hg⟩)
  refine ⟨S'.arrows, by rwa [Sieve.generate_sieve], fun V f hf ↦ ?_⟩
  obtain ⟨Q, hQ, ⟨e⟩⟩ := h' f hf
  let F := _root_.SheafOfModules.overFunctor.{u} R V
  exact ⟨Q, hQ, ⟨e ≪≫ (F.mapDerivedCategoryFactors.app K).symm ≪≫ F.mapDerivedCategory.mapIso eK⟩⟩

end DCAG.SheafOfModules.DerivedTensorProduct

end
