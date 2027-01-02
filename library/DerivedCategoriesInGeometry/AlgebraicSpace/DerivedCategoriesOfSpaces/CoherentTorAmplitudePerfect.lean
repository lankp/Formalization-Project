/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/CoherentTorAmplitudePerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; notation.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PseudoCoherentIffCoherentHomology
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineQuasicoherentDerivedPerfectModel
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedAffineTorAmplitude
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.TorAmplitudeEtalePullbackTests
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.TorAmplitudeQuasiCoherentLocal

/-!
# Coherent cohomology and finite Tor amplitude give perfectness on a locally Noetherian space

Let `X` be a locally Noetherian algebraic space and `E ∈ D_QCoh(𝒪_X)` with coherent cohomology
sheaves and Tor amplitude in `[a, b]`. Then `E` is perfect.

## Main results

* `AlgebraicGeometry.Space.hasTorAmplitude_smallEtaleDerivedModulePullback_of_isEtale`: Tor
  amplitude passes to the derived pullback along a separated étale morphism.
* `AlgebraicGeometry.Space.isPerfect_of_isCoherent_homology_of_hasTorAmplitude`: the perfectness
  criterion.

## References

* [Stacks Project, Tag 08G8](https://stacks.math.columbia.edu/tag/08G8)
* [Stacks Project, Tag 0658](https://stacks.math.columbia.edu/tag/0658)
* [Stacks Project, Tag 066E](https://stacks.math.columbia.edu/tag/066E)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

-- `SheafOfModules.hasBinBiprod`, universe-polymorphic in the module universe, gives a second
-- route to the biproducts of sheaves of modules, and the derived tensor product of the small étale
-- site no longer elaborates against it: the two routes leave the module universe stuck at
-- `max ?v ?w =?= u`.
attribute [-instance] SheafOfModules.hasBinBiprod

universe u

namespace AlgebraicGeometry.Space

open DCAG.SheafOfModules (DerivedTensorProduct)

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Tor amplitude passes to the derived pullback along a separated étale morphism.** For
`f : X ⟶ Y` separated and étale and `E ∈ D(𝒪_Y)` of Tor amplitude in `[a, b]`, the derived pullback
`Lf^*E` has Tor amplitude in `[a, b]`. -/
theorem hasTorAmplitude_smallEtaleDerivedModulePullback_of_isEtale {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) (hsep : IsSeparated B S hS f.hom)
    (E : DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2)) (a b : ℤ)
    (h : DerivedTensorProduct.HasTorAmplitude.{u + 1, u, u}
      (smallEtaleDerivedTensorProduct B S hS Y) E a b) :
    DerivedTensorProduct.HasTorAmplitude.{u + 1, u, u} (smallEtaleDerivedTensorProduct B S hS X)
      ((smallEtaleDerivedModulePullback B S hS f).obj E) a b :=
  hasTorAmplitude_of_forall_modulePullback B S hS f hf hsep _ _ a b fun N i hi ↦
    ((modulePullback B S hS f).map_isZero (h N i hi)).of_iso
      (etaleTensorHomologyIso B S hS f hf E N i)

/-- Let `U` be affine and `E ∈ D_QCoh(𝒪_{yoneda.obj U})` of finite Tor amplitude with `RΓ(U, E)`
pseudo-coherent.  Then `E` has a strictly perfect model. -/
theorem hasStrictlyPerfectModel_of_hasTorAmplitude_representedAffine (U : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    (E : DerivedCategory (Modules.{u, u} B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)))
    (hE : QcohDerived B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ E)
    (hpc : DCAG.PseudoCoherence.IsPseudoCoherent
      ((representedAffineDerivedSections B S hS U).obj E))
    (a b : ℤ) (htor : DerivedTensorProduct.HasTorAmplitude.{u + 1, u, u}
      (smallEtaleDerivedTensorProduct B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩)
      E a b) :
    HasStrictlyPerfectModel B S hS (Y := ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩) E := by
  let M := (representedAffineDerivedSections B S hS U).obj E
  have := isIso_representedAffineDerivedAdjunction_counit_app B S hS U E hE
  let e : (representedAffineDerivedAssociated B S hS U).obj M ≅ E :=
    asIso ((representedAffineDerivedAdjunction B S hS U).counit.app E)
  have htorM := (hasTorAmplitude_representedAffineDerivedAssociated_iff B S hS U M a b).1
    (htor.of_iso e.symm)
  obtain ⟨F, hF, hFGE, hFLE, ⟨eF⟩⟩ :=
    (DCAG.TorAmplitude.hasTorAmplitudeCanonical_iff_hasFlatRepresentative _ M a b).1 htorM
  have hMperf : DCAG.Perfect.IsPerfect M :=
    ((DCAG.Perfect.isPerfect_iff_pseudoCoherent_and_finiteTorDimension.{u, u} M).1.2
      ⟨hpc, a, b, F, hF, hFGE, hFLE, ⟨eF⟩⟩)
  obtain ⟨P, hP, hPb, ⟨eP⟩⟩ :=
    hasStrictlyPerfectModel_representedAffineDerivedAssociated_obj B S hS U M hMperf
  exact ⟨P, hP, hPb, ⟨e.symm ≪≫ eP⟩⟩

/-- **Coherent cohomology and finite Tor amplitude give perfectness.** Let `X` be a locally
Noetherian algebraic space and `E ∈ D_QCoh(𝒪_X)` an object whose cohomology sheaves are coherent and
which has Tor amplitude in `[a, b]`. Then `E` is perfect. -/
theorem isPerfect_of_isCoherent_homology_of_hasTorAmplitude (X : AlgebraicSpaces B S hS)
    (hN : HasEtaleLocalProperty B S hS X.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (hE : QcohDerived B S hS X E)
    (hcoh : ∀ i : ℤ, IsCoherent B S hS X.1 X.2
      ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) i).obj E))
    (a b : ℤ)
    (htor : DerivedTensorProduct.HasTorAmplitude.{u + 1, u, u}
      (smallEtaleDerivedTensorProduct B S hS X) E a b) :
    RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) E := by
  set T := smallEtaleDerivedTensorProduct B S hS X
  have hb : ∀ i : ℤ, b < i →
      IsZero ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) i).obj E) :=
    fun i hi ↦ (htor _ i (by simp only [Set.mem_Icc]; lia)).of_iso
      ((DerivedCategory.homologyFunctor _ i).mapIso (T.unitIso E).symm)
  refine isPerfect_of_hasStrictlyPerfectModel_chart E fun U ↦
    ⟨fun W _ ↦ IsAffineChart B S hS X.1 W, generate_isAffineChart_mem_topology B S hS X U,
      fun W g hW ↦ ?_⟩
  have hWa : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj W)) :=
    hW
  let p := chartToSpace B S hS X W
  have hp := isEtale_chartToSpace B S hS X W
  refine hasStrictlyPerfectModel_of_hasTorAmplitude_representedAffine B S hS _ _
    (derivedQuasicoherent_smallEtaleDerivedModulePullback _ _ _ p E hE) ?_ a b
    (hasTorAmplitude_smallEtaleDerivedModulePullback_of_isEtale B S hS p hp
      (isSeparated_of_isEtale_of_isAffine B S hS X.2 _ hWa p.hom hp) E a b htor)
  exact (DCAG.PseudoCoherence.pseudoCoherent_iff_pseudoCoherentFrom_all_iff_finiteProjective
    _ 0).1.2 fun m ↦ isPseudoCoherentFrom_representedAffineDerivedSections_chart X hN E hE m
      (fun i _ ↦ hcoh i) b hb W hW

end AlgebraicGeometry.Space

end
