/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/SupportedPerfectAnnihilator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SupportedPerfectGenerator
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedSheafHomQuasicoherent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectCompactQcqs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ApproximationQcqs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.QcqsUnitCompact
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EtaleAdjunction
public import Preliminaries.CohomologyOnSites.DerivedTensor.UnitLeftIso
public import Preliminaries.Injectives.DerivedCategory.LocallySmall
public import Preliminaries.DerivedCategories.LocallySmallCompactFactorization
import Preliminaries.Tags.StacksAttribute

/-!
# Perfect complexes that annihilate a morphism to a complex with support

Let `X` be a quasi-compact quasi-separated algebraic space, `T` a closed subset of `|X|` with
quasi-compact complement `U`, and `α : P ⟶ E` a morphism in `D_QCoh(𝒪_X)` with `E` supported on `T`.
Suppose that `P` is perfect, or that `P` is pseudo-coherent and `E` bounded below. Then `RHom(P, E)`
is supported on `T`, and `α` corresponds to a morphism `𝒪_X ⟶ RHom(P, E)`. The category
`D_QCoh,T(𝒪_X)` has a perfect generator. So there is a morphism `I ⟶ 𝒪_X` from a perfect complex
that is an isomorphism over `U` and whose composite with `𝒪_X ⟶ RHom(P, E)` is zero.

## Main results

* `AlgebraicGeometry.Space.cohomologySupportedOn_smallEtaleDerivedSheafHom_of_isPerfect`,
  `AlgebraicGeometry.Space.cohomologySupportedOn_smallEtaleDerivedSheafHom_of_isPseudoCoherent`:
  `RHom(P, E)` is supported on `T`.
* `AlgebraicGeometry.Space.exists_isPerfect_comp_tensor_eq_zero_of_cohomologySupportedOn`: the
  theorem.

## References

* [Stacks Project, Tag 0AEE](https://stacks.math.columbia.edu/tag/0AEE)
* [Stacks Project, Tag 0A8A](https://stacks.math.columbia.edu/tag/0A8A)
* [Stacks Project, Tag 0AEC](https://stacks.math.columbia.edu/tag/0AEC)
* [Stacks Project, Tag 09SN](https://stacks.math.columbia.edu/tag/09SN)
* [Stacks Project, Tag 094A](https://stacks.math.columbia.edu/tag/094A)
* [Stacks Project, Tag 09SP](https://stacks.math.columbia.edu/tag/09SP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback

attribute [local instance] pointTopology

/-- The isomorphism `𝒪_X ⊗^L P ≅ P`. -/
def smallEtaleDerivedTensorUnitLeftIso (X : AlgebraicSpaces B S hS)
    (P : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) :
    (((smallEtaleDerivedTensorProduct B S hS X).tensor).obj (unitDerived X)).obj P ≅ P :=
  (smallEtaleDerivedTensorProduct B S hS X).unitLeftIso P

/-- Let `X` be quasi-separated and `T` a closed subset of `|X|` with quasi-compact complement. The
inclusion of the open subspace with points `|X| ∖ T` is quasi-compact. -/
private theorem isQuasiCompact_ι_of_isCompact_compl (X : AlgebraicSpaces B S hS)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (T : Set (points B S hS X.1)) (hT : IsClosed T) (hTc : IsCompact Tᶜ) :
    IsQuasiCompact B S hS
      ((openSubspacesOrderIso B S hS X.1 X.2).symm ⟨Tᶜ, hT.isOpen_compl⟩).1.ι :=
  isQuasiCompact_of_isQuasiCompactSpace B S hS X.2 hXqs
    (isQuasiCompactSpace_of_isCompact_range B S hS X.2
      ((openSubspacesOrderIso B S hS X.1 X.2).symm ⟨Tᶜ, hT.isOpen_compl⟩).2
      (by rwa [range_openSubspacesOrderIso_symm B S hS X.1 X.2 T hT])) _

/-- The restriction of `E` to the complement of `T` is zero if and only if `E` is supported on `T`.
-/
private theorem isZero_etaleModulePullback_openSubspaceHom_iff (X : AlgebraicSpaces B S hS)
    (T : Set (points B S hS X.1)) (hT : IsClosed T)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) :
    IsZero ((etaleModulePullback.{u, u} B S hS
        (openSubspaceHom B S hS
          ((openSubspacesOrderIso B S hS X.1 X.2).symm ⟨Tᶜ, hT.isOpen_compl⟩).1
          ((openSubspacesOrderIso B S hS X.1 X.2).symm ⟨Tᶜ, hT.isOpen_compl⟩).2)
        (isEtale_openSubspaceHom B S hS _ _)).mapDerivedCategory.obj E) ↔
      CohomologySupportedOn B S hS X.1 X.2 T E := by
  let G := (openSubspacesOrderIso B S hS X.1 X.2).symm ⟨Tᶜ, hT.isOpen_compl⟩
  have hrange : Set.range (pointsMap B S hS (openSubspaceSpace B S hS G.1 G.2).1
      (openSubspaceHom B S hS G.1 G.2).hom) = Tᶜ :=
    range_openSubspacesOrderIso_symm B S hS X.1 X.2 T hT
  refine ⟨fun h => ?_, fun h => isZero_etaleModulePullback_mapDerivedCategory_of_disjoint B S hS _ _
    T E h (by rw [hrange]; exact disjoint_compl_left)⟩
  have h' := cohomologySupportedOn_compl_range_of_isZero_etaleModulePullback B S hS _ _ _ h
  rwa [hrange, compl_compl] at h'

/-- If `P` is perfect and `E` is supported on `T`, then `RHom(P, E)` is supported on `T`. -/
theorem cohomologySupportedOn_smallEtaleDerivedSheafHom_of_isPerfect (X : AlgebraicSpaces B S hS)
    (T : Set (points B S hS X.1)) (hT : IsClosed T)
    (P E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hP : (smallEtaleRingedSite B S hS X.1 X.2).IsPerfect P)
    (hE : CohomologySupportedOn B S hS X.1 X.2 T E) :
    CohomologySupportedOn B S hS X.1 X.2 T
      (((smallEtaleDerivedSheafHom B S hS X).obj (op P)).obj E) := by
  let G := (openSubspacesOrderIso B S hS X.1 X.2).symm ⟨Tᶜ, hT.isOpen_compl⟩
  let j := openSubspaceHom B S hS G.1 G.2
  have hj : IsEtale B S hS j.hom := isEtale_openSubspaceHom B S hS G.1 G.2
  have hiff := isZero_etaleModulePullback_openSubspaceHom_iff B S hS X T hT
  let Lj := smallEtaleDerivedModulePullback B S hS j
  let ej := smallEtaleDerivedModulePullbackIsoEtale B S hS j hj
  have hE0 : IsZero (Lj.obj E) :=
    ((hiff E).2 hE).of_iso (ej.app E)
  have hz : ∀ (A Z : DerivedCategory (Modules.{u, u} B S hS (openSubspaceSpace B S hS G.1 G.2).1
      (openSubspaceSpace B S hS G.1 G.2).2)), IsZero Z →
      IsZero (((smallEtaleDerivedTensorProduct B S hS (openSubspaceSpace B S hS G.1 G.2)).tensor.obj
        A).obj Z) := fun A Z hZ => Functor.map_isZero _ hZ
  have hT0 : IsZero (Lj.obj (((smallEtaleDerivedTensor B S hS X).obj
      (smallEtaleDerivedDual B S hS X P)).obj E)) :=
    IsZero.of_iso (hz _ _ hE0) ((smallEtaleDerivedPullbackTensorIso j).app
      (smallEtaleDerivedDual B S hS X P, E))
  have hK0 : IsZero ((etaleModulePullback.{u, u} B S hS j hj).mapDerivedCategory.obj
      (((smallEtaleDerivedSheafHom B S hS X).obj (op P)).obj E)) :=
    hT0.of_iso ((ej.app _).symm ≪≫
      Lj.mapIso (smallEtaleDerivedSheafHomIsoTensorDual B S hS X P E hP))
  exact (hiff _).1 hK0

/-- Let `X` be quasi-compact and quasi-separated. If `P` is pseudo-coherent and `E` is bounded below
and supported on `T`, then `RHom(P, E)` is supported on `T`. -/
theorem cohomologySupportedOn_smallEtaleDerivedSheafHom_of_isPseudoCoherent
    (X : AlgebraicSpaces B S hS) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (T : Set (points B S hS X.1)) (hT : IsClosed T)
    (P E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hP : (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherent P)
    (hE : CohomologySupportedOn B S hS X.1 X.2 T E) (b : ℤ) (hb : E.IsGE b) :
    CohomologySupportedOn B S hS X.1 X.2 T
      (((smallEtaleDerivedSheafHom B S hS X).obj (op P)).obj E) := by
  intro n
  let G := (openSubspacesOrderIso B S hS X.1 X.2).symm ⟨Set.univᶜ, isClosed_univ.isOpen_compl⟩
  have hG : IsQuasiCompact B S hS G.1.ι :=
    isQuasiCompact_ι_of_isCompact_compl B S hS X hXqs Set.univ isClosed_univ (by simp)
  obtain ⟨r, hr⟩ := approximationByPerfectComplexes_of_qcqs B S hS X.1 X.2
    hXqc hXqs Set.univ isClosed_univ hG
  have hPm : (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherentFrom P (b - n - 1 - r) := by
    obtain ⟨K, hK, e⟩ := hP
    exact ⟨K, hK (b - n - 1 - r), e⟩
  obtain ⟨Q, hQ, -, a, hiso, hepi⟩ := hr ⟨P, derivedCategoryB_of_isPseudoCoherent B S hS _ _ P hP⟩
    (b - n - 1) hPm
    (fun _ _ => Set.subset_univ _)
  have hn := isIso_homologyMap_smallEtaleDerivedSheafHom_map_of_approximation X a
    (b - n - 1) hiso hepi E b n hb (by clear * -; lia)
  exact (supportOfSheaf_eq_of_iso B S hS X (@asIso _ _ _ _ _ hn)).le.trans
    (cohomologySupportedOn_smallEtaleDerivedSheafHom_of_isPerfect B S hS X T hT Q E hQ hE n)

/-- Let `G` be in `D_QCoh(𝒪_X)`. If an object `E` of `D(𝒪_X)` with `Hom(G[n], E) = 0` for all `n` is
zero, then so is an object `E` of `D_QCoh(𝒪_X)` with `Hom(G[n], E) = 0` for all `n`. -/
private theorem isZero_of_forall_hom_shift_eq_zero {X : AlgebraicSpaces B S hS}
    (G E : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (h : (∀ (n : ℤ) (g : G.obj⟦n⟧ ⟶ E.obj), g = 0) → IsZero E.obj)
    (hG : ∀ (n : ℤ) (g : G⟦n⟧ ⟶ E), g = 0) : IsZero E := by
  let ι := ObjectProperty.ι (QcohDerived B S hS X)
  have hι : ι.FullyFaithful := ObjectProperty.fullyFaithfulι _
  refine IsZero.of_full_of_faithful_of_isZero ι _ (h fun n g => ?_)
  rw [← cancel_epi ((ι.commShiftIso n).hom.app G), comp_zero,
    ← hι.map_preimage ((ι.commShiftIso n).hom.app G ≫ g), hG n (hι.preimage _), Functor.map_zero]

/-- Let `P` be perfect, or `P` pseudo-coherent and `E` bounded below. If `E` in `D_QCoh(𝒪_X)` is
supported on `T`, then `RHom(P, E)` is in `D_QCoh(𝒪_X)` and supported on `T`. -/
private theorem qcohDerived_and_cohomologySupportedOn_smallEtaleDerivedSheafHom
    (X : AlgebraicSpaces B S hS) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (T : Set (points B S hS X.1)) (hT : IsClosed T)
    {P E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)}
    (hEq : QcohDerived B S hS X E)
    (hEs : CohomologySupportedOn B S hS X.1 X.2 T E)
    (h : (smallEtaleRingedSite B S hS X.1 X.2).IsPerfect P ∨
      ((smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherent P ∧
        DerivedCategoryB.IsBoundedBelow E)) :
    QcohDerived B S hS X (((smallEtaleDerivedSheafHom B S hS X).obj (op P)).obj E) ∧
      CohomologySupportedOn B S hS X.1 X.2 T
        (((smallEtaleDerivedSheafHom B S hS X).obj (op P)).obj E) := by
  rcases h with hP | ⟨hP, b, hb⟩
  · exact ⟨qcohDerived_smallEtaleDerivedSheafHom_of_isPerfect X P E hP hEq,
      cohomologySupportedOn_smallEtaleDerivedSheafHom_of_isPerfect B S hS X T hT P E hP hEs⟩
  · exact ⟨qcohDerived_smallEtaleDerivedSheafHom_of_isPseudoCoherent X P E hP ⟨⟨b, hb⟩, hEq⟩,
      cohomologySupportedOn_smallEtaleDerivedSheafHom_of_isPseudoCoherent B S hS X hXqc hXqs T hT P
        E hP hEs b ((DerivedCategory.isGE_iff E b).2 fun i hi => hb i hi)⟩

/-- Let `G` be right adjoint to `- ⊗ P`, and let `u : I ⟶ 𝒪_X` and `β : 𝒪_X ⊗ P ⟶ E`. If the
composite of `u` with the morphism `𝒪_X ⟶ G(E)` adjoint to `β` is zero, then `I ⊗ P ⟶ 𝒪_X ⊗ P ⟶ E`
is zero. -/
private theorem tensor_map_app_comp_eq_zero (X : AlgebraicSpaces B S hS)
    {I P E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)}
    {G : DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS X.1 X.2)}
    (adj : (smallEtaleDerivedTensorProduct B S hS X).tensor.flip.obj P ⊣ G) (u : I ⟶ unitDerived X)
    (β : ((smallEtaleDerivedTensorProduct B S hS X).tensor.flip.obj P).obj (unitDerived X) ⟶ E)
    (hu : u ≫ adj.homEquiv _ _ β = 0) :
    ((smallEtaleDerivedTensorProduct B S hS X).tensor.map u).app P ≫ β = 0 := by
  have hF0 : ((smallEtaleDerivedTensorProduct B S hS X).tensor.flip.obj P).map
      (0 : I ⟶ I) = 0 := by
    let := (smallEtaleDerivedTensorProduct B S hS X).commShift₂.commShiftFlipObj P
    have := (smallEtaleDerivedTensorProduct B S hS X).exact_left P
    exact Functor.map_zero _ _ _
  have h0 : u ≫ adj.homEquiv _ _ β = (0 : I ⟶ I) ≫ (0 : I ⟶ G.obj E) := hu.trans comp_zero.symm
  rw [← (adj.homEquiv _ _).symm_apply_apply β]
  exact (adj.homEquiv_naturality_left_symm u _).symm.trans <|
    (congrArg (adj.homEquiv _ _).symm h0).trans <|
      (adj.homEquiv_naturality_left_symm _ _).trans <|
        (congrArg (· ≫ (adj.homEquiv _ _).symm (0 : I ⟶ G.obj E)) hF0).trans zero_comp

/-- Let `T` be a closed subset of `|X|` with quasi-compact complement `U`, and `K` in `D_QCoh(𝒪_X)`
supported on `T`. For every `a : 𝒪_X ⟶ K` there is a morphism `u : I ⟶ 𝒪_X` from a perfect complex
that is an isomorphism over `U` and for which `a ∘ u` is zero. -/
private theorem exists_isPerfect_comp_eq_zero_of_cohomologySupportedOn
    (X : AlgebraicSpaces B S hS) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (T : Set (points B S hS X.1)) (hT : IsClosed T) (hTc : IsCompact Tᶜ)
    (K : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (hK : CohomologySupportedOn B S hS X.1 X.2 T K.obj) (a : unitDerived X ⟶ K.obj) :
    ∃ (I : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (u : I ⟶ unitDerived X),
      (smallEtaleRingedSite B S hS X.1 X.2).IsPerfect I ∧
      IsIso ((etaleModulePullback.{u, u} B S hS
          (openSubspaceHom B S hS
            ((openSubspacesOrderIso B S hS X.1 X.2).symm ⟨Tᶜ, hT.isOpen_compl⟩).1
            ((openSubspacesOrderIso B S hS X.1 X.2).symm ⟨Tᶜ, hT.isOpen_compl⟩).2)
          (isEtale_openSubspaceHom B S hS _ _)).mapDerivedCategory.map u) ∧ u ≫ a = 0 := by
  have := isGrothendieckAbelian_modules_ringUniverse B S hS X.1 X.2
  have := hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS X.1 X.2
  let G := (openSubspacesOrderIso B S hS X.1 X.2).symm ⟨Tᶜ, hT.isOpen_compl⟩
  let j := openSubspaceHom B S hS G.1 G.2
  have hj : IsEtale B S hS j.hom := isEtale_openSubspaceHom B S hS G.1 G.2
  have hiff := isZero_etaleModulePullback_openSubspaceHom_iff B S hS X T hT
  have hjqc : IsQuasiCompact B S hS j.hom :=
    isQuasiCompact_ι_of_isCompact_compl B S hS X hXqs T hT hTc
  let L := quasicoherentDerivedEtalePullback B S hS j hj
  have : L.IsLeftAdjoint := (quasicoherentDerivedEtaleAdjunction B S hS j hj hjqc
    (isQuasiSeparated_of_mono B S hS G.1.ι inferInstance)).isLeftAdjoint
  have hL (E : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
      (hE : CohomologySupportedOn B S hS X.1 X.2 T E.obj) : IsZero (L.obj E) :=
    IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) _ ((hiff E.obj).2 hE)
  obtain ⟨P₀, hP₀, hP₀q, hP₀s, hdet⟩ :=
    exists_isPerfect_generator_of_supported B S hS X hXqc hXqs T hT hTc
  have hc := isCompactObject_unitQuasicoherent_of_qcqs X hXqc hXqs
  obtain ⟨I, Z, u, v, w, hTr, hZc, hZL, hu⟩ :=
    exists_distTriang_comp_eq_zero_of_isZero_of_locallySmall L ⟨P₀, hP₀q⟩
      (isCompactObject_of_isPerfect X hXqc hXqs ⟨P₀, hP₀q⟩ hP₀) (hL ⟨P₀, hP₀q⟩ hP₀s)
      (fun E hE => isZero_of_forall_hom_shift_eq_zero B S hS _ E
        (hdet E ((hiff E.obj).1 ((ObjectProperty.ι _).map_isZero hE))).2) hc (hL K hK)
      (ObjectProperty.homMk a : unitQuasicoherent X.2 ⟶ K)
  have hI : IsCompactObject.{u} I := isCompactObject_of_iso
    ((shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by simp)).app I).symm
    (isCompactObject_shift (isCompactObject_obj₃ _ (rot_of_distTriang _ hTr) hc hZc) (-1))
  have hLu : IsIso (L.map u) :=
    (Triangle.isZero₃_iff_isIso₁ _ (L.map_distinguished _ hTr)).1 hZL
  exact ⟨I.obj, u.hom, isPerfect_of_isCompactObject X hXqs I hI,
    (inferInstance : IsIso ((ObjectProperty.ι _).map (L.map u))), congrArg (fun f => f.hom) hu⟩

/-- Let `X` be a quasi-compact quasi-separated algebraic space, `T` a closed subset of `|X|` with
quasi-compact complement `U`, and `α : P ⟶ E` a morphism in `D_QCoh(𝒪_X)` with `E` supported on `T`.
Suppose that `P` is perfect, or that `P` is pseudo-coherent and `E` bounded below. Then there is a
morphism `I ⟶ 𝒪_X` from a perfect complex that is an isomorphism over `U` and for which `I ⊗^L P ⟶ P
⟶ E` is zero. -/
@[stacks 0AEE]
theorem exists_isPerfect_comp_tensor_eq_zero_of_cohomologySupportedOn
    (X : AlgebraicSpaces B S hS) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (T : Set (points B S hS X.1)) (hT : IsClosed T) (hTc : IsCompact Tᶜ)
    {P E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)}
    (hEq : QcohDerived B S hS X E) (α : P ⟶ E)
    (hEs : CohomologySupportedOn B S hS X.1 X.2 T E)
    (h : (smallEtaleRingedSite B S hS X.1 X.2).IsPerfect P ∨
      ((smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherent P ∧
        DerivedCategoryB.IsBoundedBelow E)) :
    ∃ (I : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (u : I ⟶ unitDerived X),
      (smallEtaleRingedSite B S hS X.1 X.2).IsPerfect I ∧
      IsIso ((etaleModulePullback.{u, u} B S hS
          (openSubspaceHom B S hS
            ((openSubspacesOrderIso B S hS X.1 X.2).symm ⟨Tᶜ, hT.isOpen_compl⟩).1
            ((openSubspacesOrderIso B S hS X.1 X.2).symm ⟨Tᶜ, hT.isOpen_compl⟩).2)
          (isEtale_openSubspaceHom B S hS _ _)).mapDerivedCategory.map u) ∧
      ((smallEtaleDerivedTensorProduct B S hS X).tensor.map u).app P ≫
        (smallEtaleDerivedTensorUnitLeftIso B S hS X P).hom ≫ α = 0 := by
  obtain ⟨hKq, hKs⟩ := qcohDerived_and_cohomologySupportedOn_smallEtaleDerivedSheafHom B S hS X
    hXqc hXqs T hT hEq hEs h
  obtain ⟨I, u, hI, hu, h0⟩ := exists_isPerfect_comp_eq_zero_of_cohomologySupportedOn B S hS X hXqc
    hXqs T hT hTc ⟨_, hKq⟩ hKs ((smallEtaleDerivedTensorSheafHomAdjunction B S hS X P).homEquiv _ _
      ((smallEtaleDerivedTensorUnitLeftIso B S hS X P).hom ≫ α))
  exact ⟨I, u, hI, hu, tensor_map_app_comp_eq_zero B S hS X
    (smallEtaleDerivedTensorSheafHomAdjunction B S hS X P) u _ h0⟩

end AlgebraicGeometry.Space

end
