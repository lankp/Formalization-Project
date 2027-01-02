/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedCoherentComplexes
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.DeterminantalPartners.FibreProduct
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.PointLocus
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ClosedImmersionStructureSheaf
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveBundle.TwoCokernels
import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SingletonFibre
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.ClosedImmersionKernel
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.SchemeConvolution

/-!
# The kernel of the determinantal partners

Let $Y_1$ and $Y_2$ be the determinantal partners over an algebraically closed field $k$ of a
characteristic other than two and three. The fibre product $W = Y_1 \times_{\mathbf{P}^3} Y_2$ is a
closed subscheme of $Y_1 \times_k Y_2$, and the direct image $E$ of its structure sheaf is the
kernel of an equivalence between the complexes with quasi-coherent cohomology on $Y_1$ and $Y_2$.
The support of $E$ is $W$, and its fibres over the points of $Y_1$ which do not lie over
$o = (0 : 0 : 0 : 1)$ have at most one point.

## Main definitions

* `DCAG.DeterminantalPartners.fibreProductInclusion`: the closed immersion of $W$.
* `DCAG.DeterminantalPartners.partnerKernel`: the complex $E$.

## Main results

* `DCAG.DeterminantalPartners.isPartnerKernel_partnerKernel`: the integral transform with
  kernel $E$ is an equivalence.
* `DCAG.DeterminantalPartners.exists_finite_derivedSupp_partnerKernel_inter`: over some
  point of $Y_1$ the support of $E$ has finite fibre.

## Tags

Fourier–Mukai partner, determinantal variety
-/

@[expose] public noncomputable section

open AlgebraicGeometry.Scheme.Modules (derivedPushforward)
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DCAG.RelativeProj
open DCAG.Duality hiding derivedPushforward
open DCAG.AlgebraicGeometry.ReflexiveModules
open DCAG.CategoricalPreliminaries DCAG.FieldKernels

universe u

namespace DCAG.DeterminantalPartners

/-- A proper morphism is quasi-separated. -/
private theorem quasiSeparated_of_isProper {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] :
    QuasiSeparated f := inferInstance

variable (k : Type u) [Field k]

/-- The first surface $Y_1$. An abbreviation, so that the results on projective bundles apply. -/
abbrev firstSurface : Scheme.{u} := projectiveBundle _ (firstModule (Spec (.of k)))

/-- The second surface $Y_2$. An abbreviation, so that the results on projective bundles apply. -/
abbrev secondSurface : Scheme.{u} := projectiveBundle _ (secondModule (Spec (.of k)))

/-- The structure morphism of $Y_1$. An abbreviation, so that the results on compositions apply. -/
abbrev firstMorphism : firstSurface k ⟶ Spec (.of k) := structureMorphism _

/-- The structure morphism of $Y_2$. An abbreviation, so that the results on compositions apply. -/
abbrev secondMorphism : secondSurface k ⟶ Spec (.of k) := structureMorphism _

/-- The closed immersion of $Y_1 \times_{\mathbf{P}^3} Y_2$ into $Y_1 \times_k Y_2$. An
abbreviation, so that its properties are found by instance search. -/
abbrev fibreProductInclusion :
    pullback (projectiveBundleToBase _ (firstModule (Spec (.of k))))
      (projectiveBundleToBase _ (secondModule (Spec (.of k)))) ⟶
    pullback (firstMorphism k) (secondMorphism k) :=
  pullback.mapDesc _ _ _

/-- The source of the closed immersion is the fibre product over the projective space. -/
theorem isPullback_fibreProductInclusion :
    IsPullback (fibreProductInclusion k ≫ pullback.fst _ _)
      (fibreProductInclusion k ≫ pullback.snd _ _)
      (projectiveBundleToBase _ (firstModule (Spec (.of k))))
      (projectiveBundleToBase _ (secondModule (Spec (.of k)))) := by
  have h₁ : fibreProductInclusion k ≫ pullback.fst _ _ = pullback.fst _ _ := by
    simp
  have h₂ : fibreProductInclusion k ≫ pullback.snd _ _ = pullback.snd _ _ := by
    simp
  rw [h₁, h₂]
  exact IsPullback.of_hasPullback _ _

/-- The projection of $Y_1 \times_{\mathbf{P}^3} Y_2$ to $Y_1$ is proper. -/
instance : IsProper (fibreProductInclusion k ≫ pullback.fst (firstMorphism k) (secondMorphism k)) :=
  MorphismProperty.of_isPullback (isPullback_fibreProductInclusion k).flip
    (isProper_projectiveBundleToBase_of_isFiniteType _ _)

/-- The projection of $Y_1 \times_{\mathbf{P}^3} Y_2$ to $Y_2$ is proper. -/
instance : IsProper (fibreProductInclusion k ≫ pullback.snd (firstMorphism k) (secondMorphism k)) :=
  MorphismProperty.of_isPullback (isPullback_fibreProductInclusion k)
    (isProper_projectiveBundleToBase_of_isFiniteType _ _)

/-- The projection of $Y_1 \times_{\mathbf{P}^3} Y_2$ to $Y_1$ is quasi-separated, a shortcut for
the instance search. -/
instance :
    QuasiSeparated (fibreProductInclusion k ≫ pullback.fst (firstMorphism k) (secondMorphism k)) :=
  quasiSeparated_of_isProper _

/-- The projection of $Y_1 \times_{\mathbf{P}^3} Y_2$ to $Y_2$ is quasi-separated, a shortcut for
the instance search. -/
instance :
    QuasiSeparated (fibreProductInclusion k ≫ pullback.snd (firstMorphism k) (secondMorphism k)) :=
  quasiSeparated_of_isProper _

/-- The surface $Y_1$ is Noetherian. -/
instance : IsNoetherian (firstSurface k) where
  toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (firstMorphism k)
  toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (firstMorphism k)

/-- The surface $Y_2$ is Noetherian. -/
instance : IsNoetherian (secondSurface k) where
  toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (secondMorphism k)
  toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (secondMorphism k)

section Equivalence

variable (h₂ : (2 : k) ≠ 0) (h₃ : (3 : k) ≠ 0)

include h₂ h₃ in
/-- The pullback to $Y_1 \times_{\mathbf{P}^3} Y_2$ followed by the direct image to $Y_2$ is an
equivalence of the bounded complexes with coherent cohomology. -/
theorem isEquivalenceOn_pull_push_fibreProductInclusion :
    IsEquivalenceOn (boundedCoherent (firstSurface k)) (boundedCoherent (secondSurface k))
      (quasiCoherentDerivedPullback'
          (fibreProductInclusion k ≫ pullback.fst (firstMorphism k) (secondMorphism k)) ⋙
        DerivedPushforward.qcqsRestrictedDerivedPushforward
          (fibreProductInclusion k ≫ pullback.snd (firstMorphism k) (secondMorphism k))) := by
  have h (Y : Scheme.{u}) (hY : topologicalKrullDim Y = 2) :
      topologicalKrullDim Y + 1 = topologicalKrullDim (projectiveThreeSpace (Spec (.of k))) := by
    rw [hY, topologicalKrullDim_projectiveThreeSpace]
    norm_num
  exact isEquivalenceOn_pull_push_projectiveBundle_cokernel
    (projectiveBundleToBase (Spec (.of k)) (freeModule CoordinateIndex.{u}))
    (isRegular_projectiveThreeSpace k)
    ((Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ _).2
      (Scheme.isFiniteLocallyFreeOfRank_unitPair _))
    ((Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ _).2
      (isFiniteLocallyFreeOfRank_twistOne_biprod_twistTwo _)) (partnerMorphism _)
    (cokernel.π _) (cokernel.condition _) (cokernelIsCokernel _)
    (cokernel.π _) (cokernel.condition _) (cokernelIsCokernel _)
    (h _ (topologicalKrullDim_second k h₂ h₃))
    (h _ (topologicalKrullDim_first k h₂ h₃)) _ _
    (isPullback_fibreProductInclusion k).flip (h _ (topologicalKrullDim_fibreProduct k h₂ h₃))

end Equivalence

attribute [local instance 10000] HasDerivedCategory.standard

/-- The kernel $E$ of the determinantal partners: the direct image on $Y_1 \times_k Y_2$ of the
structure sheaf of $Y_1 \times_{\mathbf{P}^3} Y_2$. -/
def partnerKernel : DerivedCategory (pullback (firstMorphism k) (secondMorphism k)).Modules :=
  (derivedPushforward (fibreProductInclusion k)).obj (derivedUnitObject _)

/-- The support of $E$ is $Y_1 \times_{\mathbf{P}^3} Y_2$. -/
theorem derivedSupp_partnerKernel :
    Scheme.Modules.derivedSupp (partnerKernel k) = Set.range (fibreProductInclusion k) :=
  derivedSupp_derivedPushforward_derivedUnitObject _

variable [IsAlgClosed k] (h₂ : (2 : k) ≠ 0) (h₃ : (3 : k) ≠ 0)
include h₂

omit [IsAlgClosed k] in
include h₃ in
/-- **The determinantal partners are Fourier–Mukai partners** given by the kernel $E$. -/
theorem isPartnerKernel_partnerKernel :
    IsPartnerKernel (firstMorphism k) (secondMorphism k) (partnerKernel k) := by
  let p := pullback.fst (firstMorphism k) (secondMorphism k) ≫ firstMorphism k
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian (pullback (firstMorphism k) (secondMorphism k)) := {}
  have hE := boundedCoherentDerived_derivedPushforward_derivedUnitObject (fibreProductInclusion k)
  exact ⟨hE, IntegralTransform.isEquivalenceOn_derivedQuasiCoherent_fourierMukai _ _ _ hE
    (IntegralTransform.isEquivalenceOn_fourierMukai_of_isClosedImmersion _ _
      (fibreProductInclusion k) (isEquivalenceOn_pull_push_fibreProductInclusion k h₂ h₃))⟩

/-- There is a point of $Y_1$ over which the support of $E$ has finite fibre. -/
theorem exists_finite_derivedSupp_partnerKernel_inter : ∃ y : firstSurface k,
    (Scheme.Modules.derivedSupp (partnerKernel k) ∩
      pullback.fst (firstMorphism k) (secondMorphism k) ⁻¹' {y}).Finite := by
  obtain ⟨y, hy⟩ := exists_forall_mem_coordinateOpen_firstModule k h₂
  have hs := subsingleton_preimage_of_mem_fittingGeneratorOpen (isPullback_fibreProductInclusion k)
    (coordinateOpen_le_fittingGeneratorOpen_transpose _ (cokernel.condition _)
      (cokernelIsCokernel _) (hasCoordinateMatrix_dualMap_partnerMorphism _) 1 (hy ⟨1⟩))
  refine ⟨y, (hs.finite.image (fibreProductInclusion k)).subset ?_⟩
  rw [derivedSupp_partnerKernel]
  rintro _ ⟨⟨z, rfl⟩, hz⟩
  exact ⟨z, hz, rfl⟩

end DCAG.DeterminantalPartners
