/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.ProjectiveTower
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.DeterminantalPartners.GeneralPoint
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.DeterminantalPartners.Normality
import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
import SchemeTheory.Divisors.InvertibleMorphismDivisor
import SchemeTheory.MorphismsOfSchemes.ProjectiveBundleProperFiniteType.Basic
import SchemeTheory.PropertiesOfSchemes.StalkSupport

/-!
# The determinantal partners

Let $k$ be a field and $\theta \colon \mathcal{O}^2 \to \mathcal{O}(1) \oplus \mathcal{O}(2)$ the
morphism of the determinantal partners on $\mathbf{P}^3_k$, the $\vartheta^\vee$ of
[Lan26n, Proposition 4.18]. The partners are
$Y_1 = \mathbf{P}(\operatorname{coker}\theta)$ and
$Y_2 = \mathbf{P}(\operatorname{coker}\theta^\vee)$. If $k$ is algebraically closed of a
characteristic other than two and three, then both are projective integral surfaces and local
complete intersections; the first one is normal and the second one is not.

## Main definitions

* `DCAG.DeterminantalPartners.firstModule`,
  `DCAG.DeterminantalPartners.secondModule`: the cokernels of $\theta$ and $\theta^\vee$.
* `DCAG.DeterminantalPartners.structureMorphism`: the structure morphism of a projective
  bundle on $\mathbf{P}^3_k$.

## Main results

* `DCAG.DeterminantalPartners.isNormal_first`: the first surface is normal.
* `DCAG.DeterminantalPartners.not_isNormal_second`: the second surface is not normal.

## References

* [Lan26n] P. Lank, *Arithmetic toricness is a Fourier–Mukai invariant*, Proposition 4.18

## Tags

determinantal variety, normal surface, projective bundle
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DCAG.RelativeProj
open DCAG.AlgebraicGeometry.ReflexiveModules

universe u

namespace DCAG.DeterminantalPartners

section Modules

variable (S : Scheme.{u})

/-- The sheaf $\mathcal{O}(1) \oplus \mathcal{O}(2)$ is locally free of rank two. -/
theorem isFiniteLocallyFreeOfRank_twistOne_biprod_twistTwo :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (twistOne S ⊞ twistTwo S : (projectiveThreeSpace S).Modules) 2 :=
  have h : AlgebraicGeometry.SheafOfModules.IsInvertible (projectiveThreeSpace S).presheaf
    (projectiveThreeSpace S).ringCatSheaf.property (twistOne S) :=
    isInvertible_tautologicalDatumTwist _
  Scheme.Modules.isFiniteLocallyFreeOfRank_biprod_of_isInvertible _ _ h
    (AlgebraicGeometry.isInvertible_tensor (twistOne S) (twistOne S))

/-- The sheaf $\mathcal{O}(1) \oplus \mathcal{O}(2)$ is quasi-coherent. -/
instance : (twistOne S ⊞ twistTwo S : (projectiveThreeSpace S).Modules).IsQuasicoherent :=
  have := (isFiniteLocallyFreeOfRank_twistOne_biprod_twistTwo S).isFiniteLocallyFree
  SheafOfModules.isQuasicoherent_of_isFiniteLocallyFree _

/-- The sheaf $\mathcal{O}(1) \oplus \mathcal{O}(2)$ is of finite type. -/
instance : (twistOne S ⊞ twistTwo S : (projectiveThreeSpace S).Modules).IsFiniteType :=
  have := (isFiniteLocallyFreeOfRank_twistOne_biprod_twistTwo S).isFiniteLocallyFree
  DCAG.AlgebraicGeometry.CoherenceCriteria.isFiniteType_of_isFiniteLocallyFree _

/-- The dual of $\mathcal{O} \oplus \mathcal{O}$ is quasi-coherent. -/
instance : (dualSheaf (Scheme.unitPair S)).IsQuasicoherent :=
  have := (isFiniteLocallyFreeOfRank_dualSheaf _ 2
    (Scheme.isFiniteLocallyFreeOfRank_unitPair S)).isFiniteLocallyFree
  SheafOfModules.isQuasicoherent_of_isFiniteLocallyFree _

/-- The dual of $\mathcal{O} \oplus \mathcal{O}$ is of finite type. -/
instance : (dualSheaf (Scheme.unitPair S)).IsFiniteType :=
  have := (isFiniteLocallyFreeOfRank_dualSheaf _ 2
    (Scheme.isFiniteLocallyFreeOfRank_unitPair S)).isFiniteLocallyFree
  DCAG.AlgebraicGeometry.CoherenceCriteria.isFiniteType_of_isFiniteLocallyFree _

/-- The dual of $\mathcal{O}(1) \oplus \mathcal{O}(2)$ is quasi-coherent. -/
instance :
    (dualSheaf (twistOne S ⊞ twistTwo S : (projectiveThreeSpace S).Modules)).IsQuasicoherent :=
  have := (isFiniteLocallyFreeOfRank_dualSheaf _ 2
    (isFiniteLocallyFreeOfRank_twistOne_biprod_twistTwo S)).isFiniteLocallyFree
  SheafOfModules.isQuasicoherent_of_isFiniteLocallyFree _

/-- The cokernel of $\theta$, whose projective bundle is the first surface. An abbreviation, so that
the lemmas on cokernels apply. -/
abbrev firstModule : (projectiveThreeSpace S).Modules := cokernel (partnerMorphism S)

/-- The cokernel of $\theta^\vee$, whose projective bundle is the second surface. An abbreviation,
so that the lemmas on cokernels apply. -/
abbrev secondModule : (projectiveThreeSpace S).Modules := cokernel (dualMap (partnerMorphism S))

/-- The cokernel of $\theta$ is quasi-coherent. -/
instance : (firstModule S).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent _).prop_cokernel (partnerMorphism S) inferInstance inferInstance

/-- The cokernel of $\theta^\vee$ is quasi-coherent. -/
instance : (secondModule S).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent _).prop_cokernel (dualMap (partnerMorphism S)) inferInstance
    inferInstance

/-- The cokernel of $\theta$ is of finite type. -/
instance : (firstModule S).IsFiniteType :=
  Scheme.Modules.isFiniteType_cokernel (partnerMorphism S) inferInstance

/-- The cokernel of $\theta^\vee$ is of finite type. -/
instance : (secondModule S).IsFiniteType :=
  Scheme.Modules.isFiniteType_cokernel (dualMap (partnerMorphism S)) inferInstance

/-- The dual of $\theta$ is given by the transposed matrix. -/
theorem hasCoordinateMatrix_dualMap_partnerMorphism :
    HasCoordinateMatrix (dualMap (partnerMorphism S)) partnerMatrix.transpose := by
  have h₁ := (Scheme.isFiniteLocallyFreeOfRank_unitPair
    (projectiveThreeSpace S)).isFiniteLocallyFree
  have h₂ := (isFiniteLocallyFreeOfRank_twistOne_biprod_twistTwo S).isFiniteLocallyFree
  have h := hasCoordinateMatrix_partnerMorphism S
  exact h.dual h₁ h₂

end Modules

variable {k : Type u} [Field k]

section StructureMorphism

variable (Q : (projectiveThreeSpace (Spec (.of k))).Modules) [Q.IsQuasicoherent]

/-- The structure morphism of a projective bundle over the projective space. An abbreviation, so
that the results on compositions apply. -/
abbrev structureMorphism : projectiveBundle _ Q ⟶ Spec (.of k) :=
  projectiveBundleToBase _ Q ≫ projectiveBundleToBase (Spec (.of k)) _

variable [Q.IsFiniteType]

/-- The surfaces are proper. -/
instance : IsProper (structureMorphism Q) :=
  have := isProper_projectiveBundleToBase_of_isFiniteType _ Q
  have := isProper_projectiveBundleToBase (Spec (.of k)) (freeModule CoordinateIndex.{u})
  inferInstance

/-- The surfaces are closed subschemes of a projective space. -/
theorem isHProjective_structureMorphism :
    DCAG.HProjective.IsHProjective (structureMorphism Q) :=
  isHProjective_projectiveBundleToBase_comp _ _

end StructureMorphism

variable [IsAlgClosed k] (h₂ : (2 : k) ≠ 0) (h₃ : (3 : k) ≠ 0)
include h₂

variable (k) in
/-- The first surface has a point whose image in $\mathbf{P}^3$ has no zero coordinate. -/
theorem exists_forall_mem_coordinateOpen_firstModule :
    ∃ y, ∀ j, projectiveBundleToBase _ (firstModule (Spec (.of k))) y ∈
      coordinateOpen (Spec (.of k)) j :=
  exists_forall_mem_coordinateOpen h₂ _ (cokernel.condition _) (cokernelIsCokernel _)
    (hasCoordinateMatrix_partnerMorphism _)

variable (k) in
/-- The second surface has a point whose image in $\mathbf{P}^3$ has no zero coordinate. -/
theorem exists_forall_mem_coordinateOpen_secondModule :
    ∃ y, ∀ j, projectiveBundleToBase _ (secondModule (Spec (.of k))) y ∈
      coordinateOpen (Spec (.of k)) j :=
  exists_forall_mem_coordinateOpen_transpose h₂ _ (cokernel.condition _) (cokernelIsCokernel _)
    (hasCoordinateMatrix_dualMap_partnerMorphism _)

include h₃

variable (k) in
/-- The first surface is integral of dimension two and a local complete intersection. -/
theorem isIntegral_and_isLocalCompleteIntersectionOver_first :
    IsIntegral (projectiveBundle _ (firstModule (Spec (.of k)))) ∧
      topologicalKrullDim (projectiveBundle _ (firstModule (Spec (.of k)))) = 2 ∧
      Scheme.IsLocalCompleteIntersectionOver k
        (structureMorphism (firstModule (Spec (.of k)))) := by
  obtain ⟨y, hy⟩ := exists_forall_mem_coordinateOpen_firstModule k h₂
  exact isIntegral_first _ (cokernel.condition _) (cokernelIsCokernel _) h₂ h₃ _ hy
    (hasCoordinateMatrix_partnerMorphism _)

variable (k) in
/-- The second surface is integral of dimension two and a local complete intersection. -/
theorem isIntegral_and_isLocalCompleteIntersectionOver_second :
    IsIntegral (projectiveBundle _ (secondModule (Spec (.of k)))) ∧
      topologicalKrullDim (projectiveBundle _ (secondModule (Spec (.of k)))) = 2 ∧
      Scheme.IsLocalCompleteIntersectionOver k
        (structureMorphism (secondModule (Spec (.of k)))) := by
  obtain ⟨y, hy⟩ := exists_forall_mem_coordinateOpen_secondModule k h₂
  exact isIntegral_second _ (cokernel.condition _) (cokernelIsCokernel _) h₂ h₃ _ hy
    (hasCoordinateMatrix_dualMap_partnerMorphism _)

variable (k) in
/-- **The first surface is normal.** -/
theorem isNormal_first : IsNormal (projectiveBundle _ (firstModule (Spec (.of k)))) := by
  obtain ⟨y, hy⟩ := exists_forall_mem_coordinateOpen_firstModule k h₂
  have := (isIntegral_and_isLocalCompleteIntersectionOver_first k h₂ h₃).1
  exact ⟨fun _ ↦ inferInstance, isIntegrallyClosed_stalk_first _ (cokernel.condition _)
    (cokernelIsCokernel _) h₂ h₃ (structureMorphism _) hy (hasCoordinateMatrix_partnerMorphism _)⟩

variable (k) in
/-- **The second surface is not normal.** -/
theorem not_isNormal_second : ¬ IsNormal (projectiveBundle _ (secondModule (Spec (.of k)))) := by
  obtain ⟨y, hy⟩ := exists_forall_mem_coordinateOpen_secondModule k h₂
  exact fun h ↦ not_forall_isIntegrallyClosed_stalk_second _ (cokernel.condition _)
    (cokernelIsCokernel _) h₂ h₃ (structureMorphism _) hy
    (hasCoordinateMatrix_dualMap_partnerMorphism _) h.stalk_normal

end DCAG.DeterminantalPartners
