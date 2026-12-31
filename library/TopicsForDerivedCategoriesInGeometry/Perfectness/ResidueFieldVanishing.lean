/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentWeakSerre
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DqcFunctors.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Functors
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.Dualizable
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.MonoidalPull
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Points.Support
public import Preliminaries.Categories.Monoidal.RigidZero
public import Preliminaries.DerivedCategories.Modules.FieldSplitting
public import TopicsForDerivedCategoriesInGeometry.Perfectness.AffineModules
public import TopicsForDerivedCategoriesInGeometry.Perfectness.PushforwardVanishing

/-!
# Vanishing at the points of the support of a perfect object

Let `P` be a perfect object on an algebraic space `X` and let `h : M ⟶ 𝒪_X` be a morphism whose
composite with the coevaluation `𝒪_X ⟶ P ⊗ P^∨` is zero, for instance the fibre of the coevaluation.
At a morphism `t : Spec k ⟶ X` from the spectrum of a field with `Lt^* P ≠ 0`, the coevaluation
pulls back to a split monomorphism, so `Lt^* h = 0`.

## Main results

* `DCAG.Perfectness.exists_comp_eq_id_of_isField`: on the spectrum of a field, a
  non-zero morphism from the structure sheaf to an object of `D_qc` splits.
* `DCAG.Perfectness.pull_map_eq_zero_of_comp_coevaluation_eq_zero`: `Lt^* h = 0`.

## References

* [Nee92] A. Neeman, *The chromatic tower for D(R)*, Lemma 1.2.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.Space

namespace DCAG.Perfectness

open DCAG.AlgebraicSpace

open DCAG.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- If every non-zero morphism `A ⟶ E'` has a retraction, then so has every non-zero morphism
between objects isomorphic to the images of `A` and `E'` under a fully faithful functor. -/
private theorem exists_comp_eq_id_of_fullyFaithful {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] {F : C ⥤ D} (hF : F.FullyFaithful) [F.Additive] {A E' : C}
    {A' E : D} (e₀ : F.obj A ≅ A') (e₁ : F.obj E' ≅ E)
    (H : ∀ v : A ⟶ E', v ≠ 0 → ∃ r : E' ⟶ A, v ≫ r = 𝟙 _) (v : A' ⟶ E) (hv : v ≠ 0) :
    ∃ r : E ⟶ A', v ≫ r = 𝟙 _ := by
  have hv' : F.map (hF.preimage (e₀.hom ≫ v ≫ e₁.inv)) = e₀.hom ≫ v ≫ e₁.inv := hF.map_preimage _
  obtain ⟨r, hr⟩ := H (hF.preimage (e₀.hom ≫ v ≫ e₁.inv)) fun h ↦ hv <| by
    rw [h, F.map_zero] at hv'
    rw [← cancel_epi e₀.hom, ← cancel_mono e₁.inv, Category.assoc, ← hv', comp_zero, zero_comp]
  refine ⟨e₁.inv ≫ F.map r ≫ e₀.hom, ?_⟩
  have h₁ : v ≫ e₁.inv = e₀.inv ≫ F.map (hF.preimage (e₀.hom ≫ v ≫ e₁.inv)) := by
    rw [hv', Iso.inv_hom_id_assoc]
  rw [← Category.assoc, h₁, Category.assoc, ← F.map_comp_assoc, hr, F.map_id, Category.id_comp,
    Iso.inv_hom_id]

/-- **Non-zero morphisms from the structure sheaf of the spectrum of a field split**: let the ring
of the affine object `T` be a field.  A non-zero morphism `𝒪 ⟶ E` with `E ∈ D_qc(h_T)` has a
retraction. -/
theorem exists_comp_eq_id_of_isField (T : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    (hT : IsField Γ((BigFppfOver.toScheme B S hS).obj T, ⊤))
    {E : D B S hS (yonedaSpace B S hS T)} (hE : Dqc _ E)
    (v : structureObj (yonedaSpace B S hS T) ⟶ E) (hv : v ≠ 0) :
    ∃ r : E ⟶ structureObj (yonedaSpace B S hS T), v ≫ r = 𝟙 _ := by
  let _ := hT.toField
  have := isIso_representedAffineDerivedAdjunction_counit_app B S hS T E hE
  exact exists_comp_eq_id_of_fullyFaithful
    (representedAffineDerivedAssociatedFullyFaithful B S hS T)
    (representedAffineDerivedAssociatedSingleUnitIso B S hS T 0)
    (asIso ((representedAffineDerivedAdjunction B S hS T).counit.app E))
    (fun v hv ↦ DerivedCategory.exists_comp_eq_id_of_ne_zero v hv) v hv

/-- **Vanishing at a point of the support** ([Nee92], the proof of Lemma 1.2): let `P` be perfect
and let `h : M ⟶ 𝒪_X` compose to zero with the coevaluation `𝒪_X ⟶ P ⊗ P^∨`.  If `t : T ⟶ X` is a
morphism from the spectrum of a field with `Lt^* P ≠ 0`, then `Lt^* h = 0`: the pull-back of the
coevaluation is a non-zero morphism, so a split monomorphism. -/
theorem pull_map_eq_zero_of_comp_coevaluation_eq_zero {X : AlgebraicSpaces B S hS}
    {T : BigFppfOver B S hS} [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    (hT : IsField Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)) (t : yonedaSpace B S hS T ⟶ X)
    {P M : D B S hS X} (hP : Perf X P) (hPt : ¬ IsZero ((pull t).obj P))
    (h : M ⟶ structureObj X)
    (h0 : letI := Mates.monoidalD X
      h ≫ (Mates.exactPairingD P hP).coevaluation' = 0) : (pull t).map h = 0 := by
  let _ := Mates.monoidalD X
  let _ := Mates.monoidalD (yonedaSpace B S hS T)
  let _ := Mates.pullMonoidal t
  let _ := Mates.exactPairingD P hP
  have := monoidalPreadditive_monoidalD (yonedaSpace B S hS T)
  have : (pull t).IsLeftAdjoint := (pullPushAdj t).isLeftAdjoint
  have : (pull t).PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_isLeftAdjoint _
  have hE : Dqc X (P ⊗ dual P) := qcohDerived_smallEtaleDerivedTensor X _ _
    (qcohDerived_of_isPerfect_derivedCategoryB X P hP)
    (qcohDerived_of_isPerfect_derivedCategoryB X _ (perf_dual hP))
  exact ExactPairing.map_eq_zero_of_comp_coevaluation_eq_zero (pull t) P (dual P) hPt
    (fun v hv ↦ exists_comp_eq_id_of_isField T hT
      (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS t _ hE) v hv) h h0

end DCAG.Perfectness
