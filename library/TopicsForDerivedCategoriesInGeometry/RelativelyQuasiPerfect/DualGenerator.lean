/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineDerivedPushforwardPullbackTensor
public import Preliminaries.DerivedCategories.AdmissibleSubcategories
public import TopicsForDerivedCategoriesInGeometry.Perfectness.WeakGenerator
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.BoxGeneration.BoxProduct

/-!
# The dual of a compact generator

Let `Y` be a quasi-compact quasi-separated algebraic space and `P` a compact generator of
`D_{qc}(Y)`.  Then the derived dual `P^∨ = 𝐑ℋom(P, 𝒪_Y)` is a compact generator as well.

## Main definitions

* `DCAG.RelativelyQuasiPerfect.homUnitSheafHomEquiv`:
  `Hom(𝒪_Y[n], 𝐑ℋom(K, E)) ≃ Hom(K[n], E)`.
* `DCAG.RelativelyQuasiPerfect.homUnitTensorEquiv`: for `P` perfect,
  `Hom(𝒪_Y[n], E ⊗^𝐋 P) ≃ Hom(P^∨[n], E)`.

## Main results

* `DCAG.RelativelyQuasiPerfect.perf_le_triangEnvelope_of_isCompactGeneratorQc`: the thick
  envelope of a compact generator contains the perfect objects.
* `DCAG.RelativelyQuasiPerfect.isCompactGeneratorQc_dual`: the dual of a compact generator
  is a compact generator.

## References

* [GL26], proof of Lemma 5.13.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 08J7, 08JJ, 09SR.

## Tags

compact generator, derived dual, perfect complex
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace DCAG.RelativelyQuasiPerfect

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {Y : AlgebraicSpaces B S hS}

/-- `Hom(𝒪_Y[n], 𝐑ℋom(K, E)) ≃ Hom(K[n], E)` (Stacks 08J7), by tensor/hom and the unit of
`⊗^𝐋`. -/
def homUnitSheafHomEquiv (K E : D B S hS Y) (n : ℤ) :
    ((structureDerived Y)⟦n⟧ ⟶ sheafHomObj K E) ≃ (K⟦n⟧ ⟶ E) :=
  letI : ((tensor Y).flip.obj K).CommShift ℤ :=
    (smallEtaleDerivedTensorProduct B S hS Y).commShift_left K
  ((tensorSheafHomAdj K).homEquiv _ _).symm.trans
    ((((tensor Y).flip.obj K).commShiftIso n).app (structureDerived Y) ≪≫
      (shiftFunctor _ n).mapIso (leftUnitIso K) |>.homCongr (Iso.refl E))

/-- `Hom(𝒪_Y[n], E ⊗^𝐋 P) ≃ Hom(P^∨[n], E)` for `P` perfect (Stacks 08JJ and 08J7). -/
def homUnitTensorEquiv {P : D B S hS Y} (hP : Perf Y P) (E : D B S hS Y) (n : ℤ) :
    ((structureDerived Y)⟦n⟧ ⟶ tensorObj E P) ≃ ((dual P)⟦n⟧ ⟶ E) :=
  ((Iso.refl _).homCongr ((sheafHomDualIsoTensorRight P hP).app E).symm).trans
    (homUnitSheafHomEquiv (dual P) E n)

/-- The perfect objects of a quasi-compact quasi-separated algebraic space lie in the thick
envelope of each compact generator of `D_{qc}(Y)` (Stacks 09SR). -/
theorem perf_le_triangEnvelope_of_isCompactGeneratorQc (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsQuasiSeparatedSpace Y)
    {P : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2} (hP : IsCompactGeneratorQc P) :
    Perf Y ≤ (ObjectProperty.singleton (qcObj P)).triangEnvelope := by
  intro E hE
  have hP' : Perf Y (qcObj P) := hP.perf hYqc hYqs
  let ι : (Dqc Y).FullSubcategory ⥤ D B S hS Y := (Dqc Y).ι
  let hι : ι.FullyFaithful := (Dqc Y).fullyFaithfulι
  have hgen : (ObjectProperty.singleton (C := (Dqc Y).FullSubcategory)
      P).IsWeakTriangulatedGenerator := by
    intro F hF
    refine Limits.IsZero.of_full_of_faithful_of_isZero ι F (hP.isZero _ F.property fun n g ↦ ?_)
    let a : ι.obj (P⟦n⟧) ⟶ ι.obj F := (ι.commShiftIso n).hom.app P ≫ g
    have h : hι.preimage a = 0 := hF _
      ⟨_, n, Iso.refl _, (ObjectProperty.singleton_iff _ _).2 rfl⟩
    have ha : a = 0 := by rw [← hι.map_preimage a, h, ι.map_zero]
    exact (((ι.commShiftIso n).app P).inv_hom_id_assoc g).symm.trans
      ((congrArg (((ι.commShiftIso n).app P).inv ≫ ·) ha).trans Limits.comp_zero)
  exact Perfectness.perf_le_triangEnvelope_of_isWeakTriangulatedGenerator hYqc hYqs P hP' hgen E hE

/-- **The derived dual of a compact generator is a compact generator**: for `Y` quasi-compact
quasi-separated and `P` a compact generator of `D_{qc}(Y)`, so is `P^∨ = 𝐑ℋom(P, 𝒪_Y)`.  For
`F ∈ D_{qc}(Y)` orthogonal to all `P^∨[n]`, the objects `Q` with `Hom(𝒪_Y[n], F ⊗^𝐋 Q) = 0` for
all `n` form a thick subcategory which contains `P`, hence `P^∨`, and
`Hom(𝒪_Y[n], F ⊗^𝐋 P^∨) = Hom(P[n], F)`. -/
theorem isCompactGeneratorQc_dual (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsQuasiSeparatedSpace Y)
    {P : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2} (hP : IsCompactGeneratorQc P)
    (hPd : Dqc Y (dual (qcObj P))) :
    IsCompactGeneratorQc
      (⟨dual (qcObj P), hPd⟩ : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) := by
  have hP' : Perf Y (qcObj P) := hP.perf hYqc hYqs
  refine isCompactGeneratorQc_iff.2
    ⟨(AlgebraicGeometry.Space.isCompactObject_iff_isPerfect Y hYqc hYqs _).2 (perf_dual hP'),
      fun F hF h ↦ hP.isZero F hF fun n g ↦ ?_⟩
  let O := (ObjectProperty.singleton (structureDerived Y)).shiftClosure ℤ
  let _ : ((tensor Y).obj F).CommShift ℤ :=
    (smallEtaleDerivedTensorProduct B S hS Y).commShift_right F
  have : ((tensor Y).obj F).IsTriangulated :=
    (smallEtaleDerivedTensorProduct B S hS Y).exact_right F
  have : O.rightOrthogonal.IsStableUnderRetracts :=
    (ObjectProperty.isStableUnderRetracts_rightOrthogonal_and_leftOrthogonal O).1
  let K := O.rightOrthogonal.inverseImage ((tensor Y).obj F)
  have : K.IsStableUnderRetracts :=
    ⟨fun r hr ↦ O.rightOrthogonal.prop_of_retract (r.map ((tensor Y).obj F)) hr⟩
  have hK (Q : D B S hS Y) :
      K Q ↔ ∀ (m : ℤ) (a : (structureDerived Y)⟦m⟧ ⟶ tensorObj F Q), a = 0 := by
    refine ⟨fun hQ m a ↦ hQ a ⟨_, m, Iso.refl _, (ObjectProperty.singleton_iff _ _).2 rfl⟩, ?_⟩
    rintro hQ Z a ⟨_, m, e, ⟨⟩⟩
    exact (cancel_epi e.inv).1 ((hQ m _).trans Limits.comp_zero.symm)
  have hPK : K (qcObj P) := (hK _).2 fun m a ↦
    (homUnitTensorEquiv hP' F m).injective ((h m _).trans (h m _).symm)
  have hle : (ObjectProperty.singleton (qcObj P)).triangEnvelope ≤ K :=
    (ObjectProperty.triangEnvelope_le_iff _).2 (by rintro _ ⟨⟩; exact hPK)
  have hdK := (hK _).1 (hle _
    (perf_le_triangEnvelope_of_isCompactGeneratorQc hYqc hYqs hP _ (perf_dual hP'))) n
  let e := ((Iso.refl _).homCongr ((sheafHomIsoTensorDualRight (qcObj P) hP').app F).symm).trans
    (homUnitSheafHomEquiv (qcObj P) F n)
  exact e.symm.injective ((hdK _).trans (hdK _).symm)

end DCAG.RelativelyQuasiPerfect
