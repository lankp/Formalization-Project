/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.DqcFunctors
import FourierMukai.ForStacks.CategoryTheory.Triangulated.Generators
import FourierMukai.RelativelyQuasiPerfect.Adjoint
import FourierMukai.RelativelyQuasiPerfect.StructureQc
import StacksFrontier.AlgebraicGeometry.Spaces.CompactGeneration.AffineGenerator
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.PerfectClassicalGenerator
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.PerfectRetract
import StacksFrontier.AlgebraicGeometry.Spaces.QuasiCompactQuasiSeparatedOverAffine

/-!
# The structure sheaf classically generates the perfect objects of an affine algebraic space

On an affine algebraic space `X` the perfect objects of `D(𝒪_X)` are exactly the objects finitely
built from `𝒪_X`: $\langle \mathcal{O}_X \rangle = \operatorname{Perf}(X)$, the smallest
triangulated subcategory of `D(𝒪_X)` closed under direct summands and containing `𝒪_X`
([Nee92, Lemma 1.2]).

## Main results

* `RelativeFM.Spaces.Perfectness.triangEnvelope_structureObj_eq_perf`: on an affine algebraic space,
  $\langle \mathcal{O}_X \rangle = \operatorname{Perf}(X)$.

## Implementation notes

The thick envelope is Mathlib's `CategoryTheory.ObjectProperty.triangEnvelope`, the smallest
triangulated property closed under retracts containing the given one.  The proof works in
`D_qc(X)`, where `𝒪_X` is a compact weak generator (AxiomMath's
`AlgebraicGeometry.Space.isCompactObject_and_isWeakTriangulatedGenerator_unitQuasicoherent`), so
that its envelope there is the perfect objects (Stacks 0GFC, AxiomMath's
`AlgebraicGeometry.Space.triangEnvelope_eq_isPerfect_of_isWeakTriangulatedGenerator`, resting on
Stacks 09SR and 09M8), and carries the envelope to `D(𝒪_X)` along the inclusion
(`CategoryTheory.ObjectProperty.triangEnvelope_map_le`).

## References

* [Nee92] A. Neeman, *The chromatic tower for D(R)*, Lemma 1.2.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 09M8, 09SR, 0GFC.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace RelativeFM.Spaces.Perfectness

open RelativeFM.Spaces.Statements CategoryTheory.ObjectProperty

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- On an affine algebraic space every perfect object lies in the thick envelope of `𝒪_X` in
`D(𝒪_X)`: it does in `D_qc(X)` (Stacks 0GFC), and the inclusion `D_qc(X) ⥤ D(𝒪_X)` is
triangulated. -/
theorem perf_le_triangEnvelope_structureObj {X : AlgebraicSpaces B S hS} [(Dqc X).IsTriangulated]
    (hX : IsAffineSpace B S hS X.1) :
    Perf X ≤ (singleton (Kernels.structureObj X)).triangEnvelope := by
  intro E hE
  have hG : (singleton (C := (Dqc X).FullSubcategory) (unitQuasicoherent X.2)).Nonempty :=
    nonempty_of_prop ((singleton_iff _ _).2 rfl)
  have hO : (singleton (Kernels.structureObj X)).Nonempty :=
    nonempty_of_prop ((singleton_iff _ _).2 rfl)
  obtain ⟨-, hgen⟩ :=
    isCompactObject_and_isWeakTriangulatedGenerator_unitQuasicoherent (hX := X.2) hX
  have h := triangEnvelope_eq_isPerfect_of_isWeakTriangulatedGenerator X hX.isQuasiCompactSpace
    (IsAffineSpace.isAbsolutelyQuasiSeparated B S hS B.contains_terminal hX)
    (unitQuasicoherent X.2) (QuasiPerfectRest.perf_structureObj X) hgen
  have hE' : (singleton (C := (Dqc X).FullSubcategory) (unitQuasicoherent X.2)).triangEnvelope
      ⟨E, qcohDerived_of_isPerfect_derivedCategoryB X E hE⟩ :=
    (congrFun h _).mpr hE
  have hle : ((singleton (C := (Dqc X).FullSubcategory) (unitQuasicoherent X.2)).map
      (Dqc X).ι).triangEnvelope ≤ (singleton (Kernels.structureObj X)).triangEnvelope := by
    rw [triangEnvelope_le_iff]
    rintro _ ⟨_, ⟨⟩, ⟨e⟩⟩
    exact prop_of_iso _ e (le_triangEnvelope _ _ ((singleton_iff _ _).2 rfl))
  exact hle _ (triangEnvelope_map_le (singleton (C := (Dqc X).FullSubcategory)
    (unitQuasicoherent X.2)) (Dqc X).ι _ ⟨_, hE', ⟨Iso.refl _⟩⟩)

/-- **The structure sheaf classically generates the perfect objects of an affine algebraic
space** ([Nee92, Lemma 1.2]; Stacks 0GFC with 09SR and 09M8): on an affine algebraic space `X`,
the thick envelope $\langle \mathcal{O}_X \rangle$ of `𝒪_X` in `D(𝒪_X)` is `Perf(X)`. -/
theorem triangEnvelope_structureObj_eq_perf {X : AlgebraicSpaces B S hS}
    (hX : IsAffineSpace B S hS X.1) :
    (ObjectProperty.singleton (Kernels.structureObj X)).triangEnvelope = Perf X := by
  have : (Perf X).IsStableUnderRetracts := perfectProperty_isStableUnderRetracts X
  have : (Perf X).IsTriangulated := perfectProperty_isTriangulated X
  have := Dqc_isTriangulated X
  refine le_antisymm ((ObjectProperty.triangEnvelope_le_iff _).2 ?_)
    (perf_le_triangEnvelope_structureObj hX)
  rintro _ ⟨⟩
  exact QuasiPerfectRest.perf_structureObj X

end RelativeFM.Spaces.Perfectness
