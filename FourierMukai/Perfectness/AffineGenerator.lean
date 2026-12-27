/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.DqcFunctors.Defs
public import FourierMukai.AlgebraicSpace.Functors
public import FourierMukai.AlgebraicSpace.InternalHom.Defs
public import FourierMukai.IntegralTransform.Kernels.Basic
public import FourierMukai.Mates.PullPush.Basic
public import FourierMukai.Perfectness.WeakGenerator
public import FourierMukai.RelativelyQuasiPerfect.Adjoint
public import StacksFrontier.AlgebraicGeometry.Spaces.CompactGeneration.AffineGenerator
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.PerfectRetract
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasiCompactQuasiSeparatedOverAffine
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentWeakSerre

/-!
# The structure sheaf classically generates the perfect objects of an affine algebraic space

On an affine algebraic space `X` the perfect objects of `D(𝒪_X)` are exactly the objects finitely
built from `𝒪_X`: $\langle \mathcal{O}_X \rangle = \operatorname{Perf}(X)$, the smallest
triangulated subcategory of `D(𝒪_X)` closed under direct summands and containing `𝒪_X`
([Nee92, Lemma 1.2]).

## Main results

* `FourierMukai.Perfectness.triangEnvelope_structureObj_eq_perf`: on an affine algebraic space,
  $\langle \mathcal{O}_X \rangle = \operatorname{Perf}(X)$.

## Implementation notes

The thick envelope is Mathlib's `CategoryTheory.ObjectProperty.triangEnvelope`, the smallest
triangulated property closed under retracts containing the given one.  The proof works in
`D_qc(X)`, where `𝒪_X` is a compact weak generator (AxiomMath's
`AlgebraicGeometry.Space.isCompactObject_and_isWeakTriangulatedGenerator_unitQuasicoherent`), so
that its envelope there is the perfect objects (Stacks 0GFC, AxiomMath's
`AlgebraicGeometry.Space.triangEnvelope_eq_isPerfect_of_isWeakTriangulatedGenerator`, resting on
Stacks 09SR and 09M8), and carries the envelope to `D(𝒪_X)` along the inclusion
(`perf_le_triangEnvelope_of_isWeakTriangulatedGenerator`).

## References

* [Nee92] A. Neeman, *The chromatic tower for D(R)*, Lemma 1.2.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 09M8, 09SR, 0GFC.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace FourierMukai.Perfectness

open FourierMukai.AlgebraicSpace

open CategoryTheory.ObjectProperty

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- On an affine algebraic space every perfect object lies in the thick envelope of `𝒪_X` in
`D(𝒪_X)`. -/
theorem perf_le_triangEnvelope_structureObj {X : AlgebraicSpaces B S hS}
    (hX : IsAffineSpace B S hS X.1) :
    Perf X ≤ (singleton (IntegralTransform.structureObj X)).triangEnvelope :=
  perf_le_triangEnvelope_of_isWeakTriangulatedGenerator hX.isQuasiCompactSpace
    (IsAffineSpace.isAbsolutelyQuasiSeparated B S hS B.contains_terminal hX)
    (unitQuasicoherent X.2) (RelativelyQuasiPerfect.perf_structureObj X)
    (isCompactObject_and_isWeakTriangulatedGenerator_unitQuasicoherent (hX := X.2) hX).2

/-- **The structure sheaf classically generates the perfect objects of an affine algebraic
space** ([Nee92, Lemma 1.2]; Stacks 0GFC with 09SR and 09M8): on an affine algebraic space `X`,
the thick envelope $\langle \mathcal{O}_X \rangle$ of `𝒪_X` in `D(𝒪_X)` is `Perf(X)`. -/
theorem triangEnvelope_structureObj_eq_perf {X : AlgebraicSpaces B S hS}
    (hX : IsAffineSpace B S hS X.1) :
    (ObjectProperty.singleton (IntegralTransform.structureObj X)).triangEnvelope = Perf X := by
  have : (Perf X).IsStableUnderRetracts := perfectProperty_isStableUnderRetracts X
  have : (Perf X).IsTriangulated := perfectProperty_isTriangulated X
  refine le_antisymm ((ObjectProperty.triangEnvelope_le_iff _).2 ?_)
    (perf_le_triangEnvelope_structureObj hX)
  rintro _ ⟨⟩
  exact RelativelyQuasiPerfect.perf_structureObj X

end FourierMukai.Perfectness
