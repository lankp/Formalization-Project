/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.AlgebraicSpace.Supported.Preferred
import FourierMukai.AlgebraicSpace.Supported.Discharge
import FourierMukaiSpaces
import FourierMukai.BaseChange.Properness.Inputs
import FourierMukai.WeakApproximability.AlgebraicSpace.ElementaryDistinguishedSquare

/-!
# GL26 Lemma A.9, preferred class for every support, without instance arguments

The supported Stacks 0GFI (`Spaces.Supported.supportedDetectsBelowStatement`) and **GL26 Lemma
A.9** (`lem:preferred_eq_class`), preferred-class clause, for every closed `T ⊆ |X|` with
quasi-compact complement (`Spaces.Supported.tStructureEquivalent_standardTStructure`), with their
two instance arguments supplied: `D_QCoh(𝒪_X)` and `D_T(𝒪_X)` are triangulated (Stacks 06UQ, 08GF;
the local instances `isTriangulated_qcohDerived'`, `isTriangulated_support'` of
`FourierMukai/AlgebraicSpace/Supported/Discharge.lean`).

## Main results

* `supportedDetectsBelowStatement_unconditional`: the supported Stacks 0GFI on `D_{qc,T}(X)`;
* `tStructureEquivalent_stdT_unconditional`, `detectsBelowUniformly_stdT_unconditional`: **GL26
  Lemma A.9**, preferred-class clause and its uniform bound, for every closed `T` with
  quasi-compact complement;
* non-vacuity: `nonVacuity_detectsBelowUniformly_unconditional` (general `T`) and
  `nonVacuity_detectsBelowUniformly_affine_general_unconditional` (at `X = h_{T₀}`, `T₀` affine,
  `T = |X|`).

## Implementation notes

The differences from the paper are those of
`Spaces.Supported.tStructureEquivalent_standardTStructure` (the existence of the compactly generated
`t`-structure `tG` is not part of the statement).  The
instance context is that of `FourierMukai/AlgebraicSpace/Supported/Preferred.lean`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open Opposite
open AlgebraicGeometry AlgebraicGeometry.Space RelativeWeakApprox
open Stacks.Cohomology.DerivedPushforward (derivedPushforward)

namespace RelativeFM.SpacesVerified

universe u

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

open RelativeFM.Spaces RelativeFM.Spaces.Supported

attribute [local instance] HasDerivedCategory.standard
  AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

attribute [local instance] pointTopology

attribute [local instance] isTriangulated_qcohDerived' isTriangulated_support'

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **The supported Stacks 0GFI** ((7) ⇒ (1)), unconditional: for `X` quasi-compact
quasi-separated and `T ⊆ |X|` closed with quasi-compact complement, an object `F` of
`D_{qc,T}(X)` with `Hom(P[-i], F) = 0` for `i ≪ 0` for every compact `P` of `D_{qc,T}(X)` is
bounded below for the standard `t`-structure (`Spaces.Supported.supportedDetectsBelowStatement`
with its instance arguments supplied).  The input of GL26 Lemma A.9 (`lem:preferred_eq_class`),
preferred-class clause. -/
theorem supportedDetectsBelowStatement_unconditional (X : AlgebraicSpaces B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hZ : B.Contains (⊤_ Scheme.{u}))
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (T : Set (points B S hS X.1)) (hT : IsClosed T) (hTc : _root_.IsCompact Tᶜ) :
    ∀ F : DqcZ X T, (∀ P : DqcZ X T, IsCompactObject.{u} P →
        ∃ N : ℤ, ∀ i : ℤ, i ≤ N → ∀ f : P⟦-i⟧ ⟶ F, f = 0) →
      ∃ a : ℤ, (LP26.standardTStructure X T).IsGE F a :=
  supportedDetectsBelowStatement X hXqc hZ hXqs T hT hTc

/-- **GL26 Lemma A.9** (`lem:preferred_eq_class`), **preferred-class clause**, unconditional:
for a quasi-compact quasi-separated algebraic space `X` and a closed `T ⊆ |X|` with
quasi-compact complement, the standard `t`-structure of `D_{qc,T}(X)` is equivalent (Neeman
2024, Definition 2.9) to every `t`-structure `tG` with
`tG^{≥ 1} = {Y | Hom(G[n], Y) = 0, n ≥ 0}`, for every compact generator `G` of `D_{qc,T}(X)`
(`Spaces.Supported.tStructureEquivalent_standardTStructure` with its instance arguments supplied).
**Difference from the paper** (as there): the existence of the compactly generated `tG` is not part
of the statement. -/
theorem tStructureEquivalent_stdT_unconditional (X : AlgebraicSpaces B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hZ : B.Contains (⊤_ Scheme.{u}))
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (T : Set (points B S hS X.1)) (hT : IsClosed T) (hTc : _root_.IsCompact Tᶜ)
    (G : DqcZ X T) (hGc : IsCompactObject.{u} G) (hGg : IsPaperGenerator G)
    (tG : TStructure (DqcZ X T)) (htG : ∀ Y : DqcZ X T, tG.ge 1 Y ↔ genCoaisle G Y) :
    NeemanPreferredM6.TStructureEquivalent (LP26.standardTStructure X T) tG :=
  tStructureEquivalent_standardTStructure X hXqc hZ hXqs T hT hTc G hGc hGg tG htG

/-- **GL26 Lemma A.9** (`lem:preferred_eq_class`), preferred-class clause, uniform bound,
unconditional: a compact generator `G` of `D_{qc,T}(X)` detects boundedness below uniformly
for the standard `t`-structure (`Spaces.Supported.detectsBelowUniformly_standardTStructure`). -/
theorem detectsBelowUniformly_stdT_unconditional (X : AlgebraicSpaces B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hZ : B.Contains (⊤_ Scheme.{u}))
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (T : Set (points B S hS X.1)) (hT : IsClosed T) (hTc : _root_.IsCompact Tᶜ)
    (G : DqcZ X T) (hGc : IsCompactObject.{u} G) (hGg : IsPaperGenerator G) :
    DetectsBelowUniformly (LP26.standardTStructure X T) G :=
  detectsBelowUniformly_standardTStructure X hXqc hZ hXqs T hT hTc G hGc hGg

/-- **Non-vacuity of GL26 Lemma A.9, preferred-class clause** (general `T`), unconditional: for
every quasi-compact quasi-separated `X` and closed `T ⊆ |X|` with quasi-compact complement, a
compact generator `G` of `D_{qc,T}(X)` exists and detects boundedness below uniformly
(`Spaces.Supported.nonVacuity_detectsBelowUniformly`). -/
theorem nonVacuity_detectsBelowUniformly_unconditional (X : AlgebraicSpaces B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hZ : B.Contains (⊤_ Scheme.{u}))
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (T : Set (points B S hS X.1)) (hT : IsClosed T) (hTc : _root_.IsCompact Tᶜ) :
    ∃ G : DqcZ X T, IsCompactObject.{u} G ∧ IsPaperGenerator G ∧
      DetectsBelowUniformly (LP26.standardTStructure X T) G :=
  nonVacuity_detectsBelowUniformly X hXqc hZ hXqs T hT hTc

/-- **Non-vacuity, an instance**, unconditional: at `X = h_{T₀}` with `T₀` affine and `T = |X|`,
every hypothesis of `nonVacuity_detectsBelowUniformly_unconditional` is met
(`Spaces.Supported.nonVacuity_detectsBelowUniformly_affine_general`). -/
theorem nonVacuity_detectsBelowUniformly_affine_general_unconditional
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀))
    (X : AlgebraicSpaces B S hS) (hX : X = Space.representedSpace T₀) :
    ∃ G : DqcZ X Set.univ, IsCompactObject.{u} G ∧ IsPaperGenerator G ∧
      DetectsBelowUniformly (LP26.standardTStructure X Set.univ) G :=
  nonVacuity_detectsBelowUniformly_affine_general T₀ hT₀ X hX

end RelativeFM.SpacesVerified

#print axioms RelativeFM.SpacesVerified.supportedDetectsBelowStatement_unconditional
#print axioms RelativeFM.SpacesVerified.tStructureEquivalent_stdT_unconditional
#print axioms RelativeFM.SpacesVerified.detectsBelowUniformly_stdT_unconditional
#print axioms RelativeFM.SpacesVerified.nonVacuity_detectsBelowUniformly_unconditional
#print axioms
    RelativeFM.SpacesVerified.nonVacuity_detectsBelowUniformly_affine_general_unconditional
