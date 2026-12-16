/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.AlgebraicSpace.Supported.CompactGeneration
import FourierMukaiSpaces

/-!
# GL26 Lemma A.9, generation part, without instance arguments

**GL26 Lemma A.9** (`lem:preferred_eq_class`), in the form of
`Spaces.Supported.dqcZ_compactlyGenerated` (direct sums, a single compact perfect generator whose
thick envelope is the compact objects, compact = perfect), with its two instance arguments
supplied: `D_QCoh(𝒪_X)` is triangulated (Stacks 06UQ,
`AlgebraicGeometry.Space.isTriangulated_quasicoherentDerivedCategory`) and so is `D_T(𝒪_X)`
(Stacks 08GF and the remark before 0AED,
`AlgebraicGeometry.Space.isTriangulated_cohomologySupportedOn`).

## Main results

* `isTriangulated_qcohDerived'`, `isTriangulated_support'`: the two instance arguments, in the
  instance context of this file;
* `dqcZ_compactlyGenerated_unconditional`: GL26 Lemma A.9, generation part;
* `Spaces.Supported.dqcZ_compactlyGenerated_nonVacuity`: its non-vacuity witness.

## Implementation notes

The instance context is AxiomMath's, as in `FourierMukai/AlgebraicSpace/Supported/Basic.lean`.

The clause of Lemma A.9 on the preferred equivalence class of `t`-structures is
`Spaces.Supported.tStructureEquivalent_standardTStructure`, whose docstring records the comparison
with the paper.

## References

* GL26: Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces*,
  arXiv:2609.01298, Lemma A.9 (`lem:preferred_eq_class`).
* Stacks Project, Tags 06UQ, 08GF, 0AED.

## Tags

supported derived category, compact generator, perfect complex, algebraic spaces
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space RelativeWeakApprox

namespace RelativeFM.SpacesVerified

universe u

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

attribute [local instance] HasDerivedCategory.standard
  AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

attribute [local instance] pointTopology

open RelativeFM.Spaces.Supported

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {B S hS}

/-- `D_QCoh(𝒪_X)` is triangulated (Stacks 06UQ, proved in
`FourierMukai/AlgebraicSpace/DqcFunctors.lean`), as an instance in the context of this file. -/
theorem isTriangulated_qcohDerived' (X : AlgebraicSpaces B S hS) :
    (QcohDerived B S hS X).IsTriangulated :=
  isTriangulated_qcohDerived X

/-- `D_T(𝒪_X)` is triangulated (Stacks 08GF, AxiomMath's
`AlgebraicGeometry.Space.isTriangulated_cohomologySupportedOn`), as an instance in this file. -/
theorem isTriangulated_support' (X : AlgebraicSpaces B S hS) (T : Set (points B S hS X.1)) :
    ObjectProperty.IsTriangulated (CohomologySupportedOn B S hS X.1 X.2 T) :=
  AlgebraicGeometry.Space.isTriangulated_cohomologySupportedOn X T

attribute [local instance] isTriangulated_qcohDerived' isTriangulated_support'

/-- **GL26 Lemma A.9** (`lem:preferred_eq_class`), generation part, unconditional.  Let `X` be a
quasi-compact quasi-separated algebraic space and `T ⊆ |X|` closed with `|X| ∖ T`
quasi-compact.  Then `D_{qc,T}(X)` has small direct sums, a single compact generator `P` which
is a perfect complex and whose thick envelope is the subcategory of compact objects, and its
compact objects are exactly the perfect complexes.  `Spaces.Supported.dqcZ_compactlyGenerated` with
its two instance arguments (06UQ, `AlgebraicGeometry.Space.isTriangulated_cohomologySupportedOn`)
supplied.  The preferred-equivalence-class clause is
`Spaces.Supported.tStructureEquivalent_standardTStructure`.

It is also **Example 2.2** of [GL26] (no label) for algebraic spaces.  The statement printed
there is for a scheme; its scheme form is
`RelativeFM.Spaces.Supported.quasiCoherentSupported_compactlyGenerated`, and
`RelativeFM.Spaces.Supported.quasiCoherentSupportedEquivalence` identifies `D_{QCoh,Z}` of a
scheme `T` with `D_{qc,Z}` of the algebraic space `h_T` it represents. -/
@[paper GL26 "2.2" "for algebraic spaces"]
theorem dqcZ_compactlyGenerated_unconditional (X : AlgebraicSpaces B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hZ : B.Contains (⊤_ Scheme.{u}))
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (T : Set (points B S hS X.1)) (hT : IsClosed T) (hTc : _root_.IsCompact Tᶜ) :
    HasCoproducts.{u} (DqcZ X T) ∧
      (∃ P : DqcZ X T, (smallEtaleRingedSite B S hS X.1 X.2).IsPerfect ((ιZ X T).obj P) ∧
        IsCompactObject.{u} P ∧ IsPaperGenerator P ∧
        (ObjectProperty.singleton P).triangEnvelope =
          IsCompactObject.{u, u + 1, u + 1} (C := DqcZ X T)) ∧
      ∀ E : DqcZ X T, IsCompactObject.{u} E ↔
        (smallEtaleRingedSite B S hS X.1 X.2).IsPerfect ((ιZ X T).obj E) :=
  dqcZ_compactlyGenerated X hXqc hZ hXqs T hT hTc

end RelativeFM.SpacesVerified

#print axioms RelativeFM.SpacesVerified.dqcZ_compactlyGenerated_unconditional
#print axioms RelativeFM.Spaces.Supported.dqcZ_compactlyGenerated_nonVacuity
