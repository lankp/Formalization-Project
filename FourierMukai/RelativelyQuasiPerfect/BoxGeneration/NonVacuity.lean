/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.RelativelyQuasiPerfect.BoxGeneration.BoxProduct
import FourierMukai.AlgebraicSpace.Supported.CompactGeneration

/-!
# Compact generators of `D_qc` of an algebraic space

## Main results

* `exists_isCompactGeneratorQc`: every quasi-compact quasi-separated algebraic space has a compact
  generator of `D_qc`, by [GL26, Lemma A.9] at `Z = |X|`
  (`AlgebraicSpace.exists_perfect_compact_generator`, Stacks 0AEC, 0AED) and Stacks 09M8.

The hypotheses of [GL26, Lemma 5.4] (`lem:neeman2023cor5_10`) are satisfied by the statements of
`FourierMukaiExamples/RelativelyQuasiPerfect/BoxGeneration.lean`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.RelativelyQuasiPerfect

open FourierMukai.AlgebraicSpace

universe u

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

attribute [local instance] HasDerivedCategory.standard
  AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Compact generators of `D_qc(X)` exist** for `X` quasi-compact and quasi-separated
(Stacks 09IY, here from GL26 Lemma A.9 at `Z = |X|`): the perfect generator `P` of
`D_{qc,|X|}(X) = D_qc(X)` of `AlgebraicSpace.exists_perfect_compact_generator` is compact in
`D_qc(X)` (Stacks 09M8)
and every object of `D_qc(X)` receiving only zero maps from its shifts is zero.  So
`IsCompactGeneratorQc` is satisfiable. -/
theorem exists_isCompactGeneratorQc
    (X : AlgebraicSpaces B S hS) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hZ : B.Contains (⊤_ Scheme.{u})) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) :
    ∃ P : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2, IsCompactGeneratorQc P := by
  obtain ⟨P, hP, -, hgen⟩ := exists_perfect_compact_generator X hXqc hZ hXqs Set.univ
    isClosed_univ
    (by rw [Set.compl_univ]; exact isCompact_empty)
  refine ⟨P.obj, (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect X hXqc hXqs P.obj).2 hP, fun
    E hE horth => ?_⟩
  let E' : DqcZ X Set.univ :=
    ⟨⟨E, hE⟩, (AlgebraicSpace.cohomologySupportedOn_iff_supp_subset X Set.univ E).2
      (Set.subset_univ _)⟩
  let F := ιZ X Set.univ
  have hz : IsZero E' := hgen fun n f => by
    apply F.map_injective
    rw [Functor.map_zero, ← cancel_epi ((F.commShiftIso n).inv.app P), comp_zero]
    exact horth n _
  exact F.map_isZero hz

end FourierMukai.RelativelyQuasiPerfect
