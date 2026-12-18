/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.BaseChange.Properness.Coaisle
import FourierMukai.RelativelyQuasiPerfect.BoxGeneration.CompactGenerator

/-!
# Boundedness below through a compact generator of `D_qc(X)`

GL26 Lemma 6.1 (`lem:boundedness_via_coaisle`) for `Z = |X|`: for `X` quasi-compact and
quasi-separated, `G` a compact generator of `D_qc(X)` and `E ∈ D_qc(X)`, `E ∈ D^+_qc(X)` iff there
is `i ≥ 0` with `Hom(G[t], E) = 0` for `t ≥ i`.  "`E ∈ D^+`" is `∃ a, E.IsGE a` (Mathlib's
`DerivedCategory.isGE_iff`), "compact generator" is `BoxGeneration.IsCompactGeneratorQc`.

## Main results

* `exists_isGE_iff_forall_shift_hom_eq_zero`: Lemma 6.1 for `Z = |X|`, from
  `Properness.exists_isGE_iff_hom_shift_eq_zero` (every closed `Z` with quasi-compact complement).
* `forall_shift_hom_eq_zero_iff`: maps out of a shift, read through `D_{qc,T}(X) ⥤ D(𝒪_X)`.

## References

* GL26: Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces*,
  arXiv:2609.01298, Lemma 6.1.

## Tags

compact generator, bounded below, t-structure, algebraic spaces
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Dbcoh

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.BoxGeneration

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

open RelativeFM.Spaces.Supported RelativeWeakApprox

/-- Maps out of a shift, read through the inclusion `ιZ : D_{qc,T}(X) ⥤ D(𝒪_X)`: every map
`H[n] ⟶ Y` in `D_{qc,T}(X)` is zero iff every map `(ιZ H)[n] ⟶ ιZ Y` in `D(𝒪_X)` is zero. -/
theorem forall_shift_hom_eq_zero_iff (X : AlgebraicSpaces B S hS)
    [(QcohDerived B S hS X).IsTriangulated]
    (T : Set (points B S hS X.1))
    [ObjectProperty.IsTriangulated (CohomologySupportedOn B S hS X.1 X.2 T)]
    (H Y : DqcZ X T) (n : ℤ) :
    (∀ f : H⟦n⟧ ⟶ Y, f = 0) ↔ ∀ g : ((ιZ X T).obj H)⟦n⟧ ⟶ (ιZ X T).obj Y, g = 0 := by
  let ι := ιZ X T
  have hι := fullyFaithfulιZ X T
  constructor
  · intro h g
    have h1 := congrArg ι.map (h (hι.preimage ((ι.commShiftIso n).hom.app H ≫ g)))
    rw [hι.map_preimage, Functor.map_zero] at h1
    rw [← cancel_epi ((ι.commShiftIso n).hom.app H), h1, comp_zero]
  · intro h f
    apply ι.map_injective
    rw [Functor.map_zero, ← cancel_epi ((ι.commShiftIso n).inv.app H), comp_zero]
    exact h _

/-- **Lemma 6.1** (`lem:boundedness_via_coaisle`) for `Z = |X|`: for a quasi-compact
quasi-separated algebraic space `X`, a compact generator `G` of `D_qc(X)` and `E ∈ D_qc(X)`,
`E ∈ D^+_qc(X)` iff there is `i ≥ 0` such that `Hom(G[t], E) = 0` for all `t ≥ i`.  It is
`Properness.exists_isGE_iff_hom_shift_eq_zero` (GL26 Lemma 6.1, proved for every closed `Z` with
quasi-compact complement) at `Z = |X|`, read through the equivalence `D_{qc,|X|}(X) ≃ D_qc(X)`
(`AlgebraicGeometry.Space.isTriangulated_cohomologySupportedOn`). -/
theorem exists_isGE_iff_forall_shift_hom_eq_zero (hZ : B.Contains (⊤_ Scheme.{u}))
    (X : AlgebraicSpaces B S hS) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (G : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (hG : IsCompactGeneratorQc G)
    (E : D B S hS X) (hE : Dqc X E) :
    (∃ a : ℤ, E.IsGE a) ↔
      ∃ i : ℤ, 0 ≤ i ∧ ∀ t : ℤ, i ≤ t → ∀ g : (qcObj G)⟦t⟧ ⟶ E, g = 0 := by
  have := isTriangulated_qcohDerived X
  have := isTriangulated_support X Set.univ
  let G' : DqcZ X Set.univ := ⟨G, fun _ => Set.subset_univ _⟩
  let E' : DqcZ X Set.univ := ⟨⟨E, hE⟩, fun _ => Set.subset_univ _⟩
  have hGc : IsCompactObject.{u} G' :=
    (isCompactObject_iff_isCompactObject_obj (quasicoherentDerivedSupportedOn X Set.univ).ι
      G').2 hG.1
  have hGg : IsPaperGenerator G' := by
    intro F hF
    have h0 : IsZero ((ιZ X Set.univ).obj F) :=
      hG.2 _ F.obj.property fun n g => (forall_shift_hom_eq_zero_iff X Set.univ G' F n).1 (hF n) g
    exact IsZero.of_full_of_faithful_of_isZero (ιZ X Set.univ) F h0
  have key := Properness.exists_isGE_iff_hom_shift_eq_zero X Set.univ hXqc hZ
      hXqs isClosed_univ
    (by rw [Set.compl_univ]; exact isCompact_empty) G' hGc hGg E'
  have hge : (∃ a : ℤ, E.IsGE a) ↔ ∃ a : ℤ, (LP26.standardTStructure X Set.univ).IsGE E' a :=
    exists_congr fun a => (LP26.standardTStructure_isGE_iff X Set.univ E' a).symm
  rw [hge, key]
  exact exists_congr fun i => and_congr Iff.rfl (forall_congr' fun t =>
    imp_congr Iff.rfl (forall_shift_hom_eq_zero_iff X Set.univ G' E' t))

end RelativeFM.Spaces.Dbcoh
