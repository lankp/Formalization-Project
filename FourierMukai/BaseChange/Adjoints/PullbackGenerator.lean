/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.AlgebraicSpace.Supported.PullbackPushforward
import FourierMukai.BaseChange.BoundedCoherent.Preservation
import FourierMukai.RelativelyQuasiPerfect.BoxGeneration.NonVacuity
import FourierMukai.BaseChange.BoundedCoherent.GeneratorBoundedBelow
import FourierMukai.RelativelyQuasiPerfect.BoxGeneration.BoxProduct

/-!
# Lemma A.7 at `W = |X|`: pulled-back compact generators of `D_qc`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), proof of
**Lemma 9.2** (`lem:base_change_relative_dualizing_complex`): "since `g'` is quasi-affine,
`L(g')^*P` is a compact generator of `D_qc(X')` by Lemma A.7 (`lem:pullback_compact_generator`)".

## Main results

* `isCompactGeneratorQc_pullQc`: the case `W = |X|` of Lemma A.7
  (`Supported.isCompactObject_and_isPaperGenerator_pullZ_obj_of_isQuasiAffineHom`), in the language
  of `IsCompactGeneratorQc` (`BoxGeneration`, used by Lemma 5.13): `Lf^*P` is a compact generator
  of `D_qc(Y)` for `f` quasi-affine and `P` a compact generator of `D_qc(X)`.

## Implementation notes

The inputs are those of Lemma A.7 and
`AlgebraicGeometry.Space.isTriangulated_quasicoherentDerivedCategory`,
`AlgebraicGeometry.Space.isTriangulated_cohomologySupportedOn` (the triangulated-subcategory
instances), `AlgebraicGeometry.Space.isCompactObject_iff_isPerfect_of_supported`,
`AlgebraicGeometry.Space.isCompactObject_iff_isPerfect` (compact = perfect),
`AlgebraicGeometry.Space.isPerfect_smallEtaleDerivedModulePullback` (Stacks 08H6).
Non-vacuity: `IsCompactGeneratorQc` is inhabited (`BoxGeneration.exists_isCompactGeneratorQc`);
quasi-affine morphisms include the identity (`FourierMukai/BaseChange/Adjoints/NonVacuity.lean`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space RelativeWeakApprox

namespace RelativeFM.Spaces.BaseChangeAdjoints

universe u

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance] HasDerivedCategory.standard
  AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
attribute [local instance] pointTopology

open Supported LP26 BoxGeneration

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Lemma A.7 at `W = |X|`**: for `f : Y ⟶ X` quasi-affine between quasi-compact quasi-separated
algebraic spaces, `Lf^*P` is a compact generator of `D_qc(Y)` (`IsCompactGeneratorQc`) whenever `P`
is one of `D_qc(X)`.  Compactness: `Lf^*P` is perfect (Stacks 08H6) and Stacks 09M8; generation:
Lemma A.7 (`Supported.isCompactObject_and_isPaperGenerator_pullZ_obj_of_isQuasiAffineHom`) at
`W = |X|` (`D_{qc,|X|}(X) = D_qc(X)`). -/
theorem isCompactGeneratorQc_pullQc (hZ : B.Contains (⊤_ Scheme.{u})) {Y X : AlgebraicSpaces B S hS}
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (f : Y ⟶ X) (hf : Statements.IsQuasiAffineHom f)
    (P : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (hP : IsCompactGeneratorQc P) :
    IsCompactGeneratorQc ((pullQc f).obj P) := by
  have := isTriangulated_qcohDerived X
  have := isTriangulated_qcohDerived Y
  have := fun T => isTriangulated_support X T
  have := fun T => isTriangulated_support Y T
  have hTc : _root_.IsCompact (Set.univ : Set (points B S hS X.1))ᶜ := by
    rw [Set.compl_univ]; exact isCompact_empty
  let G : DqcZ X Set.univ := ⟨P, fun _ => Set.subset_univ _⟩
  have hPp : Perf X (qcObj P) := (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect X hXqc hXqs
    P).1 hP.1
  have hGc : IsCompactObject.{u} G :=
    (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect_of_supported X hXqc hXqs Set.univ
      isClosed_univ hTc G).2 hPp
  have hGg : IsPaperGenerator G := by
    intro F hF
    have h0 : IsZero ((ιZ X Set.univ).obj F) :=
      hP.2 _ F.obj.property fun n g =>
        (Dbcoh.forall_shift_hom_eq_zero_iff X Set.univ G F n).1 (hF n) g
    exact IsZero.of_full_of_faithful_of_isZero (ιZ X Set.univ) F h0
  obtain ⟨-, hgen⟩ := Supported.isCompactObject_and_isPaperGenerator_pullZ_obj_of_isQuasiAffineHom
    hZ hYqc hYqs hXqc hXqs f hf Set.univ isClosed_univ hTc G hGc hGg
  refine ⟨(AlgebraicGeometry.Space.isCompactObject_iff_isPerfect Y hYqc hYqs _).2
    (AlgebraicGeometry.Space.isPerfect_smallEtaleDerivedModulePullback f _ hPp), fun E hE horth =>
    ?_⟩
  let T := pointsMap B S hS Y.1 f.hom ⁻¹' (Set.univ : Set (points B S hS X.1))
  let E' : DqcZ Y T :=
    ⟨⟨E, hE⟩, (cohomologySupportedOn_iff_supp_subset Y T E).2 (by simp [T])⟩
  let F := ιZ Y T
  have hz : IsZero E' := hgen fun n g => by
    apply F.map_injective
    rw [Functor.map_zero, ← cancel_epi ((F.commShiftIso n).inv.app _), comp_zero]
    exact horth n _
  exact F.map_isZero hz

end RelativeFM.Spaces.BaseChangeAdjoints
