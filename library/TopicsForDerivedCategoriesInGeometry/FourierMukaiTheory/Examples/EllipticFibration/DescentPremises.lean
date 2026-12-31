/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupIsomorphismOffCentre
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.Coherence
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.IdealSheafRelativelyPerfect
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Notions

/-!
# The hypotheses of Theorem 10.13 for the ideal sheaf of the diagonal

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §11, proof
of Theorem 1.7 (`thm:elliptic_fibration_autoequivalence`): Theorem 10.13 (`thm:descent_ascent`) is
applied with `f₁ = f₂ = f` an elliptic `X`-fibration (Reminder 11.2, `rem:elliptic_fibration`) and
`K = 𝓘_{Δ_f}`.  This file proves every hypothesis of `Equivalence.tfae_descentAscent` for these data
(`IsEllipticFibration.descentAscent_hypotheses_diagIdeal`):

* `X` Noetherian and `f` proper: part of Reminder 11.2;
* `f` flat: a Gorenstein morphism is flat at every point (Stacks 0E14);
* `𝓘_{Δ_f} ∈ D_qc` and pseudo-coherent: `dbCoh_diagIdeal`
  (`FourierMukaiTheory/Examples/EllipticFibration/Coherence.lean`);
* `𝓘_{Δ_f}` relatively perfect over both factors: Lemma 11.1
  (`lem:ideal_sheaf_relatively_perfect`, `isRelativelyPerfect_fst_snd_diagCone`) for `C_f`, and
  relative perfectness is stable under shifts (`isRelativelyPerfect_shift`), with
  `𝓘_{Δ_f} = C_f[-1]`.

## Main results

* `DCAG.Examples.Elliptic.isRelativelyPerfect_shift`: relative perfectness is stable under
  shifts (Definition 4.1, `def:relative_perf_stacks`): if `E` is `f`-perfect, so is `E[n]`, since
  `E[n] ⊗^L Lf^*A ≅ (E ⊗^L Lf^*A)[n]` and `D_qc`, `D^b_qc` are stable under shifts (Stacks 06UQ).
* `DCAG.Examples.Elliptic.IsEllipticFibration.descentAscent_hypotheses_diagIdeal`: the
  hypotheses of Theorem 10.13 for `𝓘_{Δ_f}` (GL26, proof of Theorem 1.7,
  `thm:elliptic_fibration_autoequivalence`): for an elliptic `X`-fibration `f : Y ⟶ X`, the data
  `f₁ = f₂ = f`, `K = 𝓘_{Δ_f}` satisfy the hypotheses of `Equivalence.tfae_descentAscent`: `X` is
  Noetherian, `f` is proper and flat, and `𝓘_{Δ_f}` lies in `D_qc(Y ×_X Y)`, is pseudo-coherent,
  and is relatively perfect over both factors.

## References

* [GL26] Theorems 1.7 and 10.13, Lemma 11.1, Definition 4.1.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 06UQ, 0E14.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Examples.Elliptic

open DCAG.AlgebraicSpace DCAG.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Relative perfectness is stable under shifts** (Definition 4.1, `def:relative_perf_stacks`):
if `E` is `f`-perfect, so is `E[n]`, since `E[n] ⊗^L Lf^*A ≅ (E ⊗^L Lf^*A)[n]` and `D_qc`, `D^b_qc`
are stable under shifts (Stacks 06UQ). -/
theorem isRelativelyPerfect_shift {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) {E : D B S hS Y}
    (hE : RelativelyPerfect.IsRelativelyPerfect f E) (n : ℤ) : RelativelyPerfect.IsRelativelyPerfect
      f (E⟦n⟧) := by
  refine RelativelyPerfect.isRelativelyPerfect_iff.2 ⟨(Dqc Y).le_shift n _ hE.dqc,
    fun A hA ↦ ?_⟩
  let := (smallEtaleDerivedTensorProduct B S hS Y).commShift_left ((pull f).obj A)
  exact Perfectness.dbqc_of_iso
    ((((tensor Y).flip.obj ((pull f).obj A)).commShiftIso n).app E).symm
    (BaseChange.dbqc_shift (hE.dbqc_tensorObj_pull hA) n)

/-- The object `𝓘_{Δ_f}` is relatively perfect over each factor of `Y ×_X Y`, for `f` proper and
flat. -/
theorem isRelativelyPerfect_fst_snd_diagIdeal {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsProperHom f) (hfl : IsFlatHom f) :
    RelativelyPerfect.IsRelativelyPerfect (pullback.fst f f) (diagIdeal f) ∧
      RelativelyPerfect.IsRelativelyPerfect (pullback.snd f f) (diagIdeal f) := by
  rw [diagIdeal_eq]
  have h := isRelativelyPerfect_fst_snd_diagCone f hf hfl
  exact ⟨isRelativelyPerfect_shift _ h.1 (-1), isRelativelyPerfect_shift _ h.2 (-1)⟩

/-- **The hypotheses of Theorem 10.13 for `𝓘_{Δ_f}`** (GL26, proof of Theorem 1.7,
`thm:elliptic_fibration_autoequivalence`): for an elliptic `X`-fibration `f : Y ⟶ X`, the data
`f₁ = f₂ = f`, `K = 𝓘_{Δ_f}` satisfy the hypotheses of `Equivalence.tfae_descentAscent`: `X` is
Noetherian, `f` is proper and flat, and `𝓘_{Δ_f}` lies in `D_qc(Y ×_X Y)`, is pseudo-coherent, and
is relatively perfect over both factors. -/
theorem IsEllipticFibration.descentAscent_hypotheses_diagIdeal
    {X Y : AlgebraicSpaces B S hS} {f : Y ⟶ X} (hf : IsEllipticFibration f) :
    IsNoetherianSpace X ∧ IsProperHom f ∧ IsFlatHom f ∧ Dqc _ (diagIdeal f) ∧
      AlgebraicSpace.IsPseudoCoherent _ (diagIdeal f) ∧ IsRelPerfOverFst f f (diagIdeal f) ∧
      IsRelPerfOverSnd f f (diagIdeal f) := by
  have hfl : IsFlatHom f :=
    (isFlat_iff_forall_isFlatAt B S hS f.hom).2 fun y ↦ (hf.isGorenstein y).1
  have hK := dbCoh_diagIdeal f hf.isNoetherian_base hf.isProper
  have h11 := isRelativelyPerfect_fst_snd_diagIdeal f hf.isProper hfl
  exact ⟨hf.isNoetherian_base, hf.isProper, hfl, ((Perfectness.dbqc_iff _).1 hK.dbqc).2,
    hK.isPseudoCoherent,
    h11.1, h11.2⟩

end DCAG.Examples.Elliptic
