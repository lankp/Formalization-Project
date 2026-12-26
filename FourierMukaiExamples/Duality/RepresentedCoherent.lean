/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Duality.Projective
import FourierMukai.Duality.RepresentedCoherent
import FourierMukai.Duality.ShriekCoherent
import FourierMukai.WeakApproximability.AlgebraicSpace.Coherence
import FourierMukaiExamples.AlgebraicSpace.Coherence
import FourierMukaiExamples.Duality.BaseChange
import FourierMukaiExamples.Duality.Compactification
import StacksFrontier.AlgebraicGeometry.Spaces.CompactGeneration.QcqsCompactGeneration

/-!
# Non-vacuity of `RepresentedCoherent.lean`, `Projective.lean` and `ShriekCoherent.lean`

Over an affine Noetherian base `S`:

* `dplusCoh_representedRightAdjoint_nonVacuity`: the identity of the base object and `E = 0`
  satisfy every hypothesis of `dplusCoh_representedRightAdjoint`;
* `exists_compactification_dplusCoh_upperShriek_nonVacuity`: likewise for
  `exists_compactification_dplusCoh_upperShriek`;
* `dplusCoh_upperShriek_obj_nonVacuity`: for **Lemma 5.15**
  (`dplusCoh_upperShriek_obj`), `f = 𝟙_{h_S}` is a 1-morphism of
  `(Sp/S)_{Noeth,sep,fp}` with a compactification, and `E = 0 ∈ D^+_coh`.

A separate file: the imports of `RepresentedCoherent.lean` disturb instance resolution in
`NonVacuity.lean`.

## Main results

* `dplusCoh_representedRightAdjoint_nonVacuity`: Non-vacuity of `dplusCoh_representedRightAdjoint`
  (a step of GL26 `lem:upper_shriek_coherent_cohomology`).
* `exists_compactification_dplusCoh_upperShriek_nonVacuity`: Non-vacuity of
  `exists_compactification_dplusCoh_upperShriek`.
* `dplusCoh_upperShriek_obj_nonVacuity`: Non-vacuity of Lemma 5.15
  (`lem:upper_shriek_coherent_cohomology`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Examples

open FourierMukai.Duality

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Non-vacuity of `dplusCoh_representedRightAdjoint`** (a step of GL26
`lem:upper_shriek_coherent_cohomology`): over an affine Noetherian base `S`, the identity of the
base object (whose underlying morphism of schemes `𝟙_S` is proper, `S` Noetherian) and
`E = 0 ∈ D^+_coh(h_S)` satisfy every hypothesis, and the conclusion holds. -/
theorem dplusCoh_representedRightAdjoint_nonVacuity (hZ : B.Contains (⊤_ Scheme.{u}))
    [IsAffine S] [IsNoetherian S] :
    ∃ (hN : IsNoetherian B S hS hZ (AlgebraicSpace.baseSpace B S hS).1)
      (_ : IsNoetherian ((BigFppfOver.toScheme B S hS).obj (baseObj B S hS)))
      (_ : IsProper ((BigFppfOver.toScheme B S hS).map (𝟙 (baseObj B S hS)))),
      FourierMukai.AlgebraicSpace.DplusCoh (AlgebraicSpace.baseSpace B S hS)
        (zeroQc (AlgebraicSpace.baseSpace B S hS)).obj ∧
      haveI := isLeftAdjoint_quasicoherentDerivedPushforward hZ
        (representedSpaceMap B S hS (𝟙 (baseObj B S hS))) hN.1 hN.2.1 hN.2.1
      FourierMukai.AlgebraicSpace.DplusCoh (AlgebraicSpace.baseSpace B S hS)
        ((quasicoherentDerivedPushforward B S hS (representedSpaceMap B S hS (𝟙 (baseObj B S hS)))
          (representedSpaceMap_isQuasiCompact hZ _ hN.1 hN.2.1)
          (representedSpaceMap_isQuasiSeparated hZ _ hN.2.1)).rightAdjoint.obj
            (zeroQc (AlgebraicSpace.baseSpace B S hS))).obj := by
  have hN := isNoetherianSpace_baseSpace B S hS hZ
  have hS₀ : IsNoetherian ((BigFppfOver.toScheme B S hS).obj (baseObj B S hS)) :=
    inferInstanceAs (IsNoetherian S)
  have hp : IsProper ((BigFppfOver.toScheme B S hS).map (𝟙 (baseObj B S hS))) := by
    rw [CategoryTheory.Functor.map_id]; infer_instance
  have h0 : FourierMukai.AlgebraicSpace.DplusCoh (AlgebraicSpace.baseSpace B S hS)
    (zeroQc (AlgebraicSpace.baseSpace B S hS)).obj :=
    FourierMukai.Examples.dplusCoh_of_isZero (isZero_zero _)
  exact ⟨hN, hS₀, hp, h0, dplusCoh_representedRightAdjoint hZ (𝟙 (baseObj B S hS)) hN.1 hN.2.1
    hN.1 hN.2.1 (zeroQc _) h0⟩

/-- **Non-vacuity of `exists_compactification_dplusCoh_upperShriek`**: over an affine Noetherian
base `S`, the identity of the base object (of finite type between affine Noetherian schemes) and
`E = 0 ∈ D^+_coh` satisfy every hypothesis, and the conclusion holds. -/
theorem exists_compactification_dplusCoh_upperShriek_nonVacuity (hZ : B.Contains (⊤_ Scheme.{u}))
    [IsAffine S] [IsNoetherian S] :
    ∃ (hN : IsNoetherian B S hS hZ (AlgebraicSpace.baseSpace B S hS).1)
      (_ : IsAffine ((BigFppfOver.toScheme B S hS).obj (baseObj B S hS)))
      (_ : IsNoetherian ((BigFppfOver.toScheme B S hS).obj (baseObj B S hS)))
      (_ : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map (𝟙 (baseObj B S hS)))),
      FourierMukai.AlgebraicSpace.DplusCoh (AlgebraicSpace.baseSpace B S hS)
        (zeroQc (AlgebraicSpace.baseSpace B S hS)).obj ∧
      ∃ c : Compactification (representedSpaceMap B S hS (𝟙 (baseObj B S hS))),
        FourierMukai.AlgebraicSpace.DplusCoh (AlgebraicSpace.baseSpace B S hS)
          ((upperShriek c hN.1 hN.2.1).obj (zeroQc (AlgebraicSpace.baseSpace B S hS))).obj := by
  have hN := isNoetherianSpace_baseSpace B S hS hZ
  have hA : IsAffine ((BigFppfOver.toScheme B S hS).obj (baseObj B S hS)) :=
    inferInstanceAs (IsAffine S)
  have hS₀ : IsNoetherian ((BigFppfOver.toScheme B S hS).obj (baseObj B S hS)) :=
    inferInstanceAs (IsNoetherian S)
  have hft : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map (𝟙 (baseObj B S hS))) := by
    rw [CategoryTheory.Functor.map_id]; infer_instance
  have h0 : FourierMukai.AlgebraicSpace.DplusCoh (AlgebraicSpace.baseSpace B S hS)
    (zeroQc (AlgebraicSpace.baseSpace B S hS)).obj :=
    FourierMukai.Examples.dplusCoh_of_isZero (isZero_zero _)
  exact ⟨hN, hA, hS₀, hft, h0, exists_compactification_dplusCoh_upperShriek hZ
    (𝟙 (baseObj B S hS)) hN.1 hN.2.1 (zeroQc _) h0⟩

/-- **Non-vacuity of Lemma 5.15** (`lem:upper_shriek_coherent_cohomology`,
`dplusCoh_upperShriek_obj`): over an affine Noetherian base `S`, `f = 𝟙_{h_S}` is a 1-morphism of
`(Sp/S)_{Noeth,sep,fp}` with a compactification `c`, `E = 0 ∈ D^+_coh(h_S)`, and the conclusion
`f^!E ∈ D^+_coh` holds. -/
theorem dplusCoh_upperShriek_obj_nonVacuity (hZ : B.Contains (⊤_ Scheme.{u}))
    [IsAffine S] [IsNoetherian S] :
    ∃ (hf : IsNoethSepFpHom hZ (𝟙 (AlgebraicSpace.baseSpace B S hS)))
      (c : Compactification (𝟙 (AlgebraicSpace.baseSpace B S hS))),
      FourierMukai.AlgebraicSpace.DplusCoh (AlgebraicSpace.baseSpace B S hS)
        (zeroQc (AlgebraicSpace.baseSpace B S hS)).obj ∧
      FourierMukai.AlgebraicSpace.DplusCoh (AlgebraicSpace.baseSpace B S hS)
        ((upperShriek c hf.noetherian_target.1 hf.noetherian_target.2.1).obj
          (zeroQc (AlgebraicSpace.baseSpace B S hS))).obj := by
  obtain ⟨hf, -, ⟨c⟩⟩ := nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable B S hS hZ
  have h0 : FourierMukai.AlgebraicSpace.DplusCoh (AlgebraicSpace.baseSpace B S hS)
    (zeroQc (AlgebraicSpace.baseSpace B S hS)).obj :=
    FourierMukai.Examples.dplusCoh_of_isZero (isZero_zero _)
  exact ⟨hf, c, h0, dplusCoh_upperShriek_obj hZ hf c (zeroQc _) h0⟩

end FourierMukai.Examples
