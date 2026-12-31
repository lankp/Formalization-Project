/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine
public import Preliminaries.Topology.Specialization.Lifting
public import Preliminaries.MoreOnAlgebra.TorAmplitude.NilpotentCertified
public import Preliminaries.MoreOnAlgebra.FiniteTorDimension
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateDerived
public import Preliminaries.MoreOnAlgebra.ExtensionModelIsoComponent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.QcqsCompactGeneration
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.Coherence
public import TopicsForDerivedCategoriesInGeometry.Duality.Projective
public import TopicsForDerivedCategoriesInGeometry.Duality.RepresentedCoherent
public import TopicsForDerivedCategoriesInGeometry.Duality.ShriekCoherent
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.AlgebraicSpace.Coherence
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.Duality.BaseChange
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.Duality.Compactification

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

## Main results

* `dplusCoh_representedRightAdjoint_nonVacuity`: Non-vacuity of `dplusCoh_representedRightAdjoint`
  (a step of GL26 `lem:upper_shriek_coherent_cohomology`).
* `exists_compactification_dplusCoh_upperShriek_nonVacuity`: Non-vacuity of
  `exists_compactification_dplusCoh_upperShriek`.
* `dplusCoh_upperShriek_obj_nonVacuity`: Non-vacuity of Lemma 5.15
  (`lem:upper_shriek_coherent_cohomology`).

## References

* [GL26] Lemma 5.15.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Examples

open DCAG.Duality

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Non-vacuity of `dplusCoh_representedRightAdjoint`** (a step of GL26
`lem:upper_shriek_coherent_cohomology`): over an affine Noetherian base `S`, the identity of the
base object (whose underlying morphism of schemes `𝟙_S` is proper, `S` Noetherian) and
`E = 0 ∈ D^+_coh(h_S)` satisfy every hypothesis, and the conclusion holds. -/
theorem dplusCoh_representedRightAdjoint_nonVacuity
    [IsAffine S] [IsNoetherian S] :
    ∃ (hN : IsNoetherian B S hS (AlgebraicSpace.baseSpace B S hS).1)
      (_ : IsNoetherian ((BigFppfOver.toScheme B S hS).obj (baseObj B S hS)))
      (_ : IsProper ((BigFppfOver.toScheme B S hS).map (𝟙 (baseObj B S hS)))),
      DCAG.AlgebraicSpace.DplusCoh (AlgebraicSpace.baseSpace B S hS)
        (zeroQc (AlgebraicSpace.baseSpace B S hS)).obj ∧
      haveI := isLeftAdjoint_quasicoherentDerivedPushforward
        (representedSpaceMap B S hS (𝟙 (baseObj B S hS))) hN.1 hN.2.1 hN.2.1
      DCAG.AlgebraicSpace.DplusCoh (AlgebraicSpace.baseSpace B S hS)
        ((quasicoherentDerivedPushforward B S hS (representedSpaceMap B S hS (𝟙 (baseObj B S hS)))
          (representedSpaceMap_isQuasiCompact _ hN.1 hN.2.1)
          (representedSpaceMap_isQuasiSeparated _ hN.2.1)).rightAdjoint.obj
            (zeroQc (AlgebraicSpace.baseSpace B S hS))).obj := by
  have hN := isNoetherianSpace_baseSpace B S hS
  have hS₀ : IsNoetherian ((BigFppfOver.toScheme B S hS).obj (baseObj B S hS)) :=
    inferInstanceAs (IsNoetherian S)
  have hp : IsProper ((BigFppfOver.toScheme B S hS).map (𝟙 (baseObj B S hS))) := by
    rw [CategoryTheory.Functor.map_id]; infer_instance
  have h0 : DCAG.AlgebraicSpace.DplusCoh (AlgebraicSpace.baseSpace B S hS)
    (zeroQc (AlgebraicSpace.baseSpace B S hS)).obj :=
    DCAG.Examples.dplusCoh_of_isZero (isZero_zero _)
  exact ⟨hN, hS₀, hp, h0, dplusCoh_representedRightAdjoint (𝟙 (baseObj B S hS)) hN.1 hN.2.1
    hN.1 hN.2.1 (zeroQc _) h0⟩

/-- **Non-vacuity of `exists_compactification_dplusCoh_upperShriek`**: over an affine Noetherian
base `S`, the identity of the base object (of finite type between affine Noetherian schemes) and
`E = 0 ∈ D^+_coh` satisfy every hypothesis, and the conclusion holds. -/
theorem exists_compactification_dplusCoh_upperShriek_nonVacuity
    [IsAffine S] [IsNoetherian S] :
    ∃ (hN : IsNoetherian B S hS (AlgebraicSpace.baseSpace B S hS).1)
      (_ : IsAffine ((BigFppfOver.toScheme B S hS).obj (baseObj B S hS)))
      (_ : IsNoetherian ((BigFppfOver.toScheme B S hS).obj (baseObj B S hS)))
      (_ : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map (𝟙 (baseObj B S hS)))),
      DCAG.AlgebraicSpace.DplusCoh (AlgebraicSpace.baseSpace B S hS)
        (zeroQc (AlgebraicSpace.baseSpace B S hS)).obj ∧
      ∃ c : Compactification (representedSpaceMap B S hS (𝟙 (baseObj B S hS))),
        DCAG.AlgebraicSpace.DplusCoh (AlgebraicSpace.baseSpace B S hS)
          ((upperShriek c hN.1 hN.2.1).obj (zeroQc (AlgebraicSpace.baseSpace B S hS))).obj := by
  have hN := isNoetherianSpace_baseSpace B S hS
  have hA : IsAffine ((BigFppfOver.toScheme B S hS).obj (baseObj B S hS)) :=
    inferInstanceAs (IsAffine S)
  have hS₀ : IsNoetherian ((BigFppfOver.toScheme B S hS).obj (baseObj B S hS)) :=
    inferInstanceAs (IsNoetherian S)
  have hft : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map (𝟙 (baseObj B S hS))) := by
    rw [CategoryTheory.Functor.map_id]; infer_instance
  have h0 : DCAG.AlgebraicSpace.DplusCoh (AlgebraicSpace.baseSpace B S hS)
    (zeroQc (AlgebraicSpace.baseSpace B S hS)).obj :=
    DCAG.Examples.dplusCoh_of_isZero (isZero_zero _)
  exact ⟨hN, hA, hS₀, hft, h0, exists_compactification_dplusCoh_upperShriek
    (𝟙 (baseObj B S hS)) hN.1 hN.2.1 (zeroQc _) h0⟩

/-- **Non-vacuity of Lemma 5.15** (`lem:upper_shriek_coherent_cohomology`,
`dplusCoh_upperShriek_obj`): over an affine Noetherian base `S`, `f = 𝟙_{h_S}` is a 1-morphism of
`(Sp/S)_{Noeth,sep,fp}` with a compactification `c`, `E = 0 ∈ D^+_coh(h_S)`, and the conclusion
`f^!E ∈ D^+_coh` holds. -/
theorem dplusCoh_upperShriek_obj_nonVacuity
    [IsAffine S] [IsNoetherian S] :
    ∃ (hf : IsNoethSepFpHom (𝟙 (AlgebraicSpace.baseSpace B S hS)))
      (c : Compactification (𝟙 (AlgebraicSpace.baseSpace B S hS))),
      DCAG.AlgebraicSpace.DplusCoh (AlgebraicSpace.baseSpace B S hS)
        (zeroQc (AlgebraicSpace.baseSpace B S hS)).obj ∧
      DCAG.AlgebraicSpace.DplusCoh (AlgebraicSpace.baseSpace B S hS)
        ((upperShriek c hf.noetherian_target.1 hf.noetherian_target.2.1).obj
          (zeroQc (AlgebraicSpace.baseSpace B S hS))).obj := by
  obtain ⟨hf, -, ⟨c⟩⟩ := nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable B S hS
  have h0 : DCAG.AlgebraicSpace.DplusCoh (AlgebraicSpace.baseSpace B S hS)
    (zeroQc (AlgebraicSpace.baseSpace B S hS)).obj :=
    DCAG.Examples.dplusCoh_of_isZero (isZero_zero _)
  exact ⟨hf, c, h0, dplusCoh_upperShriek_obj hf c (zeroQc _) h0⟩

end DCAG.Examples
